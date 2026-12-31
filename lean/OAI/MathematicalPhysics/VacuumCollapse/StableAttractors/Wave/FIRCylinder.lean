module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRDomainAux

-- internal

/-!
# Cylinder correspondence

Well-definedness of our constructions:

* Projected classical trace (`CylReg.trace_*`), in particular equality
  iff the classical data match.
* Compressed torus run (`DomValid`), projection of a forced solution
  (out), support (supp).
* Monodromy on a cylinder (`CylValid.mono_eq`): torus extension
  exists, and any such extension's compression agrees with monodromy.

Classical correspondence (`trace_end`, `energy`, `cauchy`, `approx`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology

variable {ι : Type} [Fintype ι]

variable {b : LinearBlock ι} {bc : Boundary} {D : Set (X 3)} {t u s r : ℝ}
  {k : ℕ} {h j : X 4 → ι → ℝ}

namespace CylDomain

variable (hd : CylDomain D)
include hd

theorem cover : (cylCover D).Valid D := /-impl-/ by
  exact hd.cover_ok

theorem cutOp_val (bc : Boundary) (x : (Y ι).Space s) :
    (bc.cutOp ι s D x).val = bc.cut D x.val := /-impl-/ by
  exact hd.cut_val x

end CylDomain

namespace CylReg

variable (hh : CylReg 2 bc D t u h) (hd : CylDomain D) (htu : t < u)
include hh hd htu

theorem trace_has (hr : r ∈ Icc t u) :
    (Y ι).Has 1 (cylTrace bc D h r) := /-impl-/ by
  exact hh.has hd htu hr

theorem trace_eq_iff (hr : r ∈ Icc t u) (hj : CylReg 2 bc D t u j)
    {p : ℝ} (hp : p ∈ Icc t u) :
    cylTrace bc D h r = cylTrace bc D j p ↔
      EqOn (slice h r) (slice j p) D ∧ EqOn (slice (pd 0 h) r) (slice (pd 0 j) p) D := /-impl-/ by
  exact hh.eq_trace hd htu hr hj htu hp

theorem trace_cut (hr : r ∈ Icc t u) :
    bc.cut D (cylTrace bc D h r) = cylTrace bc D h r := /-impl-/ by
  exact hh.cut hd htu hr

theorem trace_bar (hr : r ∈ Icc t u) :
    (Y ι).bar (cylTrace bc D h r) = cylTrace bc D h r := /-impl-/ by
  exact hh.bar hd htu hr

end CylReg

namespace LinearBlock
namespace DomValid

theorem compressed_val (hb : b.DomValid s bc D t u) (x : (Y ι).Space s) :
    (b.compressed s bc D t u x).val = bc.cut D (b.run t u (bc.cut D x.val) 0 u) := /-impl-/ by
  exact hb.comp_val x

/-- Outflow: response depends only on projected data and forcing. -/
theorem run_cut (hb : b.DomValid s .out D t u)
    {x y : State ι} {f g : ℝ → State ι}
    (hx : (Y ι).Has s x) (hy : (Y ι).Has s y)
    (hf : (Y ι).Intble s f (volume.restrict (Icc t u)))
    (hg : (Y ι).Intble s g (volume.restrict (Icc t u)))
    (hxy : Boundary.out.cut D x = Boundary.out.cut D y)
    (hfg : ∀ᵐ p ∂volume.restrict (Icc t u), Boundary.out.cut D (f p) = Boundary.out.cut D (g p))
    (hr : r ∈ Icc t u) :
    Boundary.out.cut D (b.run t u x f r) = Boundary.out.cut D (b.run t u y g r) := /-impl-/ by
  refine (hb.run_pair hb (.refl _) (.out hx hy hxy) hf hg ?_ hr).cut
  filter_upwards [hf.ae, hg.ae, hfg] with _ h g e using FIR.PairIn.out h g e

/-- Support is preserved. -/
theorem run_supp (hb : b.DomValid s .supp D t u)
    {x : State ι} {f : ℝ → State ι}
    (hx : (Y ι).Has s x) (hf : (Y ι).Intble s f (volume.restrict (Icc t u)))
    (hx' : x.SuppIn D) (hf' : ∀ᵐ p ∂volume.restrict (Icc t u), (f p).SuppIn D)
    (hr : r ∈ Icc t u) :
    (b.run t u x f r).SuppIn D := /-impl-/ by
  exact hb.run_supp' hx hf hx' hf' hr

end DomValid
namespace CylValid

variable (hb : b.CylValid k bc D t u) (hk : 200 ≤ k)
include hb hk

section
variable (hs : 1 ≤ s) (hs' : s + 10 ≤ k)
include hs hs'

theorem extension :
    ∃ c : LinearBlock ι, c.DomValid s bc D t u ∧ BlockMatch (cyl D t u) b c := /-impl-/ by
  obtain ⟨_, l⟩ := hb.lift hk
  exact ⟨_, l.dom hs hs', l.agree⟩

-- hypotheses in API aren't all needed. -- internal

set_option linter.unusedSectionVars false in -- internal
theorem mono_eq {c : LinearBlock ι} (hc : c.DomValid s bc D t u)
    (hm : BlockMatch (cyl D t u) b c) : b.mono s bc D t u = c.compressed s bc D t u := /-impl-/ by
  exact hc.mono_of_match hm

theorem mono_bar :
    Function.Commute ((Y ι).reality s).conj (b.mono s bc D t u) := /-impl-/ by
  obtain ⟨_, hc, hm⟩ := hb.extension hk hs hs'
  rw [hc.mono_of_match hm]
  exact hc.comp_bar

end

/-- Classical consistency, level one. -/
theorem trace_end (hh : ClassicalSol b.resid 2 bc D t u h)
    {x : (Y ι).Space 1} (hx : cylTrace bc D h t = bc.cut D x.val) :
    cylTrace bc D h u = (b.mono 1 bc D t u x).val := /-impl-/ by
  obtain ⟨_, l⟩ := hb.lift hk
  exact l.trace_mono l.dom_one hh x hx

/-- Level one estimate on classical solutions, including forcing. -/
theorem energy :
    ∃ C > 0, ∀ {h}, CylReg 2 bc D t u h → ∀ r ∈ Icc t u,
      let μ := volume.restrict (cyl D t u)
      (Y ι).norm 1 (cylTrace bc D h r) + norm2 μ (fun x => jet h (pd 0 h) x)
        ≤ C * ((Y ι).norm 1 (cylTrace bc D h t) + norm2 μ (b.resid h)) := /-impl-/ by
  obtain ⟨_, hl⟩ := hb.lift hk
  obtain ⟨E, bd⟩ := hl.dom_one.toTorValid.eventually_bounds.exists
  obtain ⟨_, hK, h⟩ := energy_estimate hb.domain hb.lt bc ι E
  exact ⟨_, hK, fun hh => h hl bd hh⟩

/-- Classical Cauchy problem, with finite regularity loss. -/
theorem cauchy (m : ℕ) (hm : 2 ≤ m) (hm' : m + 30 ≤ k) :
    ∃ C > 0, ∀ {x p B}, (Y ι).bar x = x → (Y ι).Bd (m + 10) x B →
      CylReg (m + 20) bc D t u p → JetsBd (m + 20) p (cyl D t u) B →
      ∃ h, CylReg m bc D t u h ∧ JetsBd m h (cyl D t u) (C * B) ∧
        EqOn (b.resid h) p (cyl D t u) ∧ cylTrace bc D h t = bc.cut D x := /-impl-/ by
  obtain ⟨C, hC, s⟩ := hb.solver hk (n := m + 10) (by omega) (by omega)
  refine ⟨C * 2, by positivity, ?_⟩
  intro x p B e hx hp jp
  have bd : (Y ι).Bd (m + 10 : ℕ) x B := by simpa using hx
  let X : (Y ι).Space (m + 10 : ℕ) := ⟨x, bd.has⟩
  have hX : ‖X‖ ≤ B := bd.norm_le
  have lo : ((m + 10 : ℕ) : ℕ∞) ≤ m + 20 := by exact_mod_cast Nat.add_le_add_left (by decide) m
  obtain ⟨_, _, _, f⟩ := s (hp.lower lo) bd.nonneg (jp.lower lo)
  obtain ⟨_, hh, j, he, i, _⟩ := f X (HScale.Space.ext e)
  have hm'' : (m : ℕ∞) ≤ (m + 10 - 3 : ℕ) := by exact_mod_cast show m ≤ m + 10 - 3 by omega
  refine ⟨_, hh.lower hm'', (j.lower hm'').mono ?_, he, i⟩
  rw [mul_assoc, two_mul]
  gcongr

/-- Approximation of real data by data of classical solutions. -/
theorem approx {m : ℕ} (hm : 2 ≤ m) (hm' : m + 30 ≤ k)
    (x : (Y ι).Space 1) (hx : ((Y ι).reality 1).conj x = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : (Y ι).Space 1, ‖y - x‖ < ε ∧ ((Y ι).reality 1).conj y = y ∧
      ∃ h, ClassicalSol b.resid m bc D t u h ∧ cylTrace bc D h t = bc.cut D y.val := /-impl-/ by
  obtain ⟨_, _, s⟩ := hb.solver hk (n := m + 10) (by omega) (by omega)
  obtain ⟨y, g, hy, e⟩ := FIR.fast_approx x hε
  obtain ⟨_, hh, _, i⟩ := s.hom ⟨_, hy _⟩ (HScale.Space.ext (e hx))
  refine ⟨y, g, HScale.Space.ext (e hx), _, hh.lower ?_, i⟩
  exact_mod_cast show m ≤ m + 10 - 3 by omega

end CylValid
end LinearBlock

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
