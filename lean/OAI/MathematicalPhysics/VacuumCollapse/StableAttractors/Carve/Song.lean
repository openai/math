module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.ChartRoundTrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPackedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobRNegl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

/-!
# Reading high jets

Common lemmas for jet steering and its linear counterpart (`Gate`).
* `rescue`: Recover all-order local negligibility from value negligibility
  and derivative bounds, both on a larger polynomial scale.
* `wedge_local`: Unweighted estimates on punctured wedge.
* Suitability of profile supports, calculus of lab coordinates.
* `Song.jet`: Read scaled jets given a leading-order oscillatory expansion.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Dominance
open Set Filter Topology
open scoped Accelerate

variable {K L : Scale}

/-! ### Interpolation on a monad -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fixed_sym {G : Gauge} {f : E → F} {x : ℋ E} {p : E} {l : ℕ∞}
    (hf : CAt l f p) (hx : Cv x p) : G.Sym l f x 1 1 :=
  .of_ordinary (CvJet.fixed hf hx).sym

/-- Negligible interpolation on a monad.
In applications, subpower bounds at the larger scale come from
an all-orders regularity upgrade (or a finite-order substitute). -/
lemma sharpen [Fintype ι] {f : ℋ (E → F)} {x : ℋ E} {p : E} (hx : Cv x p)
    (hk : L.Bd 0 K.val) {n : ℕ}
    (h : ∀ y : ℋ E, Cv y p → L.g.Sym n f y 1 1)
    (hv : ∀ y : ℋ E, Cv y p → L.Negl (f y))
    {w : List ι} (hw : w.length < n) : L.Negl (pds w f x) := by
  have cv (y : ℋ E) (hy : K.Negl (y-x)) : Cv y p := by
    have h₀ : Cv (y-x) 0 := by rw [cv_zero_iff]; dominance only [hy]
    simpa using h₀.add hx
  exact (Scale.Fat.everywhere.localize hk x).negl_pds
    (fun y hy => (h y (cv y hy.2)).drift) (fun y hy => hv y (cv y hy.2))
    ⟨trivial, by simp only [sub_self]; dominance only⟩ hw

/-- Change gauge to larger scale (`K` subpoly in `L`). -/
lemma boost {f : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}
    {n : ℕ∞} (hk : L.Bd 0 K.val)
    (h : K.g.Sym n f x c s) : L.g.Sym n f x c s :=
  ⟨h.uc, fun w hw hm => (Scale.Lift.of_bd hk).dom (h.bound w hw hm)⟩

/-- In the larger gauge, the fast derivative cost is negligible in the
sense of power counting (at most subpower). -/
lemma loosen {f : ℋ (E → F)} {x : ℋ E} {s : ℋ ℝ}
    (hk : L.Bd 0 K.val)
    (h : K.g.Sym ⊤ f x (fun _ => K.val) s) :
    L.g.Sym ⊤ f x 1 s :=
  (boost hk h).cost_iso (Scale.Bd.zero_iff.mp hk)

/-- Interpolate at larger scale, transfer down. -/
lemma rescue [Fintype ι] {f : ℋ (E → F)} {x : ℋ E} {p : E} (hx : Cv x p)
    (hk : L.Bd 0 K.val)
    (h : ∀ y : ℋ E, Cv y p → L.g.Sym ⊤ f y 1 1)
    (hv : ∀ y : ℋ E, Cv y p → L.Negl (f y)) (a : ℝ) :
    K.g.Sym ⊤ f x 1 (K.val ^ a) := by
  refine .of_one_cost (h x hx).uc fun w _ _ => ?_
  exact ((sharpen hx hk (fun y hy => (h y hy).lower le_top) hv (w := w) (Nat.lt_succ_self _)
    |>.change_scale ⟨_, hk⟩) a).dom

end

open Wedge Tail Veil ER Focus Aug

section
open scoped Source.Config
variable {c : Source.Config} {j : Job c} {G : Gauge}

/-! ### Localizing the wedge costs -/

lemma wedge_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Job c) (hd : j.D.Sound) {x : Pt} (hx : x ∈ j.D.punct) {y : ℋ Pt} (hy : Cv y x)
    {f : ℋ (Pt → E)} {b : ℝ} (hf : WSmooth G j.D univ 1 b f)
    (hm : Ev (y ∈ j.D.wedge)) : G.Sym ⊤ f y 1 1 := by
  by_cases hs : Ev (y ∈ j.D.strip)
  · have hc (i) : G.Dom (j.D.cost y i) 1 :=
      (j.cost_local hd hx hy i).congr (hs.mono fun h => by rw [Job.cost, ite_eq_left h])
    have hrho : G.Dom (j.D.ρ y ^ b) 1 :=
      (j.ρ_local hd hx hy b).congr (hs.mono fun h => by rw [Job.ρ, ite_eq_left h])
    obtain ⟨a, hr, hp⟩ := hf.split
    have hv := hy.ev (j.D.isOpen_punct.mem_nhds hx)
    have ha : G.Sym ⊤ a y 1 1 :=
      hr y (hs.mono fun h => ⟨trivial, hd.strip_subset_cove h⟩)
    have h := (hp.band y ((hs.and hv).mono fun h => ⟨trivial, h⟩)).cost hc
    simp only [Pi.one_apply, one_mul] at h
    simpa using! (h.mono hrho).add ha
  · exact hf.outside y ((hm.and (Ev.not_iff.mpr hs)).mono fun h => ⟨trivial, h⟩)

/-! ### Geometry of allowed sources -/

lemma contained (hv : j.Scene) {f : ℋ Source.Profile}
    (hf : Ev (tsupport f ⊆ j.box)) : Contained G f := by
  obtain ⟨_, h⟩ := hv
  exact contained_of_compact G h.compact (fun x hx => (h.packed x hx).1) hf

lemma fits_low (hd : j.D.Sound) (h : j.Scene) {f : Source.Profile}
    (hf : tsupport f ⊆ j.box) : FitsLow j.D f := by
  obtain ⟨_, hv⟩ := h
  exact fitsLow_of_packed hv.packed hd hf

/-! ### Covariance -/

lemma pull_sym {f : ℋ TenF} {A : ℋ (Pt → Mat 4)} {x : ℋ Pt} {d : ℋ (Fin 4 → ℝ)}
    {s : ℋ ℝ}
    (hf : K.g.Sym ⊤ f x d s) (hA : K.g.Sym ⊤ A x d 1) :
    K.g.Sym ⊤ (fun y => pullSym (A y) (f y)) x d s := by
  simp only [pullSym_apply]
  have h := ((hf.clm unpackCLM).pull hA).clm packCLM
  simpa only [packCLM_apply, unpackCLM_apply, one_mul, mul_one] using! h

variable [c.Ready]

/-- Cancel a pull to aligned coordinates with a pull back to lab. -/
lemma lab_round_trip {p : Aug.Play c} (hp : p.Charts (mid c)) (f : TenF) :
    pullTen p.psi (pullTen p.phi f) = f :=
  hp.pull_psi_phi (by budget c []) f

variable (hd : j.root.Deck j.D)
include hd

lemma psi_reg (x : Pt) : CAt ⊤ j.base.psi x := hd.psi x trivial

lemma lab_cancel (f : TenF) (x : Pt) :
    pullSym (jac j.base.psi x) (pullTen j.base.phi f (j.base.psi x)) = f x := by
  rw [← pullTen_eq]
  exact congrFun (lab_round_trip hd.host.solves.charts f) x

lemma psi_det (x : Pt) : (jac j.base.psi x).det ≠ 0 :=
  (hd.host.solves.charts.psi_det (by budget c []) _).ne'

end

/-! ### High-frequency differentiation -/

namespace Song
open scoped PD

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unit complex exponential. -/
@[expose]
def tone (k w : ℝ) (φ : E → ℝ) (y : E) : ℂ :=
  Complex.exp ((k * w * φ y : ℝ) * Complex.I)

/-- Real wave with complex scalar coefficient. -/
@[expose]
def line (k w : ℝ) (b : ℂ) (φ : E → ℝ) (v : E → F) (y : E) : F :=
  (b * tone k w φ y).re • v y

private lemma step (k w : ℝ) (b : ℂ) {φ : E → ℝ} {v : E → F} {x : E}
    (hφ : CAt 1 φ x) (hv : CAt 1 v x) (i : ι) :
    pd i (line k w b φ v) x =
      k • line k w (b * (Complex.I * w)) φ (fun y => pd i φ y • v y) x +
        line k w b φ (pd i v) x := by
  unfold line tone
  pdiff
  simp only [add_left_inj, smul_smul]
  congr 1
  rw [← Complex.re_mul_ofReal, ← Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.ofReal_mul]
  ac_rfl

variable {φ : ℋ (E → ℝ)} {v : ℋ (E → F)} {x : ℋ E}
    (w : ℝ) {b : ℋ ℂ}

lemma tone_sym (K : Scale) (hφ : L.g.Sym ⊤ φ x 1 1) :
    L.g.Sym ⊤ (tone K.val w φ) x (fun _ => K.val) 1 := by
  have h : L.g.Dom (K.val * w) K.val := by dominance only
  exact (((Gauge.Sym.const h).mul hφ).drift.reprice (fun _ => K.one_dom)
    (fun _ => by simpa using Gauge.Dom.refl)).phase

lemma line_sym (hb : L.g.Dom b 1) (hφ : L.g.Sym ⊤ φ x 1 1)
    (hv : L.g.Sym ⊤ v x (fun _ => K.val) 1) :
    L.g.Sym ⊤ (line K.val w b φ v) x (fun _ => K.val) 1 := by
  simpa only [one_mul] using!
    (((Gauge.Sym.const hb).mul (tone_sym w K hφ)).clm Complex.reCLM).smul hv

local notation "k" => (K.val)

variable {f : ℋ (E → F)}
    (hb : K.g.Dom b 1)
    (hφ : K.g.Sym ⊤ φ x 1 1)
    (hv : K.g.Sym ⊤ v x 1 1)
    (he : K.g.Sym ⊤ (f - line K.val w b φ v) x (fun _ => K.val) (a K.val))
include hb hφ hv he

private lemma reg : UCAt ⊤ f x := by
  simpa using! he.uc.add (line_sym w hb hφ (hv.cost_iso K.one_dom)).uc

/-- Scaled differentiation. The derivative hitting `v` fits the error. -/
private lemma advance (i : ι) : K.g.Sym ⊤
    (k⁻¹ • pd i f - line k w (b * (Complex.I * w)) φ (fun y => pd i φ y • v y)) x
    (fun _ => k) (a k) := by
  have hm : K.g.Dom (1 : ℋ ℝ) (a k * k) := by unfold a; dominance only
  have hd := (he.pd (l := ⊤) i le_top).add ((line_sym (v := pd i v) w hb hφ
    (by simpa using (hv.pd (l := ⊤) i le_top).cost_iso K.one_dom)).mono hm)
  refine (((Gauge.Sym.const (Gauge.Dom.refl (a := k⁻¹))).smul hd).mono ?_).congr ?_
  · dominance only
  · evt [reg w hb hφ hv he 1 le_top, (line_sym w hb hφ (hv.cost_iso K.one_dom)).uc 1 le_top,
      hφ.uc 1 le_top, hv.uc 1 le_top] with hf hl hp hv
    filter_upwards [hf.ev_nat, hl.ev_nat, hp.ev_nat, hv.ev_nat] with y hf hl hp hv
    simp only [Pi.sub_apply, Pi.smul_apply]
    pdiff
    rw [step _ _ _ hp hv, ← sub_sub, sub_add_cancel, smul_sub, inv_smul_smul₀ K.pos.ne']

/-- For leading term `Re(b tone) v`, read the whole leading scaled jet:
each derivative contributes an `i w dφ` multiplying the complex coefficient. -/
lemma jet (u : List ι) :
    K.g.Dom
      ((k^u.length)⁻¹ • pds u f x -
        (b * tone k w φ x * (Complex.I * w)^u.length).re •
          (u.map (fun i => pd i φ x)).prod • v x) (a k) := by
  induction u using List.reverseRecOn generalizing f v b with
  | nil => simpa [line] using he.val
  | append_singleton u i ih =>
    have ha := advance w hb hφ hv he i
    refine (ih ?_ ?_ ha).congr ?_
    · dominance only [hb]
    · simpa using (hφ.pd (l := ⊤) i le_top).smul hv
    · evt [(reg w hb hφ hv he).pd (l := ⊤) i le_top u.length le_top] with hf
      have hs : pds u (k⁻¹ • pd i f) x = k⁻¹ • pds u (pd i f) x :=
        pds_clm (k⁻¹ • ContinuousLinearMap.id ℝ F) u hf
      rw [pds_snoc, hs]
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        List.length_append, List.length_singleton, pow_succ, mul_inv, smul_smul, mul_assoc]
      congr 4
      ac_rfl

end Song

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
