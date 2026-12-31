module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

/-!
# Comparing finite perturbations to the reference cycle

Projection from `Cycle` to one-block hypotheses, and jet estimates,
especially `base_diff`: settings control propagates to the frozen data
before adding channels. We work in the ordinary dominance gauge with
a positive infinitesimal scale ε.

* `Pulse k ε f x g y` tracks f relative to g at x tending to y,
  difference f-g bounded by O(ε) at x up to k derivatives. Used for
  estimating smooth postcomposition in the low extension.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open Set Filter Topology ER Wave Cyl Cyl.Stow

variable {k l : ℕ∞} {ε : ℋ ℝ}

namespace Cycle
variable {bc : Boundary} {R a L : ℝ} {s : Settings} {g : TenF} (h : Cycle k bc R a L s g)
include h

theorem blockOK : BlockOK k (box R a L) s g :=
  ⟨h.base.mono (fun _ hx => hx.2), by
    obtain ⟨d, hd, hc⟩ := h.channels
    exact ⟨d, hd, hc.lower le_top⟩,
    fun x hx => h.field _ hx.2, fun x hx => h.temporal _ hx.2⟩

theorem seamed : ∃ d > 0, s.Seamed ⊤ (interior (box R a L)) d a L := by
  obtain ⟨d, hd, hc⟩ := h.channels
  refine ⟨d, hd, h.period, ?_, hc, h.ends⟩
  rw [interior_box]
  exact fun _ hx => hx.1

theorem start : LawLink (strip a (a+L)) 0 (s.repeated a L) s.law := by
  obtain ⟨_, _, hs⟩ := h.seamed
  exact hs.start h.periodic.Lambda

theorem data_eq : EqOn ((s.repeated a L).freeze g).data (s.law.freeze g).data (strip a (a+L)) :=
  (h.start.freeze (.refl g)).data.eqOn

theorem solves_one (x) (hx : x ∈ box R a L) : s.law.F g x = 0 := by
  rw [← (h.start.F (.refl g)).eqOn (show x ∈ strip a (a+L) from hx.1)]
  exact h.solves _ hx.2

theorem lower (hl : l ≤ k) : Cycle l bc R a L s g :=
  { h with
    field := fun _ hx => (h.field _ hx).lower hl
    base := h.base.lower hl }

end Cycle

section
variable {ι E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Comparing f to the fixed g. Difference bounded on the scale ε, through k. -/
structure Pulse (k : ℕ∞) (ε : ℋ ℝ) (f : ℋ (E → F)) (x : ℋ E)
    (g : E → F) (y : E) : Prop where
  tiny : Tiny ε
  point : Cv x y
  regular : CAt k g y
  diff : Flat k (f - g) x ε

namespace Pulse

variable {f : ℋ (E → F)} {x : ℋ E} {g : E → F} {y : E}

theorem cv (h : Pulse k ε f x g y) : CvJet k f x g y :=
  flat_cv h.diff h.tiny.cv h.regular h.point

theorem lower (h : Pulse k ε f x g y) (hl : l ≤ k) : Pulse l ε f x g y :=
  ⟨h.tiny, h.point, h.regular.lower hl, h.diff.lower hl⟩

theorem fixed (ht : Tiny ε) (hp : Cv x y) (hr : CAt k g y) : Pulse k ε g x g y :=
  ⟨ht, hp, hr, by simp only [sub_self]; exact Gauge.Sym.zero⟩

theorem prod (h : Pulse k ε f x g y) {f' : ℋ (E → G)} {g' : E → G}
    (h' : Pulse k ε f' x g' y) :
    Pulse k ε (fun z => (f z, f' z)) x (fun z => (g z, g' z)) y :=
  ⟨h.tiny, h.point, h.regular.prodMk h'.regular, h.diff.prodMk h'.diff⟩

theorem const (ht : Tiny ε) (hp : Cv x y) {u : ℋ F} {v : F}
    (hd : ordinary.Dom (u - v) ε) :
    Pulse k ε (fun _ => u) x (fun _ => v) y :=
  ⟨ht, hp, contDiffAt_const, Gauge.Sym.const hd⟩

theorem pi {κ : Type} [Nonempty κ] [Fintype κ] {f : ℋ (E → κ → F)} {g : E → κ → F}
    (h : ∀ i, Pulse k ε (fun z => f z i) x (fun z => g z i) y) :
    Pulse k ε f x g y := by
  inhabit κ
  exact ⟨(h default).tiny, (h default).point,
    contDiffAt_pi.mpr (fun i => (h i).regular), Gauge.Sym.pi (fun i => (h i).diff)⟩

/-- Cost of composing: one extra derivative for the fixed outer function. -/
theorem post [FiniteDimensional ℝ F] [CompleteSpace G]
    (h : Pulse k ε f x g y) (q : F → G) (hr : CAt (k+1) q (g y)) :
    Pulse k ε (q ∘ f) x (q ∘ g) y :=
  let c := CvJet.fixed h.regular h.point
  ⟨h.tiny, h.point, (hr.lower le_self_add).comp y h.regular,
    h.diff.post_sub c.sym h.tiny c.val hr⟩

theorem pre {κ : Type} [Axes G κ] [Fintype ι] {x : ℋ G} {y : G} {q : G → E}
    (h : Pulse k ε f (q x) g (q y)) (hp : Cv x y) (hr : CAt k q y) :
    Pulse k ε (f ∘ q) x (g ∘ q) y :=
  ⟨h.tiny, hp, h.regular.comp y hr, h.diff.comp (CvJet.fixed hr hp).sym.drift.fits_one⟩

theorem pd (h : Pulse k ε f x g y) (i) (hl : l+1 ≤ k) :
    Pulse l ε (pd i f) x (pd i g) y := by
  refine ⟨h.tiny, h.point, h.regular.pd i hl, (h.diff.pd' i hl).congr ?_⟩
  have hk : (↑(1 : ℕ) : ℕ∞) ≤ k := le_add_self.trans hl
  evt [h.cv.uc 1 hk, (CvJet.fixed h.regular h.point).uc 1 hk] with hu hv
  filter_upwards [hu.ev_nat, hv.ev_nat] with _ u v
  exact (pd_sub i u.diff1 v.diff1).symm

theorem congr (h : Pulse k ε f x g y) {f' : ℋ (E → F)} (he : Ev (f' =ᶠ[𝓝 x] f)) :
    Pulse k ε f' x g y :=
  ⟨h.tiny, h.point, h.regular, h.diff.congr (he.mono fun h => h.sub (.refl ..))⟩

end Pulse
end

variable {D : Set (X 4)} {s₀ : Settings}

section
variable {s : Settings} {a : ℝ}

theorem Near.mono (h : Near k D s s₀ a) {D' a'}
    (hd : D' ⊆ D) (hl : l ≤ k) (ha : a ≤ a') : Near l D' s s₀ a' :=
  ⟨h.gauge, h.constraint, h.cap, h.scale, h.Lambda.trans ha,
    jbd_mono h.ell hd (by gcongr) ha,
    jbd_mono h.conn hd hl ha, jbd_mono h.T hd hl ha, jbd_mono h.b hd hl ha, jbd_mono h.f hd hl ha⟩

theorem reg_of_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X 4 → E} (hg : COn k g D) (hd : JetsBd k (f - g) D a) : COn k f D := by
  rw [← sub_add_cancel f g]
  exact fun _ hx => (hd.smooth _ hx).add (hg _ hx)

theorem Near.base (h : Near k D s s₀ a) (hr : s₀.RegBase k D) : s.RegBase k D :=
  ⟨reg_of_sub hr.ell h.ell, reg_of_sub hr.conn h.conn, reg_of_sub hr.T h.T,
    reg_of_sub hr.b h.b, reg_of_sub hr.f h.f⟩

theorem Near.same (h : Near k D s s₀ a) : SameChannels s s₀ :=
  ⟨h.gauge, h.constraint, h.cap, h.scale⟩

end

variable {s : ℋ Settings}

theorem base_diff_a (hr : s₀.RegBase k D) (h : Ev (Near k D s s₀ ε)) :
    JetDom k (s.base.a - s₀.base.a) D ε := by
  intro x hx
  refine Gauge.Sym.pi ?_
  rintro (_ | _ | _ | _)
  · exact ((JetDom.of_bd (h.mono Near.ell)).sub_grad
      (hr.ell.lower le_add_self) x hx).apply _
  · exact ((JetDom.of_bd (h.mono Near.conn) x hx).apply _).apply _
  · exact (JetDom.of_bd (h.mono Near.T) x hx).apply _
  · exact (JetDom.of_bd (h.mono Near.b) x hx).apply _

theorem base_diff_lam (hc : IsCompact D) (hr : s₀.RegBase k D)
    (ht : Tiny ε) (h : Ev (Near k D s s₀ ε)) :
    JetDom k (s.base.lam - s₀.base.lam) D ε := by
  intro x hx
  obtain ⟨y, hy, hp⟩ := exists_cv_mem hc hx
  have ha : ordinary.Dom (s.Lambda - s₀.Lambda) ε :=
    .of_le (h.mono fun h => h.Lambda.trans (le_abs_self _))
  have he : Pulse (k+1) ε s.ell x s₀.ell y :=
    ⟨ht, hp, hr.ell _ hy, JetDom.of_bd (h.mono Near.ell) x hx⟩
  exact (((Pulse.const ht hp ha).prod (he.lower le_self_add)).post
    (fun p => p.1 * Real.exp (2 * p.2))
    (contDiffAt_fst.mul (contDiffAt_const.mul contDiffAt_snd).exp)).diff

/-- Propagate `Near` through one derivative of settings data: control the base
frozen data difference on scale ε (the base log-scale has two extra derivatives here). -/
theorem base_diff (hc : IsCompact D) (hr : s₀.RegBase (k+1) D)
    (ht : Tiny ε) (h : Ev (Near (k+1) D s s₀ ε)) :
    JetDom k (s.base.data - s₀.base.data) D ε :=
  data_dom (base_diff_a hr h) ((base_diff_lam hc hr ht h).lower le_self_add)
    ((JetDom.of_bd (h.mono Near.f)).lower le_self_add)
    (fun _ hx => (Ports.base_a hr hx).lower le_add_self)

variable {n : ℕ} {a : ℝ}

theorem words_finite {ι : Type} [Finite ι] (n : ℕ) :
    {w : List ι | (w.length : ℕ∞) ≤ n}.Finite := by
  simpa only [Nat.cast_le] using List.finite_length_le ι n

theorem jbd_cv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {g : X 4 → E}
    (hc : IsCompact D) (h : JetsCv n D f g) (ha : 0 < a) :
    Ev (JetsBd n (f-g) D a) := by
  have point : Ev (∀ x ∈ D, CAt n (f-g) x ∧
      ∀ w : List (Fin 4), ↑w.length ≤ (n : ℕ∞) → ‖pds w (f-g) x‖ ≤ a) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨y, hy, hp⟩ := exists_cv_mem hc hx
    have t := h _ hx _ hy hp
    have u := t.sub (CvJet.fixed t.reg hp)
    simp only [sub_self] at u
    refine Ev.and (u.uc n le_rfl) ((eventually_all_finite (words_finite n)).mpr fun w hw => ?_)
    exact (u.cv w hw).norm.eventually (ge_mem_nhds (by rwa [pds_zero, norm_zero]))
  exact point.mono fun h => ⟨fun x hx => (h x hx).1, fun w hw x hx => (h x hx).2 w hw⟩

theorem near_cv (hc : IsCompact D) (h : SettingsCv n D s s₀) (ha : 0 < a) :
    Ev (Near n D s s₀ a) := by
  have hl : Ev (|s.Lambda - s₀.Lambda| ≤ a) :=
    (h.Lambda.sub_const _).norm.eventually (ge_mem_nhds (by rwa [sub_self, norm_zero]))
  evt [h.same, hl, jbd_cv (n := n+1) hc h.ell ha, jbd_cv hc h.conn ha,
    jbd_cv hc h.T ha, jbd_cv hc h.b ha, jbd_cv hc h.f ha] with same hl he hc ht hb hf
  exact ⟨same.gauge, same.constraint, same.cap, same.scale, hl, he, hc, ht, hb, hf⟩

theorem huge_inv (h : Huge ε) : Tiny ε⁻¹ := by
  have hpos := h.one.mono (fun h => zero_lt_one.trans_le h)
  refine ⟨hpos.mono (fun h => inv_pos.mpr h), fun hh => h.big ?_⟩
  simpa only [one_mul] using (hh.mul (Gauge.Dom.refl (a := ε))).trans
    (Gauge.Dom.refl.congr (hpos.mono fun h => (inv_mul_cancel₀ h.ne').symm))

theorem exists_tiny {P : ℋ (ℝ → Prop)} (h : ∀ a : ℝ, 0 < a → Ev (P a)) :
    ∃ ε : ℋ ℝ, Tiny ε ∧ Ev (P ε) := by
  by_contra! H
  obtain ⟨C, hC, hh⟩ := of_huge (P := fun c => ¬ P c⁻¹)
    (fun c hc => Ev.not_iff.mpr (H _ (huge_inv hc)))
  exact Ev.not_iff.mp hh (h _ (inv_pos.mpr (zero_lt_one.trans_le hC)))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
