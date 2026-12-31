module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.SubMul
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Carrier calculus in powers

Uniform estimates and algebra operations on envelope arrays (Far.1).
Here:

* Merger calculus (`CarrierOK.merge_eq`, `merge_zero`, `merge_global`).
* Operations on envelopes, including `Env.diff`, `Env.mul`.
* Compatibility with realization: exact for `diff`, modulo negligible
  (`Null` on the output view) for `mul`.
* Low factors: `Env.mul_low` (also modulo negligible).

Then see `Carrier.API` for recovery of components.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

open scoped Accelerate FastAdditive

variable {K : Scale} {α : Type}

/-! ## The carrier hypotheses and mergers -/

open scoped Est EvRW PD Price

variable {d l : View K (X 4)} {c : ℋ (Carrier α)} {δ f g a b : ℝ}

namespace CarrierOK
open scoped Dominance

theorem restrict (hc : d.CarrierOK c δ)
    (h : ∀ x : ℋ (X 4), l.has x → d.has x) :
    l.CarrierOK c δ := /-impl-/ by
  have hs : l.bare.Sub d.bare := fun x hx => ⟨h x hx, .refl⟩
  exact
    { hc with
      phase := fun p hp x hx => hc.phase p hp x (h x hx)
      grad_global := fun p hp => (hc.grad_global p hp).restrict hs
      mask_global := fun p hp => (hc.mask_global p hp).restrict hs
      low := fun x hx => hc.low x (h x hx)
      flip_support := fun p x hx => hc.flip_support p x (h x hx)
      stable := fun p x y hx hy => hc.stable p x y (h x hx) (h y hy)
      grad := fun p x hx => hc.grad p x (h x hx)
      mask := fun p x hx => hc.mask p x (h x hx)
      sep := fun p q x hx => hc.sep p q x (h x hx)
      exists_join := fun p r x hx => hc.exists_join p r x (h x hx) }

theorem weigh (hc : d.CarrierOK c δ) (w : ℋ (X 4 → ℝ)) :
    (d.weigh w).CarrierOK c δ := /-impl-/
  hc.restrict fun _ => id

theorem bare (hc : d.CarrierOK c δ) :
    d.bare.CarrierOK c δ := /-impl-/
  hc.weigh _

/-! Existence and uniqueness of the near-frequency output. -/

section Join

variable {p r q s : ℋ α} {x : ℋ (X 4)}

theorem sep_of_allowed (hc : d.CarrierOK c δ) (hx : d.has x)
    (hp : K.Allowed c p x) (hq : K.Allowed c q x) (hne : Ev (p ≠ q)) :
    K.Lo 1 (c.grad q x - c.grad p x) := /-impl-/ by
  refine hc.sep _ _ _ hx hp hq.mem hne fun hm => ?_
  have h : Ev ((1 : ℝ) = 0) := by
    evt [hc.mask _ _ hx hq, hm] with h₁ h₀
    exact h₁.self_of_nhds.symm.trans h₀.self_of_nhds
  exact one_ne_zero (Ev.const_iff.mp h)

theorem grad_lf (hc : d.CarrierOK c δ) : Ev (c.grad c.lf = 0) := /-impl-/ by
  evt [hc.phase_lf] with h
  funext x i
  simp [Carrier.grad, h, pd]

theorem grad_lo (hc : d.CarrierOK c δ) (hx : d.has x)
    (hp : K.Allowed c p x) (hne : Ev (p ≠ c.lf)) :
    K.Lo 1 (c.grad p x) := /-impl-/ by
  refine (hc.sep_of_allowed hx hp (hc.low _ hx) hne).neg.congr ?_
  evt [hc.grad_lf] with h
  rw [h, Pi.zero_apply, zero_sub, neg_neg]

theorem joins (hc : d.CarrierOK c δ) (hx : d.has x)
    (hp : K.Allowed c p x) (hr : K.Allowed c r x) :
    ∃ q : ℋ α, K.Joins c p r q x := /-impl-/ by
  obtain ⟨q, hq, hd⟩ := hc.exists_join p r x hx hp hr
  exact ⟨q, hp, hr, hq, (Scale.Bd.of_dom hd.val).mono (by price [hc.small])⟩

theorem unique (hc : d.CarrierOK c δ) (hx : d.has x)
    (hq : K.Joins c p r q x) (hs : K.Joins c p r s x) :
    Ev (q = s) := /-impl-/ by
  by_contra h
  have L := hc.sep_of_allowed hx hq.out hs.out (Ev.not_iff.mpr h)
  have b : K.Bd 0.5 (c.grad s x - c.grad q x) := by
    simpa only [Carrier.defect, sub_sub_sub_cancel_left] using hq.defect.sub hs.defect
  exact Scale.not_lo_iff.mpr ⟨_, by price, b⟩ L

theorem defect (hc : d.CarrierOK c δ) (hx : d.has x)
    (h : K.Joins c p r q x) :
    K.g.Sym ⊤ (c.defect p r q) x (fun _ => K.val ^ δ) (K.val ^ δ) := /-impl-/ by
  obtain ⟨s, hs, hd⟩ := hc.exists_join p r x hx h.left h.right
  have he := hc.unique hx h (s := s)
    ⟨h.left, h.right, hs, (Scale.Bd.of_dom hd.val).mono (by price [hc.small])⟩
  evrw [he]
  exact hd

/-! Behavior of merger coefficients as germs. For allowed inputs and
the unique output: exactly the residual wave (`merge_eq`), which
has low cap (`twist`). For allowed inputs and any other output:
zero (`merge_zero`); if the mask doesn't already kill the term, we
can use frequency separation from the legitimate output. The crude
bounds on the frequency test guarantee continuity. -/

theorem cis_sym {φ : ℋ (X 4 → ℝ)} {N : ℋ ℝ} (hφ : UCAt ⊤ φ x)
    (hg : ∀ i, K.g.Sym ⊤ (pd i φ) x (fun _ => N) N) :
    K.g.Sym ⊤ (fun y => Carrier.cis (φ y)) x (fun _ => N) 1 := /-impl-/ by
  have hd : K.g.Drift ⊤ φ x (fun _ => N) 1 := .of_pd_top hφ (by simpa only [one_mul] using hg)
  simpa only [Carrier.cis, mul_comm Complex.I] using hd.phase

theorem twist (hc : d.CarrierOK c δ) (hx : d.has x)
    (h : K.Joins c p r q x) :
    K.g.Sym ⊤ (c.twist p r q) x (fun _ => K.val ^ δ) 1 := /-impl-/ by
  have hp := hc.phase _ h.left.mem _ hx
  have hr := hc.phase _ h.right.mem _ hx
  have hq := hc.phase _ h.out.mem _ hx
  refine cis_sym ?_ fun i => ?_
  · simpa only [sub_eq_add_neg] using (hp.add hr).add hq.neg
  refine ((hc.defect hx h).apply i).congr ?_
  evt [hp 1 le_top, hr 1 le_top, hq 1 le_top] with hp hr hq
  filter_upwards [hp.ev_nat, hr.ev_nat, hq.ev_nat] with y hp hr hq
  pdiff
  rfl

theorem test_band (hc : d.CarrierOK c δ)
    (hp : Ev (p ∈ c.charges)) (hr : Ev (r ∈ c.charges)) (hq : Ev (q ∈ c.charges)) :
    d.bare.Band 0 0.001 3 (fun y =>
      (c.defect p r q y ⬝ᵥ c.defect p r q y) / K.val) := /-impl-/ by
  unfold dotProduct Carrier.defect
  simp only [div_eq_mul_inv]
  est [hc.grad_global p hp, hc.grad_global r hr, hc.grad_global q hq] <;> price only

theorem merge_eq (hc : d.CarrierOK c δ) (hx : d.has x)
    (h : K.Joins c p r q x) :
    Ev (c.merge K.val p r q =ᶠ[nhds x] c.twist p r q) := /-impl-/ by
  have hd : K.Bd δ (c.defect p r q x) := .of_dom (hc.defect hx h).val
  have he : Ev (((c.defect p r q x ⬝ᵥ c.defect p r q x) / K.val) < 1) := by
    simp only [← len_sq_dot]
    dominance only [hd.len, hc.small]
  evt [he, hc.mask _ _ hx h.out,
    (hc.test_band h.left.mem h.right.mem h.out.mem).uc _ hx 0 le_top] with he hm htest
  filter_upwards [hm, htest.continuousAt.eventually (gt_mem_nhds he)] with y hm hy
  dsimp only [Carrier.merge]
  rw [Real.smoothTransition.one_of_one_le, hm, Pi.one_apply, mul_one,
    Complex.ofReal_one, one_mul]
  price only [hy]

theorem merge_zero (hc : d.CarrierOK c δ) (hx : d.has x)
    (hp : K.Allowed c p x) (hr : K.Allowed c r x) (hq : Ev (q ∈ c.charges))
    (h : ¬ K.Joins c p r q x) :
    Ev (c.merge K.val p r q =ᶠ[nhds x] 0) := /-impl-/ by
  by_cases hm : Ev (c.mask q =ᶠ[nhds x] 0)
  · evt [hm]
    filter_upwards [hm] with y hy
    simp [Carrier.merge, hy]
  obtain ⟨s, hs⟩ := hc.joins hx hp hr
  have hne : Ev (s ≠ q) := Ev.not_iff.mpr fun he => h (by evrw [←he]; exact hs)
  have hg := hc.sep _ _ _ hx hs.out hq hne hm
  have hd : K.Lo 1 (c.defect p r q x) := by
    have h := hg.neg.add (Scale.not_lo_iff.mpr ⟨_, by price, hs.defect⟩)
    simpa only [Carrier.defect, neg_sub, sub_add_sub_cancel'] using h
  have ht : Ev (2 < ((c.defect p r q x ⬝ᵥ c.defect p r q x) / K.val)) := by
    simp only [← len_sq_dot]
    dominance only [hd.len]
  evt [ht, (hc.test_band hp.mem hr.mem hq).uc _ hx 0 le_top] with ht t
  filter_upwards [t.continuousAt.eventually (lt_mem_nhds ht)] with y hy
  dsimp only [Carrier.merge, Pi.zero_apply]
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul, Complex.ofReal_zero, zero_mul]
  price only [hy]

end Join

/-! Wave estimates. Global rough bounds on merger coefficients
(needed for negligibility when an input isn't allowed). -/

theorem wave_global (hc : d.CarrierOK c δ) {q : ℋ α} (hq : Ev (q ∈ c.charges)) :
    d.bare.Band 0 1.01 0 (c.wave q) := /-impl-/ by
  rw [band_zero_bare (by price)]
  intro x hx
  have hg := (hc.grad_global q hq).widen (by price : (0.001 : ℝ) ≤ 1.01)
  simp only [Real.rpow_zero]
  exact cis_sym (hc.phase _ hq x hx) fun i => (hg.bare_sym (by price) x hx).apply i

theorem wave (hc : d.CarrierOK c δ) {q : ℋ α} {x : ℋ (X 4)} (hx : d.has x)
    (hq : K.Allowed c q x) :
    K.g.Sym ⊤ (c.wave q) x (fun _ => K.val) 1 := /-impl-/ by
  refine cis_sym (hc.phase _ hq.mem x hx) fun i =>
    ((hc.grad q x hx hq).apply i).cost fun j => ?_
  dominance only [hc.small]

private theorem smooth_band {g : ℋ (X 4 → ℝ)} (hg : d.bare.Band 0 0.001 3 g) :
    d.bare.Band 0 4 0 (fun x => Real.smoothTransition (g x)) := /-impl-/ by
  rw [band_zero_bare (by price)]
  simp only [Real.rpow_zero]
  intro x hx
  refine Gauge.Drift.smoothTransition (.of_pd_top (hg.uc x hx) fun i => ?_)
  simp only [one_mul]
  exact ((hg.pd i).grow (by price) |>.widen (by price)).bare_sym (by price) x hx

theorem merge_global (hc : d.CarrierOK c δ) {p r q : ℋ α}
    (hp : Ev (p ∈ c.charges)) (hr : Ev (r ∈ c.charges)) (hq : Ev (q ∈ c.charges)) :
    d.bare.Band 0 4 0 (c.merge K.val p r q) := /-impl-/ by
  have ht : d.bare.Band 0 4 0 (c.twist p r q) := by
    unfold Carrier.twist
    simp only [sub_eq_add_neg, Carrier.cis_add, Carrier.cis_neg]
    change d.bare.Band 0 4 0 (fun y => c.wave p y * c.wave r y * star (c.wave q y))
    est [hc.wave_global hp, hc.wave_global hr, hc.wave_global hq] <;> price only
  have hf := smooth_band (g := fun y => 2 - (c.defect p r q y ⬝ᵥ c.defect p r q y) / K.val)
    (d := d) (by est [hc.test_band hp hr hq] <;> price only)
  unfold Carrier.merge
  dsimp only
  est [hc.mask_global _ hq] <;> price only

/-! Lift a couple identities to sequences. -/

theorem realize_pure {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hc : d.CarrierOK c δ) (u : ℋ (X 4 → E)) :
    Ev (c.realize (c.pure u) = u) := /-impl-/ by
  evt [hc.low_mem, hc.phase_lf] with h1 h2
  exact c.realize_pure h1 h2 u

theorem realize_rev {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] [StarModule ℂ E]
    (hc : d.CarrierOK c δ) (u : ℋ (α → X 4 → E)) :
    Ev (c.realize (c.rev u) = star (c.realize u)) := /-impl-/ by
  refine Ev.imp_iff.mp (.all (fun h => c.realize_rev h u)) ?_
  exact Ev.forall_imp.mpr hc.flip

end CarrierOK

/-! ## Envelope operations -/

variable {r : View K (X 4)} {E : Type} [NormedAddCommGroup E]
    {u v : ℋ (α → X 4 → E)}

private theorem SubMul.restrict_left {P : ℋ (X 4) → Prop} (h : d.SubMul l r) :
    (d.restrict P).SubMul (l.restrict P) r := /-impl-/ by
  rintro x ⟨hx, hP⟩
  exact ⟨⟨(h x hx).1, hP⟩, (h x hx).2⟩

namespace Env

section Real
variable [NormedSpace ℝ E]

theorem mono (hu : d.Env c f a u) (h : a ≤ b) :
    d.Env c f b u := /-impl-/
  ⟨fun q hq => (hu.band q hq).grow h, hu.support⟩

theorem raise (hu : d.Env c f b u) (h : f ≤ g) :
    d.Env c g b u := /-impl-/
  ⟨fun q hq => (hu.band q hq).widen h, hu.support⟩

theorem restrict (hu : d.Env c f b u) (h : l.Sub d) :
    l.Env c f b u := /-impl-/ by
  refine ⟨fun q hq => (hu.band q hq).restrict h, fun q hq => (hu.support q hq).restrict ?_⟩
  intro x hx
  exact ⟨⟨(h x hx.1).1, hx.2⟩, (h x hx.1).2⟩

theorem congr (hu : d.Env c f b u) (h : Ev (u = v)) :
    d.Env c f b v := /-impl-/ by
  refine ⟨fun q hq => (hu.band q hq).congr ?_, fun q hq => (hu.support q hq).congr ?_⟩ <;>
    evt [h] <;> rw [h]

theorem zero : d.Env (E := E) c f b 0 := /-impl-/
  ⟨fun _ _ => .zero, fun _ _ => .zero⟩

theorem add (hu : d.Env c f b u) (hv : d.Env c f b v) :
    d.Env c f b (u + v) := /-impl-/
  ⟨fun q h => (hu.band q h).add (hv.band q h), fun q h => (hu.support q h).add (hv.support q h)⟩

theorem neg (hu : d.Env c f b u) :
    d.Env c f b (-u) := /-impl-/
  ⟨fun q h => (hu.band q h).neg, fun q h => (hu.support q h).neg⟩

theorem sub (hu : d.Env c f b u) (hv : d.Env c f b v) :
    d.Env c f b (u - v) := /-impl-/
  ⟨fun q h => (hu.band q h).sub (hv.band q h), fun q h => (hu.support q h).sub (hv.support q h)⟩

theorem map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hu : d.Env c f b u) (L : E →L[ℝ] F) :
    d.Env c f b (fun q x => L (u q x)) := /-impl-/
  ⟨fun q h => (hu.band q h).map L, fun q h => (hu.support q h).map L⟩

theorem pi {ι : Type} [Fintype ι] {w : ℋ (α → X 4 → ι → E)}
    (h : ∀ i : ι, d.Env c f b (fun q x => w q x i)) :
    d.Env c f b w := /-impl-/
  ⟨fun q hq => Band.pi (a := fun i x => w q x i) fun i => (h i).band q hq,
    fun q hq => Null.pi (a := fun i x => w q x i) fun i => (h i).support q hq⟩

theorem apply {ι : Type} [Fintype ι] {w : ℋ (α → X 4 → ι → E)}
    (h : d.Env c f b w) (i : ι) :
    d.Env c f b (fun q x => w q x i) := /-impl-/
  ⟨fun q hq => (h.band q hq).eval i, fun q hq => (h.support q hq).eval i⟩

private theorem both
    (h : ∀ q : ℋ α, Ev (q ∈ c.charges) →
      d.Band 0 f b (u q) ∧ (d.restrict fun x => ¬ K.Allowed c q x).Null (u q)) :
    d.Env c f b u := /-impl-/
  ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩

theorem sum {ι : Type} (s : ℋ (Finset ι)) {w : ℋ (ι → α → X 4 → E)}
    (hs : K.Bd 0 (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → d.Env c f b (w i)) :
    d.Env c f b (∑ i ∈ s, w i) := /-impl-/ by
  refine both fun q hq => ?_
  simp only [Finset.sum_apply, Finset.sum_fn (α := X 4)]
  refine ⟨?_, Null.hsum ⟨0, hs⟩ (fun i hi => (h i hi).support q hq)⟩
  rw [← add_zero b]
  exact Band.hsum hs (fun i hi => (h i hi).band q hq)

open Classical in
/-- Project onto any internal subfamily, preserving bounds. -/
theorem select (hu : d.Env c f b u) (s : ℋ (Set α)) :
    d.Env c f b (fun q => if q ∈ s then u q else 0) := /-impl-/ by
  refine both fun q hq => ?_
  by_cases h : Ev (q ∈ s)
  · have he : Ev (u q = if q ∈ s then u q else 0) := h.mono fun h => (ite_eq_left h).symm
    exact ⟨(hu.band q hq).congr he, (hu.support q hq).congr he⟩
  · have he : Ev (0 = if q ∈ s then u q else 0) := (Ev.not_iff.mpr h).mono fun h => (ite_eq_right h).symm
    exact ⟨Band.zero.congr he, Null.zero.congr he⟩

theorem renew [FiniteDimensional ℝ E] (hu : d.Env c f a u) (hr : d.Reg f)
    (h : ∀ q : ℋ α, Ev (q ∈ c.charges) → d.Bd b (u q)) :
    d.Env c f b u := /-impl-/
  ⟨fun q hq => hr.renew_bd (hu.band q hq).cap (h q hq), hu.support⟩

theorem pd (hu : d.Env c f b u) (hf : 0 ≤ f) (i : Fin 4) :
    d.Env c f (b + f) (fun q => StableAttractors.pd i (u q)) := /-impl-/ by
  exact ⟨fun q h => ((hu.band q h).pd i).grow (by price), fun q h => (hu.support q h).pd i⟩

theorem pure (hc : d.CarrierOK c δ) {w : ℋ (X 4 → E)} (h : d.Band 0 f b w) :
    d.Env c f b (c.pure w) := /-impl-/ by
  refine both fun q hq => ?_
  by_cases he : Ev (q = c.lf)
  · refine ⟨h.congr ?_, fun n b x hx => False.elim (hx.2 ?_)⟩
    · evt [he]
      rw [he, Carrier.pure_lf]
    · evrw [he]
      exact hc.low x hx.1
  · have he := (Ev.not_iff.mpr he).mono fun hn => (c.pure_eq_zero w hn).symm
    exact ⟨Band.zero.congr he, Null.zero.congr he⟩

end Real

variable [NormedSpace ℂ E]

theorem rev [StarAddMonoid E] [StarModule ℂ E] [FiniteDimensional ℂ E]
    (hu : d.Env c f b u) (hc : d.CarrierOK c δ) :
    d.Env c f b (c.rev u) := /-impl-/ by
  let : FiniteDimensional ℝ E := .trans ℝ ℂ _
  let L : E →L[ℝ] E := LinearMap.toContinuousLinearMap (starLinearEquiv ℝ).toLinearMap
  refine both fun q hq => ?_
  have hf := hc.flip q hq
  have hf' : Ev (c.flip q ∈ c.charges) := hf.mono fun h => h.1
  refine ⟨(hu.band _ hf').map L, ((hu.support _ hf').map L).restrict ?_⟩
  intro x hx
  refine ⟨⟨hx.1, fun ha => hx.2 ?_⟩, .refl⟩
  have he : Ev (c.flip (c.flip q) = q) := hf.mono fun h => h.2.1
  evrw [←he]
  exact hc.flip_support _ x hx.1 ha

theorem smul {z : ℋ ℂ} (hu : d.Env c f b u) (hz : K.Bd a z) :
    d.Env c f (a + b) (z • u) := /-impl-/
  ⟨fun q hq => (hu.band q hq).const_smul hz,
    fun q hq => (hu.support q hq).const_smul ⟨_, hz⟩⟩

theorem smul_field {z : ℋ (X 4 → ℂ)} (hu : r.Env c f b u)
    (hz : l.Band 0 f a z) (h : d.SubMul l r) :
    d.Env c f (a + b) (fun q x => z x • u q x) := /-impl-/ by
  let L := ContinuousLinearMap.lsmul ℝ ℂ (E := E)
  exact ⟨fun q hq => hz.bilin (hu.band q hq) L h, fun q hq =>
    (hu.support q hq).bilin hz.cap L.flip h.flip.restrict_left⟩

/-! ## Differentiation of envelopes and realization -/

-- begin internal

/-- Estimate on a support P and off it separately. -/
private theorem assemble
    (P : ℋ α → ℋ (X 4) → Prop)
    (ha : ∀ q x, P q x → K.Allowed c q x)
    (h : ∀ q : ℋ α, Ev (q ∈ c.charges) →
      (d.restrict (P q)).Band 0 f b (u q) ∧
      (d.restrict fun x => ¬ P q x).Null (u q)) :
    d.Env c f b u := by
  refine both fun q hq => ?_
  obtain ⟨hb, hn⟩ := h q hq
  constructor
  · intro n x hx
    by_cases hp : P q x
    · exact hb n x ⟨hx, hp⟩
    · exact hn _ _ x ⟨hx, hp⟩
  · exact hn.restrict fun x hx => ⟨⟨hx.1, mt (ha q x) hx.2⟩, .refl⟩

/-- Charge-dependent multipliers with rough global bounds,
good bounds only on charge support. -/
private theorem symbol {z : ℋ (α → X 4 → ℂ)} (hu : d.Env c f b u) (g : ℝ)
    (hz : ∀ q : ℋ α, Ev (q ∈ c.charges) →
      (d.restrict (K.Allowed c q)).bare.Band 0 f a (z q) ∧ d.bare.Cap g (z q)) :
    d.Env c f (b + a) (fun q x => z q x • u q x) := by
  rw [add_comm b a]
  refine assemble _ (fun _ _ => id) fun q hq => ?_
  obtain ⟨hb, hg⟩ := hz q hq
  exact ⟨((hu.band q hq).restrict restrict_sub).smul_left hb,
    (hu.support q hq).smul_left (hg.restrict restrict_sub.bare)⟩

-- end internal

theorem grad (hu : d.Env c f b u) (hc : d.CarrierOK c δ) (hf : δ ≤ f) (i : Fin 4) :
    d.Env c f (b + 1) (fun q x => (Complex.I * c.grad q x i) • u q x) := /-impl-/ by
  refine hu.symbol 0.001 fun q hq => ?_
  have hb : (d.restrict (K.Allowed c q)).bare.Band 0 δ 1 (c.grad q) := by
    rw [band_zero_bare hc.nonneg]
    intro x hx
    simpa only [Real.rpow_one] using hc.grad _ x hx.1 hx.2
  constructor
  · est [hb.widen hf] <;> price only
  · exact ⟨1.01, by est [hc.grad_global q hq] <;> price only⟩

theorem diff (hu : d.Env c f b u) (hc : d.CarrierOK c δ)
    (hf : δ ≤ f) (hf' : f ≤ 1) (i : Fin 4) :
    d.Env c f (b + 1) (c.diff i u) := /-impl-/
  ((hu.pd (hc.nonneg.trans hf) i).mono (by price)).add (hu.grad hc hf i)

theorem realize (hu : d.Env c f b u) (hc : d.CarrierOK c δ) (hf : f ≤ 1) :
    d.Band 0 1 b (c.realize u) := /-impl-/ by
  have hz : d.Env c 1 b (fun q y => c.wave q y • u q y) := by
    rw [← add_zero b]
    refine (hu.raise hf).symbol 1.01 fun q hq => ⟨?_, (hc.wave_global hq).cap⟩
    rw [band_zero_bare (by price)]
    intro x hx
    simpa only [Real.rpow_one, Real.rpow_zero] using hc.wave hx.1 hx.2
  rw [← add_zero b]
  exact Band.hsum hc.count hz.band

theorem realize_diff (hu : d.Env c f b u) (hc : d.CarrierOK c δ)
    (i : Fin 4) {x : ℋ (X 4)} (hx : d.has x) :
    Ev (c.realize (c.diff i u) =ᶠ[nhds x] StableAttractors.pd i (c.realize u)) := /-impl-/ by
  have h : Ev (∀ q ∈ c.charges, CAt 1 (c.phase q) x ∧ CAt 1 (u q) x) :=
    Ev.forall_imp.mpr fun q hq =>
      (hc.phase q hq x hx 1 le_top).and ((hu.band q hq).uc x hx 1 le_top)
  evt [h]
  filter_upwards [c.charges.eventually_all.mpr fun q hq =>
    ((h q hq).1.ev (by simp)).and ((h q hq).2.ev (by simp))] with y hy
  unfold Carrier.realize Carrier.wave Carrier.cis
  rw [pd_sum]
  · refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hp, hu⟩ := hy q hq
    pdiff
    rw [Carrier.diff, Carrier.grad, smul_add, smul_smul, add_comm]
  · intro q hq
    obtain ⟨hp, hu⟩ := hy q hq
    apply CAt.diff1
    est

/-! ## Products

Expand in pairs of input charges, with a multiplication kernel.
For `Env.mul` it's the merger coefficient; when proving identities,
an error kernel. Rough global bounds suffice where inputs vanish.
-/

section Product

variable {s t : ℋ (α → X 4 → ℂ)} {p r' : ℋ α}

-- begin internal

/-- Vanishing criterion for interactions against a kernel.
Need germ zeros only when both inputs are on allowed support and the
second factor isn't globally null. -/
private theorem interaction_null (hs : l.Env c f a s) (ht : r.Env c f b t)
    (h : d.SubMul l r) (hp : Ev (p ∈ c.charges)) (hr : Ev (r' ∈ c.charges))
    {m : ℋ (X 4 → ℂ)} (hm : d.bare.Band 0 4 0 m)
    (hz : ∀ x : ℋ (X 4), d.has x →
      K.Allowed c p x → K.Allowed c r' x → ¬ r.Null (t r') → Ev (m =ᶠ[nhds x] 0)) :
    d.Null (fun y => m y * (s p y * t r' y)) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  intro n e x hx
  by_contra bad
  -- Then neither input can be negligible on a subview (domain
  -- restriction) containing x.
  have live {P : ℋ (X 4) → Prop} (hP : P x) :
      ¬ (d.restrict P).Null (fun y => s p y * t r' y) := fun hn =>
    bad (hn.mul_left (hm.cap.restrict restrict_sub.bare) n e x ⟨hx, hP⟩)
  have left {P : ℋ (X 4) → Prop} (hP : P x) : ¬ (l.restrict P).Null (s p) := fun hn =>
    live hP (hn.bilin (ht.band r' hr).cap L h.restrict_left)
  have right {P : ℋ (X 4) → Prop} (hP : P x) : ¬ (r.restrict P).Null (t r') := fun hn =>
    live hP (hn.bilin (hs.band p hp).cap L.flip h.flip.restrict_left)
  have h0 := hz x hx
    (of_not_not fun h => left h (hs.support p hp))
    (of_not_not fun h => right h (ht.support r' hr))
    (fun hn => right (P := fun _ => True) trivial (hn.restrict restrict_sub))
  apply bad
  refine Gauge.Sym.zero.congr ?_
  evt [h0]
  filter_upwards [h0] with y hy
  rw [hy, Pi.zero_apply, zero_mul]

-- end internal

/-- Off legitimate mergers, the interaction contributes negligibly. -/
theorem merge_null (hs : l.Env c f a s) (ht : r.Env c f b t)
    (h : d.SubMul l r) (hc : d.CarrierOK c δ)
    {p r' q : ℋ α} (hp : Ev (p ∈ c.charges)) (hr : Ev (r' ∈ c.charges)) (hq : Ev (q ∈ c.charges)) :
    (d.restrict fun x => ¬ K.Joins c p r' q x).Null
      (fun y => c.merge K.val p r' q y * (s p y * t r' y)) := /-impl-/
  hs.interaction_null ht (d := d.restrict _) (fun x hx => h x hx.1) hp hr
    ((hc.merge_global hp hr hq).restrict restrict_sub.bare)
    fun _ hx h1 h2 _ => hc.merge_zero hx.1 h1 h2 hq hx.2

/-- Multiplication with charge merger. -/
theorem mul (hs : l.Env c f a s) (ht : r.Env c f b t) (h : d.SubMul l r)
    (hc : d.CarrierOK c δ) (hf : δ ≤ f) :
    d.Env c f (a + b) (c.mul K.val s t) := /-impl-/ by
  have he : Ev ((∑ p ∈ c.charges, ∑ r ∈ c.charges, fun q y =>
      c.merge K.val p r q y * (s p y * t r y)) = c.mul K.val s t) := by
    evt []
    funext q y
    simp only [Finset.sum_apply, Carrier.mul, Carrier.zip, smul_eq_mul]
  refine congr ?_ he
  refine sum _ hc.count fun p hp => sum _ hc.count fun r hr => ?_
  refine assemble (K.Joins c p r) (fun _ _ hj => hj.out) fun q hq => ?_
  refine ⟨?_, hs.merge_null ht h hc hp hr hq⟩
  have hm : (d.restrict (K.Joins c p r q)).bare.Band 0 δ 0 (c.merge K.val p r q) := by
    rw [band_zero_bare hc.nonneg]
    intro x hx
    simp only [Real.rpow_zero]
    exact (hc.twist hx.1 hx.2).congr (hc.merge_eq hx.1 hx.2)
  have hb := (hs.band p hp).bilin (ht.band r hr) (ContinuousLinearMap.mul ℝ ℂ) h
  simpa only [zero_add] using! (hb.restrict restrict_sub).mul_left (hm.widen hf)

-- begin internal

private def discrepancy (c : Carrier α) (k : ℝ) (p r : α) (x : X 4) : ℂ :=
  (∑ q ∈ c.charges, c.wave q x * c.merge k p r q x) -
    c.wave p x * c.wave r x

private theorem discrepancy_zero (hc : d.CarrierOK c δ)
    {x : ℋ (X 4)} (hx : d.has x)
    (hp : K.Allowed c p x) (hr : K.Allowed c r' x) :
    Ev (discrepancy c K.val p r' =ᶠ[nhds x] 0) := by
  classical
  obtain ⟨q, hj⟩ := hc.joins hx hp hr
  have he : Ev (∀ s ∈ c.charges.erase q, c.merge K.val p r' s =ᶠ[nhds x] 0) := by
    refine Ev.forall_imp.mpr fun s hs => ?_
    simp only [Finset.mem_erase, Ev.and_iff] at hs
    exact hc.merge_zero hx hp hr hs.2 (fun h =>
      Ev.not_iff.mp hs.1 (hc.unique hx h hj))
  evt [he, hj.out.mem, hc.merge_eq hx hj] with he hq h
  filter_upwards [h, (c.charges.erase q).eventually_all.mpr he] with y h he
  rw [discrepancy, Finset.sum_eq_single_of_mem q hq]
  · rw [h, Carrier.wave_mul_twist, sub_self, Pi.zero_apply]
  · intro s hs hne
    rw [he s (Finset.mem_erase.mpr ⟨hne, hs⟩), Pi.zero_apply, mul_zero]

-- end internal

/-- Compatibility of multiplication with realization.
Pairwise error kernel (`discrepancy`) vanishes locally for pairs
of allowed inputs: precisely one output, with correct twist. -/
theorem realize_mul (hs : l.Env c f a s) (ht : r.Env c f b t)
    (h : d.SubMul l r) (hc : d.CarrierOK c δ) :
    d.Null (c.realize (c.mul K.val s t) - c.realize s * c.realize t) := /-impl-/ by
  have he : Ev ((fun y => ∑ p ∈ c.charges, ∑ r ∈ c.charges,
        discrepancy c K.val p r y * (s p y * t r y)) =
      c.realize (c.mul K.val s t) - c.realize s * c.realize t) := by
    evt []
    funext y
    simp only [discrepancy, Carrier.realize, Carrier.mul, Carrier.zip,
      Pi.sub_apply, Pi.mul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply congrArg₂ (· - ·)
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  refine Null.congr ?_ he
  refine Null.hsum ⟨_, hc.count⟩ fun p hp => Null.hsum ⟨_, hc.count⟩ fun r hr => ?_
  refine hs.interaction_null ht h hp hr ?_ (fun _ hx hap har _ => discrepancy_zero hc hx hap har)
  unfold discrepancy
  est [fun q : ℋ α => hc.merge_global (q := q) hp hr,
    fun q : ℋ α => hc.wave_global (q := q), hc.count] <;> (first | assumption | price only)

/-! ## Low factors -/

-- begin internal

open Classical in
private def delta (p r q l : α) : ℂ := if r = l then if p = q then 1 else 0 else 0

private theorem merge_low (hc : d.CarrierOK c δ) {y : ℋ (X 4)} (hy : d.has y)
    {p r q : ℋ α} (hp : K.Allowed c p y) (hr : Ev (r = c.lf))
    (hq : Ev (q ∈ c.charges)) :
    Ev (c.merge K.val p r q =ᶠ[nhds y] fun _ => delta p r q c.lf) := by
  have hj : K.Joins c p c.lf p y := by
    refine ⟨hp, hc.low y hy, hp, .congr .zero ?_⟩
    evt [hc.grad_lf] with h
    simp [Carrier.defect, h]
  by_cases he : Ev (p = q)
  · evt [he, hr, hc.phase_lf, hc.merge_eq hy hj] with he hr hl hj
    filter_upwards [hj] with z hz
    rw [← he, hr, hz]
    simp [delta, Carrier.twist, hl, Carrier.cis]
  · have h := hc.merge_zero hy hp hj.right hq (fun h => he (hc.unique hy hj h))
    evt [Ev.not_iff.mpr he, hr, h] with he hr h
    rw [hr]
    simpa only [delta, ite_true, ite_eq_right he] using! h

-- end internal

/-- With a low right factor (in powers), multiplication is ordinary. -/
theorem mul_low (hs : l.Env c f a s) (ht : r.Env c f b t)
    (h : d.SubMul l r) (hc : d.CarrierOK c δ)
    (low : ∀ r' : ℋ α, Ev (r' ∈ c.charges) → Ev (r' ≠ c.lf) → r.Null (t r'))
    (q : ℋ α) (hq : Ev (q ∈ c.charges)) :
    d.Null (fun y => c.mul K.val s t q y - s q y * t c.lf y) := /-impl-/ by
  have he : Ev ((fun y => ∑ p ∈ c.charges, ∑ r ∈ c.charges,
        (c.merge K.val p r q y - delta p r q c.lf) * (s p y * t r y)) =
      fun y => c.mul K.val s t q y - s q y * t c.lf y) := by
    evt [hc.low_mem, hq] with hl hq
    funext y
    simp only [sub_mul, Finset.sum_sub_distrib, Carrier.mul, Carrier.zip, smul_eq_mul]
    refine congrArg₂ (· - ·) rfl ?_
    classical
    simp [delta, ite_mul, hl, hq]
  refine Null.congr ?_ he
  refine Null.hsum ⟨_, hc.count⟩ fun p hp => Null.hsum ⟨_, hc.count⟩ fun r' hr => ?_
  refine hs.interaction_null ht h hp hr ?_ ?_
  · have hd : K.Bd 0 (delta p r' q c.lf) := by
      refine (K.const_bd (1 : ℂ)).mono_left ?_
      evt []
      unfold delta
      split_ifs <;> simp
    exact (hc.merge_global hp hr hq).sub (.restrict (.const hd) bare_sub_all)
  · intro y hy hap _ hl
    have he : Ev (r' = c.lf) := of_not_not fun ne => hl (low r' hr (Ev.not_iff.mpr ne))
    evt [merge_low hc hy hap he hq] with hj
    filter_upwards [hj] with z hz
    rw [hz, sub_self, Pi.zero_apply]

end Product

end Env

/-! ## Null envelopes -/

theorem EnvNull.env [NormedSpace ℝ E] (hu : d.EnvNull c u) :
    d.Env c f b u := /-impl-/
  ⟨fun q hq => (hu q hq).band, fun q hq => (hu q hq).restrict restrict_sub⟩

theorem EnvNull.realize [NormedSpace ℂ E] (hu : d.EnvNull c u) (hc : d.CarrierOK c δ) :
    d.Null (c.realize u) := /-impl-/ by
  unfold Carrier.realize
  exact Null.hsum ⟨_, hc.count⟩ fun q hq => (hu q hq).smul_left (hc.wave_global hq).cap

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
