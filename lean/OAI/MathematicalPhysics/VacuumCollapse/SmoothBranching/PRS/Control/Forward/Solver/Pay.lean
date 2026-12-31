module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Solver.Book

/-!
# Pay for chamber interactions

First, the localized negative estimate
for a residual with angular cancellation in radar coordinates. Then the two
classes, and the diffraction argument giving the rough criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Solver

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra WJ
open Stab Stab.Laser Stab.Laser.Focus Filter EAlg Roll
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## From angular cancellation to a negative estimate -/

namespace Angular
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open ContinuousLinearMap

def packet : X →L[ℝ] E →L[ℝ] Current E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ContinuousLinearMap.pi fun i => v i • ContinuousLinearMap.id ℝ E
      map_add' := by intros; ext; exact add_smul ..
      map_smul' := by intros; ext; exact mul_smul .. }

lemma packet_apply (v : X) (g : E) (i : Fin 4) :
    packet v g i = v i • g := rfl

lemma rule {v : X → X} {g : X → E} {x : X}
    (hv : DifferentiableAt ℝ v x) (hg : DifferentiableAt ℝ g x) :
    flux (fun y => packet (v y) (g y)) x =
      flux v x • g x + fderiv ℝ g x (v x) := by
  simp only [flux_eq, pd_bilinear packet hv hg, Pi.add_apply, packet_apply,
    Finset.sum_add_distrib, Finset.sum_smul, fderiv_apply_eq_sum_pd]

variable {I : Type} {c : Channel I}
variable (i j : Fin 3) {χ κ : Hy (X → X)} {x : Hy X}

lemma Frame.spatial (f : Frame c χ κ x) :
    κ x i.succ ≲[c.W.sub] c.R x := by
  have h : Ev (|κ x i.succ| ≤ radius (κ x)) :=
    .of_forall ((norm_le_pi_norm (sp (κ x)) i).trans (norm_le_rad _))
  ugrow [h, f.size, rr_size c.W (κ x), c.W.K_pos]

lemma Frame.wind (f : Frame c χ κ x) :
    ‖rot i j χ (κ x)‖ ≲[c.W.sub] c.R x := by
  change ‖κ x i.succ • grad χ (κ x) j.succ - κ x j.succ • grad χ (κ x) i.succ‖ ≲[_] _
  vgrow [f.spatial i, f.spatial j, f.raw]

lemma Frame.wind_deriv (f : Frame c χ κ x) (k : Fin 4) :
    ‖pd k (rot i j χ) (κ x)‖ ≲[c.W.sub] 1 := by
  have e : Ev (pd k (rot i j χ) (κ x) =
      ((if i.succ = k then (1:ℝ) else 0) • grad χ (κ x) j.succ +
        κ x i.succ • hess χ (κ x) k j.succ) -
      ((if j.succ = k then (1:ℝ) else 0) • grad χ (κ x) i.succ +
        κ x j.succ • hess χ (κ x) k i.succ)) := by
    filter_upwards [f.germ] with _ h
    have d (n : Fin 4) : DifferentiableAt ℝ (pd n χ) (κ x) :=
      (h.2.2.1.pd n (m := 1) (by decide)).differentiableAt (by decide)
    unfold rot
    rw [pd_fun_sub, pd_fun_smul, pd_fun_smul, pd_proj, pd_proj]
    · rfl
    all_goals fun_prop
  vgrow [e, f.spatial i, f.spatial j, f.raw, f.second]

omit [NormedSpace ℝ E] in
lemma nsum {b : Budget} {ι : Type} {s : Finset ι} {f : Hy (ι → E)}
    (h : ∀ i, ‖f i‖ ≲[b] 1) : ‖∑ i ∈ s, f i‖ ≲[b] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    vgrow [h i, ih]

lemma Frame.deriv (f : Frame c χ κ x) (k : Fin 4) :
    ‖pd k (rot i j χ ∘ κ) x‖ ≲[c.W.sub] 1 := by
  have e : Ev (pd k (rot i j χ ∘ κ) x =
      ∑ l, grad κ x k l • pd l (rot i j χ) (κ x)) :=
    f.germ.mono fun h => (pd_comp ((cd_rot i j h.2.2.1 (m := 1) (by decide)).differentiableAt
      (by decide)) (h.2.2.2.differentiableAt (by decide))).trans (fderiv_apply_eq_sum_pd ..)
  have h : ‖∑ l, grad κ x k l • pd l (rot i j χ) (κ x)‖ ≲[c.W.sub] 1 :=
    nsum fun l => by vgrow [f.wind_deriv i j l, f.back]
  vgrow [e, h]

lemma Frame.div (f : Frame c χ κ x) :
    flux (rot i j χ ∘ κ) x ≲[c.W.sub] 1 := by
  simp only [flux_eq]
  have h : ‖∑ k, pd k (rot i j χ ∘ κ) x k‖ ≲[c.W.sub] 1 :=
    nsum fun k => by vgrow [f.deriv i j k]
  ugrow [h]

variable {d : Hy (X → ℝ)} {A : Hy ℝ}

/-- One angular term. Transfer rotation to the transported wind v,
write the chamber divergence, pay only the zeroth-order div v error
(the round multiplier contributes nothing). -/
lemma single {F : Hy (X → E)}
    (hl : c.Wide 1 d)
    (hf : ∀ x : Hy X, Focus.Active d x → Frame c χ κ x)
    (hr : ∀ x : Hy X, Focus.Active d x → Ev (rot i j (d ∘ χ) (κ x) = 0))
    (hb : ∀ x : Hy X, Focus.Active d x → c.R x ^ 3 * d x ≲[c.W.sub] A)
    (hs : ∀ x : Hy X, Focus.Active d x → Ev (ContDiffAt ℝ 1 F (κ x)))
    (hm : c.Rings fun x M => Focus.Active d x → ‖F (κ x)‖ ≺₀[c.W.sub] M) :
    c.Short (fun x => d x • rot i j F (κ x)) A := by
  let v : Hy (X → X) := rot i j χ ∘ κ
  let g : Hy (X → E) := fun x => d x • F (κ x)
  have cd (x : Hy X) (hx : Focus.Active d x) :
      Ev (ContDiffAt ℝ 1 v x ∧ ContDiffAt ℝ 1 g x) := by
    filter_upwards [(hf x hx).germ, hl.cd x, hs x hx] with _ k p q
    exact ⟨(cd_rot i j k.2.2.1 (by decide)).comp x k.2.2.2, p.smul (q.comp x k.2.2.2)⟩
  let J : Hy (X → Current E) := fun x => packet (v x) (g x)
  have loc : Focus.Loc (Focus.Active d) 1 J :=
    (show Focus.Loc (Focus.Active d) 1 d from ⟨hl.sm, hl.cp, id⟩).over
      (fun x hx => (cd x hx).mono fun h =>
        ((packet (E := E)).contDiff.contDiffAt.comp x h.1).clm_apply h.2)
      (fun _ hx => (hush hx).mono fun e => by simp only [J, g, e, zero_smul, map_zero])
  refine ⟨_, loc.mono (fun _ hx => hl.loc hx), ?_⟩
  roll_maj [hm] with x M h
  by_cases hx : Focus.Active d x
  swap
  · have q := (loc.flux_lower (m := 0) (by decide)).off hx
    vgrow [q, loc.off hx, hush hx]
  have e : Ev (d x • rot i j F (κ x) - flux J x = -(flux v x • g x)) := by
    filter_upwards [(hf x hx).germ, hr x hx, cd x hx, hl.diff x, hs x hx]
      with _ k round sm dd ff
    have vs := sm.1.differentiableAt (by decide)
    have gs := sm.2.differentiableAt (by decide)
    have ds : DifferentiableAt ℝ d (χ (κ x)) := by rwa [k.1]
    have cs := k.2.2.1.differentiableAt (by decide)
    have l : g ∘ χ =ᶠ[𝓝 (κ x)] fun y => (d ∘ χ) y • F y :=
      k.2.1.mono fun y hy => congrArg (fun z => d (χ y) • F z) hy
    have u := rot_congr i j l
    rw [rot_comp i j (by rwa [k.1]) cs, k.1,
      rot_smul i j (ds.comp _ cs) (ff.differentiableAt (by decide)), round, zero_smul, zero_add,
      Function.comp_apply, k.1] at u
    change fderiv ℝ g x (v x) = _ at u
    rw [rule vs gs, u, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub]
  have f := hf x hx
  unfold J v g at *
  constructor
  · simp only [Function.comp_apply]
    vgrow [h hx, f.wind i j, hb x hx]
  · vgrow [h hx, e, f.div i j, hb x hx]

lemma sum {ι : Type} {F : Hy (ι → X → E)} (s : Finset ι)
    (h : ∀ j, c.Short (F j) A) : c.Short (fun x => ∑ j ∈ s, F j x) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Channel.Short.direct
    roll_maj [] with x M
    vgrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- Turn a local angular compensation into the chamber negative estimate.
`F` is in radar coordinates; the majorants use chamber coordinates throughout. -/
lemma short {F : Hy (Fin 3 → Fin 3 → X → E)} {f : Hy (X → E)}
    (a : Ev (A ≠ 0))
    (hl : c.Wide 1 d)
    (hf : ∀ x : Hy X, Focus.Active d x → Frame c χ κ x)
    (hr : ∀ x : Hy X, Focus.Active d x → Ev (∀ i j, rot i j (d ∘ χ) (κ x) = 0))
    (hb : ∀ x : Hy X, d x ≲[c.W.sub] 1)
    (hs : ∀ i j : Fin 3, ∀ x : Hy X, Focus.Active d x → Ev (ContDiffAt ℝ 1 (F i j) (κ x)))
    (hm : c.Rings fun x M => Focus.Active d x →
      (∀ i j : Fin 3, ‖F i j (κ x)‖ ≺₀[c.W.sub] M) ∧
      ‖(rr c.W.K (κ x)^3 / A) • f x - ∑ i, ∑ j, rot i j (F i j) (κ x)‖ ≺₀[c.W.sub] M) :
    c.Short (d • f) A := by
  let b : Hy (ℝ → ℝ) := fun r => A / r^3
  let p : Hy (X → ℝ) := fun x => b (rr c.W.K (κ x)) • d x
  have cd (x : Hy X) : Ev (ContDiffAt ℝ 1 b (rr c.W.K (κ x))) :=
    (rr_ne c.W (κ x)).mono fun n => contDiffAt_const.div (contDiffAt_id.pow _) (pow_ne_zero _ n)
  have loc : c.Wide 1 p := hl.smul fun x hx => filter_all _ =>
    ((¡(cd x)).comp (κ x) (((rr_info _).1.of_le (by decide)).contDiffAt)).comp x
      (¡(hf x hx).germ).2.2.2
  have sub (x : Hy X) (hx : Focus.Active p x) : Focus.Active d x :=
    hx.mono fun h => tsupport_smul_subset_right (fun y => b (rr c.W.K (κ y))) d h
  let G : Hy (X → E) := fun x => ∑ i, ∑ j, rot i j (F i j) (κ x)
  have t : c.Short (fun x => p x • G x) A := by
    simp only [G, Finset.smul_sum]
    refine sum _ fun i => sum _ fun j => single i j loc
      (fun x hx => hf x (sub x hx)) ?_ ?_ (fun x hx => hs i j x (sub x hx)) ?_
    · intro x hp
      have hx := sub x hp
      filter_upwards [(hf x hx).germ, hr x hx, cd x, hl.diff x] with _ k round bs ds
      have ds' : DifferentiableAt ℝ d (χ (κ x)) := by rwa [k.1]
      have rs := (rr_info c.W.K).1.differentiable (by decide) (κ x)
      have l : p ∘ χ =ᶠ[𝓝 (κ x)] fun y => (b ∘ rr c.W.K) y • (d ∘ χ) y :=
        k.2.1.mono fun y hy => congrArg (fun z => b (rr c.W.K z) • d (χ y)) hy
      have db := bs.differentiableAt (by decide)
      rw [rot_congr i j l, rot_smul i j (db.comp _ rs)
        (ds'.comp _ (k.2.2.1.differentiableAt (by decide))), round, rot_comp i j db rs,
        (rr_info _).2.2, Pi.zero_apply, map_zero, zero_smul, smul_zero, zero_add]
    · intro x hp
      unfold p b
      vgrow [(hf x (sub x hp)).size, hb x]
    · roll_maj [hm] with x M h hx
      exact (h (sub x hx)).1 i j
  have u : c.Short (fun x => d x • f x - p x • G x) A := by
    apply Channel.Short.direct
    roll_maj [hm] with x M h
    by_cases hx : Focus.Active d x
    · have e : Ev (d x • f x - p x • G x =
          p x • ((rr c.W.K (κ x)^3 / A) • f x - G x)) := by
        filter_upwards [rr_ne c.W (κ x), a] with _ n k
        have j : p x * (rr c.W.K (κ x)^3 / A) = d x := by
          unfold p b
          rw [smul_eq_mul]
          field_simp
        rw [smul_sub, smul_smul, j]
      unfold p b G at *
      vgrow [e, (h hx).2, (hf x hx).size, hb x]
    · unfold p
      vgrow [hush hx]
  simpa only [sub_add_cancel] using! u.add t

end Angular

namespace Book

/-! ## Some estimate helpers -/

section
variable {U V Z : Type} [NormedAddCommGroup U] {b : Budget}
  {u v : Hy U} {p A : Hy ℝ}

lemma o_eq (e : Ev (u = v)) (h : p * ‖v‖ ≺₀[b] A) : p * ‖u‖ ≺₀[b] A := by vgrow [h, e]

lemma o_add (h : p * ‖u‖ ≺₀[b] A) (k : p * ‖v‖ ≺₀[b] A) :
    p * ‖u + v‖ ≺₀[b] A := by vgrow [h, k]

variable [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma o_smul {r : Hy ℝ} (h : p * r * ‖u‖ ≺₀[b] A) :
    p * ‖r • u‖ ≺₀[b] A := by vgrow [h]

lemma o_bil {L : U →L[ℝ] V →L[ℝ] Z} {w : Hy V}
    (h : p * ‖u‖ * ‖w‖ ≺₀[b] A) : p * ‖L u w‖ ≺₀[b] A := by vgrow [h]

lemma o_mv {M : Hy Sq} {w : Hy (Ten ℝ)}
    (h : p * ‖M‖ * ‖w‖ ≺₀[b] A) : p * ‖M *ᵥ w‖ ≺₀[b] A := by
  simp only [FCalc.r_mv]; exact o_bil h

lemma o_res {M : Hy (LC SymIx ℝ)} {w : Hy (Jet2 (Ten ℝ))}
    (h : p * ‖M‖ * ‖w‖ ≺₀[b] A) : p * ‖M.resid w‖ ≺₀[b] A := by
  simp only [FCalc.r_res]; exact o_bil h
end

variable {B : Book} {pay : Force → Prop}
variable {f g u v : Force} {A : Hy ℝ} {x : Hy X}

/-- Pointwise-majorant form of the smallness estimate on chamber sources. -/
abbrev Few (B : Book) (f : Force) (A : Hy ℝ) : Prop :=
  B.c.Rings fun x M => B.Chamber x → B.c.R x ^ 2 * ‖f x‖ ≺₀[B.W.sub] M * A

structure Desk (B : Book) (pay : Force → Prop) : Prop extends B.Ready where
  law : B.c.Pay pay

abbrev Field := Hy (X → Sq)
def mv (F : Field) (u : Force) : Force := fun x => F x *ᵥ u x

variable {F : Field}

def Fee (B : Book) (F : Field) : Prop :=
  ∀ x : Hy X, B.Chamber x → Ev (ContDiffAt ℝ ∞ F x) ∧
    ‖F x‖ ≲[B.W.sub] B.a * B.K / B.c.R x

lemma Fee.loc (t : B.Fee F) (hu : B.c.Comp ∞ u) : B.c.Comp ∞ (mv F u) :=
  hu.bil FCalc.mulVec (fun x hx => (t x (hu.loc hx).1).1)

namespace Desk

variable (d : Desk B pay)
include d

lemma rates : B.c.Rates := d.law.rates

lemma tax : B.Fee B.tax := by
  intro x hx
  have p := d.point x hx
  refine ⟨filter_all _ =>
    (contDiffAt_const (c := B.a * B.K)).smul ((¡p.smE).add ¡p.smH).snd.snd, ?_⟩
  unfold Book.tax LC.c
  vgrow [p.even, p.odd, B.W.a_sub]

lemma div (hx : B.Chamber x) :
    ‖flux B.bend x‖ ≲[B.W.sub] B.a * B.K / B.c.R x := by
  unfold flux
  vgrow [(d.point x hx).dc]

lemma toll : B.Fee B.toll := by
  intro x hx
  obtain ⟨sm, t⟩ := d.tax x hx
  refine ⟨filter_all _ => (¡sm).sub (cd_flux ¡(d.point x hx).smBend (by decide)), ?_⟩
  change ‖B.tax x - flux B.bend x‖ ≲[_] _
  vgrow [t, d.div hx]

lemma song : B.Fee B.song := by
  intro x hx
  have p := d.point x hx
  refine ⟨p.smSong, ?_⟩
  have k := p.song
  unfold Book.p at k
  vgrow! [k, (d.toll x hx).2, d.rates.floor x, B.W.a_sub]

lemma little {n : ℕ∞ω} (hf : B.c.Comp n f) (h : B.Few f A) :
    B.c.D f ≺₀[B.W.sub] A := by
  apply d.rates.d_little
  roll_maj [h] with x M k
  by_cases hx : B.Chamber x
  · exact k hx
  · vgrow [hf.off fun h => hx h.1]

lemma improve (hg : B.c.Comp 0 g) (hp : pay f) (h : B.Few (f - g) 1) : pay g := by
  have hf := (d.law.loc hp).sub hg
  have e : pay (f - g) := d.law.tiny hf (by ugrow [d.little hf h])
  exact d.law.congr (d.law.sub hp e) (.of_forall (sub_sub_cancel ..))

/-! ## Reduction at a returned field -/

/-- To pay for the residual of the quick inversion, we can replace it
(modulo sign) by a payment `g` with a good estimate in the chamber
for the difference from the first-order model. -/
lemma reduce (hu : B.c.Comp ∞ u) (en : B.c.Energy u A) (le : A ≲[B.W.poly] 1)
    (hp : pay g)
    (h : B.Few (fun x => advect (B.bend x) (grad u x) + B.tax x *ᵥ u x - g x) 1) :
    pay (wc (B.c.P - B.c.Q) u) := by
  have hg : B.c.Comp 0 (wc (B.c.P - B.c.Q) u) :=
    Channel.wave0
      (filter_all _ => (¡d.mild.continuousP).sub (¡d.mild.regularQ).continuous) hu
  refine d.improve hg (d.law.neg hp) ?_
  roll_maj [h, en] with x M k low hx
  let error : Hy (Drift SymIx × Sq) :=
    ((B.P x).2 - (B.Q x).2) - (B.bend x, B.tax x)
  have p := d.point x hx
  have e : Ev (-g x - wc (B.c.P - B.c.Q) u x =
      (advect (B.bend x) (grad u x) + B.tax x *ᵥ u x - g x) +
      (advect error.1 (grad u x) + error.2 *ᵥ u x)) := by
    filter_upwards [p.principal] with _ a
    let L := B.P x - B.Q x
    have z : L.a = 0 := sub_eq_zero.mpr a
    change -_ - -(boxJet L.a _ +
        (advect L.b (grad u x) + L.c *ᵥ u x)) =
      _ + (advect (L.b - B.bend x) _ + (L.c - B.tax x) *ᵥ _)
    rw [show boxJet L.a _ = (0 : Ten ℝ) by simp [z, boxJet], map_sub, sub_apply,
      Matrix.sub_mulVec]
    abel
  refine o_eq e (o_add (k hx) (o_add (o_bil ?_) (o_mv ?_)))
  all_goals
    have t : ‖error‖ ≺[B.W.poly] 1 := p.first
    vgrow [t, low, le, d.rates.bound x, B.W.sub_le]

/-! ## Class A -/

/-- In the lower cost range the gradient term is always inexpensive;
we need only pay for the tax on some approximation in X. -/
lemma by_tax (hu : B.c.Comp ∞ u) (en : B.c.Energy u A) (le : A ≺[B.W.sub] B.a⁻¹)
    (hp : pay (mv B.tax v))
    (close : B.c.Rings fun x M =>
      B.c.R x * ‖u x - v x‖ ≺₀[B.W.sub] M * B.a^3) :
    pay (wc (B.c.P - B.c.Q) u) := by
  apply d.reduce hu en (by ugrow [le, B.W.sub_le, B.W.a_poly]) hp
  roll_maj [en, close] with x M h k hx
  simp only [mv, add_sub_assoc, ← Matrix.mulVec_sub]
  refine o_add (o_bil ?_) (o_mv ?_)
  · ugrow [h.2, (d.point x hx).bend, le]
  · ugrow [k, (d.tax x hx).2, B.W.a_pow]

lemma classA (hf : B.c.Comp ∞ f) (le : B.c.D f ≺[B.W.sub] B.a⁻¹)
    (sh : B.c.Short f (B.a^3)) : pay f := by
  refine d.law.test hf (by ugrow [le, B.W.a_sub]) (by ugrow [B.W.a_pos])
    (by ugrow [B.W.a_sub]) sh (fun u r => ?_)
  have hp : pay (mv B.tax 0) :=
    d.law.congr d.law.zero (.of_forall (funext fun x => (Matrix.mulVec_zero (B.tax x)).symm))
  apply d.by_tax r.loc r.energy le hp
  roll_maj [d.rates.x_major r.loc] with x M h
  simp only [Pi.zero_apply, sub_zero]
  ugrow [h, r.small]

lemma odd (hf : B.c.Comp ∞ f) (miss : B.c.Misses f)
    (h : B.Few f B.a⁻¹) : pay f := by
  have le : B.c.D f ≺[B.W.sub] B.a⁻¹ := by ugrow [d.little hf h, B.W.a_pos]
  exact d.classA hf le (d.law.short hf le miss)

/-! ## Class B -/

lemma divergence (hu : B.c.Comp ∞ u) (en : B.c.Energy u A)
    (le : A ≺[B.W.sub] (B.a^2)⁻¹)
    (low : B.c.Xn u ≺₀[B.W.sub] B.a^2) :
    pay (flux (fun x => transfer (B.bend x) (u x))) := by
  have t : B.c.Comp ∞ (fun x => transfer (B.bend x) (u x)) :=
    hu.bil transfer fun x hx => (d.point x (hu.loc hx).1).smBend
  have z := t.flux_lower (m := ∞) (by decide)
  refine d.classA z ?_ (Channel.Short.of_flux (d.rates.wide t.one) ?_)
  · suffices B.Few (flux (fun x => transfer (B.bend x) (u x))) B.a⁻¹ by
      ugrow [d.little z this, B.W.a_pos]
    roll_maj [en, d.rates.x_major hu] with x M h k hx
    have p := d.point x hx
    refine o_eq (filter_all _ => transfer_flux ((¡p.smBend).differentiableAt (by decide))
      ¡(hu.diff x)) (o_add (o_mv ?_) (o_bil ?_))
    · ugrow [k, low, d.div hx, B.W.a_pow]
    · ugrow [h.2, le, p.bend]
  · roll_maj [d.rates.x_major hu] with x M k
    by_cases hx : B.Chamber x
    · apply o_bil
      ugrow [k, low, (d.point x hx).bend]
    · vgrow [t.off fun h => hx h.1]

/-- Pay a force with room either in the D estimate or in direct negative cost.
Split by distance scale. -/
lemma mixed (hf : B.c.Comp ∞ f)
    (h : B.c.Rings fun x M =>
      B.c.R x ^ 3 * ‖f x‖ ≺₀[B.W.sub] M * (B.c.R x + B.a^3)) :
    pay f := by
  obtain ⟨b, sm, band, size⟩ := d.law.buffer (B.a^3) (by ugrow [B.W.a_pos])
  have loc : B.c.Comp ∞ (b • f) :=
    hf.smul fun _ _ => sm.mono fun p => p.contDiffAt
  have hi : pay (b • f) := by
    apply d.law.tiny_of (loc.lower (by decide))
    roll_maj [h] with x M k
    simp only [Pi.smul_apply']
    apply o_smul
    have lo : Ev (B.c.R x ≤ B.a^3 → b x = 0) := band.mono fun e => (e x).1
    by_cases hx : Ev (B.c.R x ≤ B.a^3)
    · ugrow [ev_imp.mp lo hx]
    · ugrow [k, ev_not.mpr hx, size x, B.W.a_pos]
  have q : B.c.Rings (fun x M =>
      B.c.R x ^ 3 * ‖f x - b x • f x‖ ≺₀[B.W.sub] M * B.a^3) := by
    roll_maj [h] with x M k
    refine o_eq (.of_forall (show f x - b x • f x = (1 - b x) • f x by
      rw [sub_smul, one_smul])) (o_smul ?_)
    have hi : Ev (2 * B.a^3 ≤ B.c.R x → 1 - b x = 0) :=
      band.mono fun e a => sub_eq_zero.mpr ((e x).2 a).symm
    by_cases hx : Ev (2 * B.a^3 ≤ B.c.R x)
    · ugrow [ev_imp.mp hi hx]
    · ugrow [k, ev_not.mpr hx, size x, d.rates.pos x]
  have lo : pay (f - b • f) := by
    have le : B.c.D (f - b • f) ≺₀[B.W.sub] B.a⁻¹ := by
      apply d.rates.d_little
      roll_maj [q] with x M k
      simp only [Pi.sub_apply, Pi.smul_apply']
      ugrow [k, d.rates.floor x, B.W.a_pow, B.W.K_pos]
    exact d.classA (hf.sub loc) (by ugrow [le, B.W.a_pos]) (Channel.Short.direct q)
  exact d.law.congr (d.law.add lo hi) (.of_forall (sub_add_cancel ..))

/-- Replay contribution. Song is in class A by cancellation.
The error to the toll is mixed, since its coefficient gains a + 1/(KR). -/
lemma music (hv : B.c.Comp ∞ v) (low : B.c.Xn v ≺₀[B.W.sub] B.a^2)
    (miss : B.c.Misses (mv B.song v)) :
    pay (mv B.toll v) := by
  have loc := d.song.loc hv
  have s : pay (mv B.song v) := by
    apply d.odd loc miss
    roll_maj [d.rates.x_major hv] with x M k hx
    unfold mv
    apply o_mv
    ugrow [k, low, (d.song x hx).2, B.W.a_pow]
  have t : pay (mv B.toll v - mv B.song v) := by
    have z := (d.toll.loc hv).sub loc
    apply d.mixed z
    roll_maj [d.rates.x_major hv] with x M k
    by_cases hx : B.Chamber x
    · simp only [mv, ← Matrix.sub_mulVec]
      apply o_mv
      have e := (d.point x hx).song
      unfold Book.p at e
      ugrow [e, k, low, B.W.a_pow, B.W.a_pos, d.rates.pos x]
    · vgrow [z.off fun h => hx h.1]
  exact d.law.congr (d.law.add t s) (.of_forall (sub_add_cancel ..))

/-- Class B: pay for the second generation via the conservative form.
Use the divergence on the original return u and the toll on the cutoff replay φv. -/
lemma classB (hf : B.c.Comp ∞ f) (h : B.Few f (B.a^2)⁻¹)
    (sh : B.c.Short f (B.a^2)) (echo : B.Echo f) :
    pay f := by
  have le : B.c.D f ≺[B.W.sub] (B.a^2)⁻¹ := by ugrow [d.little hf h, B.W.a_pos]
  refine d.law.test hf le (by ugrow [B.W.a_pos]) (by ugrow [B.W.a_sub]) sh ?_
  intro u r
  obtain ⟨v, φ, _, _, t⟩ := r.replay echo.poly
  have loc := t.loc d.rates
  have gap : B.c.Xn (u - φ • v) ≺[B.W.sub] B.a^3 := by ugrow [t.gap, le]
  have xg := d.rates.x_major (r.loc.sub loc)
  have low : B.c.Xn (φ • v) ≺₀[B.W.sub] B.a^2 := by
    apply d.rates.x_little
    roll_maj [d.rates.x_major r.loc, xg] with x M k j
    vgrow! [k, r.small, j, gap, B.W.a_sub]
  refine d.reduce r.loc r.energy (by ugrow [le, B.W.a_poly, B.W.sub_le])
    (d.law.add (d.divergence r.loc r.energy le r.small)
      (d.music loc low (echo.replay t))) ?_
  roll_maj [xg] with x M k hx
  have e := (d.toll x hx).2
  refine o_eq (v := B.toll x *ᵥ (u x - (φ • v) x)) ?_ (o_mv ?_)
  · filter_upwards [(d.point x hx).smBend, r.loc.diff x] with _ p q
    simp only [Pi.add_apply, mv, Book.toll, Pi.sub_apply, Matrix.mulVec_sub, Matrix.sub_mulVec,
      transfer_flux (p.differentiableAt (by decide)) q]
    abel
  · ugrow [k, e, gap, B.W.a_pow]

/-! ## High-pass residual: reduction to one packet -/

variable {w : Force} {i : Hy UnitID} {s : Hy ℝ}

lemma target_loc (hw : B.c.Comp ∞ w) (hi : Ev (i ∈ B.packets)) :
    B.c.Comp ∞ (B.target i w) :=
  (hw.bil FCalc.mulVec (fun x hx => d.smooth i hi x (hw.loc hx).1)).smul_const _

/-- On the mollified return the even tax has small cost. -/
lemma by_target (hs : Travel.Fine B.W s) (hw : B.c.Liquid s u w)
    (h : ∀ i : Hy UnitID, Ev (i ∈ B.packets) → pay (B.target i w)) :
    pay (mv B.tax w) := by
  let F : Hy (UnitID → X → Ten ℝ) := fun i x => (B.a * B.K) • (B.issue i x *ᵥ w x)
  refine d.improve ((d.tax.loc hw.loc).lower (by decide)) (d.law.sum _ F d.few h) ?_
  roll_maj [hw.ring] with x M k hx
  have p := d.point x hx
  refine o_eq (v := (-(B.a * B.K)) • ((B.E x).c *ᵥ w x)) ?_ (o_smul (o_mv ?_))
  · filter_upwards [p.sum, hw.window] with _ g t
    simp only [F, Pi.sub_apply, Finset.sum_apply, ← Finset.smul_sum, ← Matrix.sum_mulVec,
      mv, Book.tax, Matrix.smul_mulVec]
    by_cases z : w x = 0
    · simp [z]
    have e : (B.E x + B.H x).c = (B.E x).c + (B.H x).c := rfl
    rw [← g (t x (subset_tsupport _ z)), e, Matrix.add_mulVec, smul_add, neg_smul]
    abel
  · have j := p.potential
    unfold Book.p at j
    ugrow [k.1, k.2.2.2.2, j, hs.info]

lemma by_packet (saving : B.c.Saving s) (hf : B.c.Comp ∞ f)
    (le : B.c.D f ≲[B.W.sub] 1) (sh : B.c.Short f (s^8))
    (packet : ∀ u w : Force, Travel.Fine B.W s → B.c.Liquid s u w →
      ∀ i : Hy UnitID, Ev (i ∈ B.packets) → pay (B.target i w)) :
    pay f := by
  have hs : Travel.Fine B.W s := ⟨saving.pos, saving.small, saving.large⟩
  refine d.law.test hf (by ugrow [le, hs.info]) (by ugrow [hs.1]) (by ugrow [hs.2.1]) sh ?_
  intro u r
  obtain ⟨w, hw⟩ := d.law.melt saving r.loc r.window
    (Channel.Energy.mono r.energy le) (by ugrow [r.small]) (by ugrow [r.wave, le])
  refine d.by_tax r.loc r.energy (by ugrow [le, hs.info])
    (d.by_target hs hw (packet u w hs hw)) ?_
  roll_maj [d.rates.x_major (hw.loc.sub r.loc)] with x M h
  ugrow [show Ev (‖u x - w x‖ = ‖w x - u x‖) from .of_forall (norm_sub_rev ..),
    h, hw.cost, hs.info]

/-! ## After diffraction -/

lemma slow_loc (hv : B.c.Comp ∞ v) : B.c.Comp ∞ (wc B.G v) := by
  have k : B.c.Comp ∞ (wc B.c.Q₀ v) :=
    hv.wc fun _ _ => d.mild.smoothQ₀.mono fun q => q.contDiffAt
  suffices Ev (∀ x, wc B.c.Q₀ v x = wc B.G v x) from k.congr (this.mono fun e => funext e)
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Focus.Active v x
  · filter_upwards [(d.point x (hv.loc hx).1).ref] with _ h
    rw [wc, wc, h]
  · exact filter_all _ => (¡(quiet_wc hx _)).trans (¡(quiet_wc hx _)).symm

end Desk

lemma interact_off (F : Op) (hx : ¬Focus.Active v x) :
    Ev (B.interact F v x = 0) := by
  filter_upwards [quiet_j2 hx] with _ z
  rw [interact, z, scaleJ_zero, FCalc.r_res, map_zero, smul_zero]

lemma interact_loc (hv : B.c.Comp ∞ v) {F : Op}
    (sm : ∀ x : Hy X, B.Chamber x → Ev (ContDiffAt ℝ ∞ F x)) :
    B.c.Comp ∞ (B.interact F v) := by
  refine hv.over (fun x hx => ?_) (fun _ hx => interact_off _ hx)
  filter_upwards [sm x (hv.loc hx).1, hv.j2.cd x] with _ m j
  unfold interact
  simp only [FCalc.r_res, scaleJ]
  exact ContDiffAt.const_smul _ ((FCalc.resid.contDiff.contDiffAt.comp x m).clm_apply
    ((j.fst.fst.prodMk (j.fst.snd.const_smul B.K⁻¹)).prodMk (j.snd.const_smul (B.K⁻¹ ^ 2))))

abbrev Light (B : Book) (v : Force) : Prop :=
  B.c.Rings fun x M =>
    B.c.R x * ‖scaleJ B.K⁻¹ (j2 v x)‖ ≺₀[B.W.sub] M * B.a

namespace Desk
variable {w : Force} {i : Hy UnitID} {s : Hy ℝ}
variable (d : Desk B pay)
include d

lemma light_wave (hv : B.c.Comp ∞ v) (j : B.Light v) :
    pay (wc B.P v) := by
  apply d.law.wave hv
  · suffices B.c.Xn v ≺₀[B.W.sub] 1 by ugrow [this]
    apply d.rates.x_little
    roll_maj [j] with x M k
    change B.c.R x * ‖(scaleJ B.K⁻¹ (j2 v x)).1.1‖ ≺₀[_] _
    vgrow [k, B.W.a_sub]
  · roll_maj [j] with x M k
    have e : Ev ((scaleJ B.K⁻¹ (j2 v x)).1 = (v x, B.K⁻¹ • grad v x)) := .of_forall rfl
    vgrow [k, e, d.rates.floor x, B.W.K_pos, B.W.a_sub, B.W.a_pow]

omit d in
/-- The second contrast identity at diffraction scales. -/
lemma contrast (B : Book) (x : Hy X) (v : Force) :
    Ev (wc B.P v x - (wc B.G v x + B.interact B.E v x + B.interact B.H v x) =
      B.K^2 •
        (scaleLC B.K⁻¹ (B.P x - B.G x) - (B.a / B.K) • (B.E x + B.H x)).resid
          (scaleJ B.K⁻¹ (j2 v x))) := by
  filter_upwards [B.W.K_pos] with _ k
  simp only [wc, interact, FCalc.r_res, map_sub, map_add, map_smul,
    sub_apply, smul_apply, add_apply]
  rw [← FCalc.r_res (scaleLC ..), scale_resid,
    FCalc.r_res, map_sub, sub_apply, smul_sub (B.K^2), smul_smul, smul_smul,
    show B.K^2 * B.K⁻¹ ^ 2 = 1 by field_simp,
    show B.K^2 * (B.a / B.K) = B.a * B.K by field_simp,
    one_smul, smul_add]
  abel

/-- Combine wave, odd and even payments to pay the target at a packet.
The even-table response is combined with target and slow wave to make
oddSource, paid by class A. Assume here the odd-table response has
also been paid. -/
lemma finish_target
    (hi : Ev (i ∈ B.packets)) (hw : B.c.Comp ∞ w)
    (hv : B.c.Comp ∞ v) (j : B.Light v)
    (gain : B.Few (B.target i w + wc B.G v) B.a⁻¹)
    (miss : B.c.Misses (B.oddSource i w v))
    (even : pay (B.interact B.H v)) :
    pay (B.target i w) := by
  have loc := d.target_loc hw hi
  have odd : pay (B.oddSource i w v) := by
    refine d.odd ((loc.add (d.slow_loc hv)).add
      (interact_loc hv fun x hx => (d.point x hx).smE)) miss ?_
    roll_maj [gain, j] with x M k jet hx
    refine o_add (k hx) ?_
    unfold interact
    apply o_smul; apply o_res
    ugrow [jet, (d.point x hx).even, B.W.a_pow]
  refine d.improve (loc.lower (by decide))
    (d.law.sub (d.law.add odd even) (d.light_wave hv j)) ?_
  roll_maj [j] with x M jet hx
  refine o_eq (v := -(B.K^2) •
    (scaleLC B.K⁻¹ (B.P x - B.G x) - (B.a / B.K) • (B.E x + B.H x)).resid
      (scaleJ B.K⁻¹ (j2 v x))) ?_ (o_smul (o_res ?_))
  · filter_upwards [contrast B x v] with _ e
    rw [neg_smul, ← e]
    simp only [oddSource, Pi.sub_apply, Pi.add_apply]
    abel
  · ugrow [jet, (d.point x hx).second, d.rates.bound x,
      B.W.K_poly, B.W.a_poly, B.W.sub_le]

/-- Odd-table response: seal off the inner cone, where we have the
cancellation certificate. Class B, provided we have the negative estimate. -/
lemma finish_even (hv : B.c.Comp ∞ v) (j : B.Light v)
    {p : Hy (X → ℝ)} (hp : B.Seal i s v p)
    (outer : B.c.Rings fun x M => Ev (¬(B.template i s).Sheltered x) →
      B.c.R x ^ 2 * ‖B.interact B.H v x‖ ≺₀[B.W.sub] M)
    (sh : Ev (p • B.interact B.H v ≠ 0) → B.c.Short (p • B.interact B.H v) (B.a^2)) :
    pay (B.interact B.H v) := by
  have loc : B.c.Comp ∞ (B.interact B.H v) :=
    interact_loc hv fun x hx => (d.point x hx).smH
  have paid : pay (p • B.interact B.H v) := by
    by_cases z : Ev (p • B.interact B.H v = 0)
    · exact d.law.congr d.law.zero (z.mono fun e => e.symm)
    refine d.classB (loc.smul fun _ _ => hp.smooth.mono fun t => t.1.contDiffAt)
      ?_ (sh (ev_not.mpr z)) hp.echo
    roll_maj [j] with x M jet hx
    unfold interact
    apply o_smul; apply o_smul; apply o_res
    ugrow [jet, hp.bound x, (d.point x hx).odd, B.W.a_pow, B.W.a_pos]
  refine d.improve (loc.lower (by decide)) paid ?_
  roll_maj [outer] with x M k _
  refine o_eq (v := (p x - 1) • B.interact B.H v x)
    (.of_forall (by intro; rw [sub_smul, one_smul]; rfl)) (o_smul ?_)
  by_cases h : Ev ((B.template i s).Sheltered x)
  · by_cases hx : Focus.Active v x
    · ugrow [hp.cover x hx h]
    · vgrow [interact_off (B := B) B.H hx]
  · ugrow [hp.bound x, k (ev_not.mpr h)]

/-! ## Invoking diffraction -/

open Travel

variable {coeff : Force}

lemma input (plan : B.TravelPlan i s coeff)
    (hs : Fine B.W s) (hw : B.c.Liquid s u w) :
    (B.trip i s coeff w).Input := by
  refine ⟨plan.ticket w, ⟨hw.loc.sm, hw.loc.cp, ?_, ?_, hw.crude⟩⟩
  · refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have e : Ev (Focus.h B.W * s ≤ Focus.h B.W) := by ugrow [hs.info]
    exact filter_all _ =>
      ⟨¡(hw.loc.loc hx).1, (abs_le.mp ((¡hw.window) x ¡hx)).1,
        (¡e).trans ((¡hw.away) x ¡hx)⟩
  · change B.c.Rings fun x => Level B.W s (B.c.R x) (B.G x).a x w
    roll_maj [hw.ring] with x M k
    refine ⟨k.1, k.2.2.2.2, k.2.1, k.2.2.1, ?_⟩
    have e : Ev (boxJet (B.G x).a (hess w x) = boxJet (B.c.Q₀ x).a (hess w x)) := by
      by_cases hx : Focus.Active w x
      · filter_upwards [(d.point x (hw.loc.loc hx).1).ref] with _ r
        rw [← r]
      · filter_upwards [quiet_j2 hx] with _ z
        have q : hess w x = 0 := congrArg Prod.snd z
        simp [q, boxJet]
    vgrow [e, k.2.2.2.1]

lemma ahead (k : ‖x‖ ≲[B.W.sub] 1) (p : Ev (-(5 * B.c.T) ≤ x 0)) :
    B.c.Ahead (x 0) := by
  refine ⟨by vgrow [k], ?_⟩
  have q : Ev (0 ≤ max (-x 0) 0 ∧ max (-x 0) 0 ≤ 5 * B.c.T) := filter_all _ =>
    ⟨le_max_right .., max_le (neg_le.mp ¡p)
      (mul_nonneg (by norm_num) (zero_le_one.trans ¡d.rates.time))⟩
  ugrow [q]

lemma field_loc {q : Dual} (out : (B.trip i s coeff w).Output q)
    (pr : B.Proofread i s w (field q)) :
    B.c.Comp ∞ (field q) := by
  refine d.rates.make_comp (out.smooth.mono fun k => k.fst) ?_
  intro x hx
  have t : Focus.Active q x := active <| hx.mono fun nz h => nz (congrArg Prod.fst h)
  have p : Ev ((B.trip i s coeff w).Nook x) := filter_all _ => (¡out.supp) x ¡t
  refine ⟨p.mono fun k => k.1, d.ahead (pr.small x (active hx)) ?_⟩
  filter_upwards [p, d.rates.time] with _ k b
  have h : -(2 * B.c.T) - 0.1 ≤ x 0 := k.2.1
  linarith only [h, b]

lemma seal_loc {p : Hy (X → ℝ)} (hp : B.Seal i s v p)
    (k : Ev (p • B.interact B.H v ≠ 0)) : B.c.Wide 1 p :=
  ⟨hp.smooth.mono (fun t => t.1.of_le (by decide)), hp.smooth.mono (fun t => t.2),
    fun {x} hx => ⟨(hp.tile x hx).rad,
      d.ahead (hp.tile x hx).small (filter_all _ => (¡(hp.past k)) x ¡hx)⟩⟩

omit d in
lemma interaction_formula (B : Book) (r : Hy ℝ) (v : Force) (x : Hy X) :
    Ev (interaction B.W r B.H v x = (r^2 / (B.a^2 * B.K)) • B.interact B.H v x) := by
  filter_upwards [B.W.K_pos, B.W.a_pos] with _ hk ha
  rw [interaction, wavJet, LC.resid_smul, interact, smul_smul, smul_smul]
  change 0 < B.K at hk
  change 0 < B.a at ha
  congr 1
  field_simp

omit d in
lemma convert_outer (hs : Fine B.W s) {M : Hy ℝ}
    (h : ‖interaction B.W (B.c.R x) B.H v x‖ ≲[B.W.sub] M * (B.a^2 * s)) :
    B.c.R x ^ 2 * ‖B.interact B.H v x‖ ≺₀[B.W.sub] M := by
  vgrow [interaction_formula B (B.c.R x) v x, h, hs.info]

omit d in
lemma convert_jet (hs : Fine B.W s) {M : Hy ℝ}
    (h : ‖Travel.wavJet B.W (B.c.R x) v x‖ ≲[B.W.sub] M * s) :
    B.c.R x * ‖scaleJ B.K⁻¹ (j2 v x)‖ ≺₀[B.W.sub] M * B.a := by
  unfold Travel.wavJet at h; vgrow [h, hs.info]

omit d in
lemma convert_torque (hs : Fine B.W s) {r M : Hy ℝ} {x' : Hy X} {z : Hy (Ten ℝ)}
    (e : Ev (x' = x))
    (h : ‖(B.K * r) • interaction B.W r B.H v x' - z‖ ≲[B.W.sub] M * s) :
    ‖(r^3 / B.a^2) • B.interact B.H v x - z‖ ≺₀[B.W.sub] M := by
  have eq : Ev ((B.K * r) • interaction B.W r B.H v x' - z =
      (r^3 / B.a^2) • B.interact B.H v x - z) := by
    filter_upwards [e, B.W.K_pos, interaction_formula B r v x] with _ p hk f
    change 0 < B.K at hk
    rw [p, f, smul_smul, show B.K * r * (r^2 / (B.a^2 * B.K)) = r^3 / B.a^2 by field_simp]
  vgrow [h, eq, hs.2.1]

omit d in
lemma convert_wave (hs : Fine B.W s) {M : Hy ℝ} {t : Hy (Ten ℝ)}
    (h : B.c.R x ^ 2 * ‖wc B.G v x + t‖ ≲[B.W.sub] M * s / B.a)
    (k : ‖w x‖ ≲[B.W.sub] M)
    (l : B.c.R x * ‖w x‖ ≲[B.W.sub] M * s^8)
    (e : ‖B.target i w x - t‖ ≲[B.W.sub]
      ‖w x‖ * (B.a * B.K / B.c.R x) * (B.p x + B.a^2)) :
    B.c.R x ^ 2 * ‖B.target i w x + wc B.G v x‖ ≺₀[B.W.sub] M * B.a⁻¹ := by
  refine o_eq (v := B.target i w x - t + (wc B.G v x + t))
    (.of_forall (by intro; abel)) (o_add ?_ (by ugrow [h, hs.2.1]))
  unfold Book.p at e
  ugrow [k, l, e, hs.info]

/-- Travel interface: lightness, gain and outer costs follow from the
target bounds after scaling back. To finish, apply the angular estimate
to the inner torque. -/
lemma packet [Travel.Diffraction] (hs : Fine B.W s)
    (hw : B.c.Liquid s u w) (hi : Ev (i ∈ B.packets)) :
    pay (B.target i w) := by
  obtain ⟨coeff, pl⟩ := d.travel i hi s hs
  have hin := d.input pl hs hw
  let m := B.trip i s coeff w
  obtain ⟨q, out⟩ := Travel.Diffraction.solve m hin
  let v : Force := field q
  obtain ⟨diff, cert⟩ := pl.play hw.window hin
  have pr := cert q out
  have hv := d.field_loc out pr
  obtain ⟨p, hp⟩ := pr.sealedWith
  obtain ⟨F, cd, h⟩ := out.targets
  change B.c.Rings (m.Targets q m.forcing F) at h
  have light : B.Light v := by
    roll_maj [h] with x M k
    exact convert_jet hs k.gain.jet
  refine d.finish_target hi hw.loc hv light ?_ pr.odd (d.finish_even hv light hp ?_ ?_)
  · roll_maj [h, hw.ring] with x M k l hx
    exact convert_wave hs k.gain.wave l.1 l.2.2.2.2 (diff x hx)
  · roll_maj [h] with x M k hx
    exact convert_outer hs (k.outer hx)
  · intro nz
    refine Angular.short (F := F) (by ugrow [B.W.a_pos]) (d.seal_loc hp nz)
      (fun x hx => (hp.tile x hx).radar) hp.round hp.bound
      (fun j k x hx => cd j k _ (hp.tile x hx).inner) ?_
    roll_maj [h] with x M k hx
    have t := hp.tile x hx
    have e := t.radar.germ.mono fun l => l.1
    have g := k.torque (B.κ i x) (filter_all _ => ⟨(¡t.inner).1, (¡t.inner).2, (¡e).symm⟩)
    refine ⟨fun j l => ?_, convert_torque hs e g.spin⟩
    ugrow [g.flux j l, hs.2.1]

end Desk
end Book

public theorem solve [Travel.Diffraction] : API := by
  refine ⟨fun B ready pay law s hs f hf le sh => ?_⟩
  have d : B.Desk pay := ⟨ready, law⟩
  exact d.by_packet hs hf le sh (fun _ _ a b _ c => d.packet a b c)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.Solver.solve

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Solver
