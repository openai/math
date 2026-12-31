module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Coast
public import OAI.Analysis.AsymptoticField.ScalarLine
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.Glue

/-!
# Lifting the short loop to seed the winding process

By the inverse function theorem along a lift of the round short
meridian (on the equator), any admissible short meridian lifts
to a good seed on the covering plane.

* `Launch.lift` via infinitesimal neighborhoods, using closed graph
  on representatives to ensure regularity also on unbounded labels.
* `Shoot.seed`: extend the tangent to an even slope field on the torus,
  using horizontal projection as a global parameter on the graph.
* `seed_lift`: put these together to lift to the cover of the placed disk.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter
open Function (invFun)
open scoped FastCol Topology

variable [Scale] {p : Pillow}

/-! ## Input and output of the iteration theorem -/

/-- Properties required to be a seed, using a condition on the
intrinsic tangent in lieu of an extended slope field. -/
structure Shoot (g : 𝓡 → Plane) : Prop where
  reg : Regular g
  circuit (s) : g (s + 1) = g s + (1, 0)
  low (s) : (g s).2 ≈ₛ -(1 / 4)
  tilt (s) : (deriv g s).2 ≺ₐ 1
  rate (s) : Disk.Fat (speed g s)
  jet (s) : VJetOffset .poly {v | v ≼ₚ 1} g s 1
  limited {s} : Limited s → Limited (g s)

/-- After extending a global slope field. -/
structure Seed (w : 𝓡 → Plane) (b : Plane → 𝓡) : Prop extends Shoot w where
  field : Slope b w
  thin (x) : b x ≺ₐ 1

lemma Shoot.safe {w} (h : Shoot w) (s) : Safe (w s) := by
  have e : w s ≈ₛ ((w s).1, -(1 / 4)) := anear_prod.mpr ⟨.refl _, h.low s⟩
  exact clear_safe (clear_iff.mpr fun _ hc he =>
    clear_iff.mp (equator_clear (w s).1) _ hc (e.symm.trans he))

/-- Properties sought after many turns. -/
structure Turns (F : Plane → Plane) (w : 𝓡 → 𝓡 → Plane) : Prop where
  ni (s) : NearlyInternalOn (fun j => w j s) stages
  step {j} (hj : j ∈ stages) (s) : w (j + 1) s = F (w j s)
  safe {j} (hj : j ∈ stages) (s) : Safe (w j s)
  winding {j} : j ∈ stages → Winding (w j) j
  lo {i j} (hi : i ∈ stages) (hj : j ∈ stages) (h : i ≤ j) (s) :
    speed (w i) s ≼ₐ speed (w j) s
  hi {i j} (hi : i ∈ stages) (hj : j ∈ stages) (h : i ≤ j) (s) :
    speed (w j) s ≼ₐ speed (w i) s * advance (1.000001 * (j - i))

/-! ## Lifting and seeding -/

lemma Pillow.Good.latitude_bounds (hp : p.Good) : Disk.Fat p.latitude ∧ p.latitude ≤ 1 := by
  let x : Plane := (0, -(1 / 4))
  let A := fderiv 𝓡 p.proj x
  have c := equator_clear 0
  have u := hp.avr c
  have l : HasRegularDerivAlongAt (0 : 𝓡) 1 (fun s => (s, -(1 / 4 : 𝓡))) (1, 0) := by jets; simp
  have d : HasRegularDerivAlongAt 0 1 (fun s => p.proj (s, -(1 / 4))) (A (1, 0)) :=
    HasRegularDerivAlongAt.comp ⟨u.reg, dirDerivWithin_univ ..⟩ l
  have e : HasRegularDerivAlongAt 0 1 (fun s => p.proj (s, -(1 / 4)))
    ((-(2 * cpi)) • perp p.anchor) := by
    simp_rw [hp.equator]; jets; simp
  have f : wedge (-(2 * cpi) • perp p.anchor) (A (0, 1)) = p.J := by
    rw [← d.eqn.symm.trans e.eqn]; exact hp.area c.not_center
  have a : Limited (A (0, 1)) := u.map.fderiv (by ptrop)
  have b : 1 ≼ₐ rad p.anchor := by ptrop [a, f, hp.J_fat]
  have h : rsq p.anchor < 1 := hp.inside (fun k => c.not_center k.center)
  unfold Pillow.latitude
  exact ⟨⟨by ptrop [b], by ptrop [h], b⟩,
    le_of_sq_le_sq (by simpa [sq_rad] using h.le) zero_le_one⟩

namespace Launch

/-- Near-internality of a lift determined on a monad. -/
lemma lift_ni {w a f : 𝓡 → Plane} {P : Plane → Plane} {S : Set Plane}
    (hp : NearlyInternalOn P S) (ha : NearlyInternal a)
      (hf : NearlyInternal f) (near : ∀ s, w s ≈ₛ a s)
    (h : ∀ {x s}, x ≈ₛ a s → x ∈ S ∧ (P x = f s ↔ x = w s)) : NearlyInternal w := by
  obtain ⟨a₀, ha⟩ := ha
  obtain ⟨f₀, hf⟩ := hf
  obtain ⟨R, hR, he⟩ := niOn_iff_closed_graph.mp hp
  refine niOn_iff_closed_graph.mpr ⟨fun u v =>
    Tendsto (v - fun i => a₀ i (u i)) ultra (𝓝 0) ∧ R v (fun i => f₀ i (u i)),
    NClosed.and ?_ (hR.comp (fun i (z : ℝ × ℝ × ℝ) => (z.2, f₀ i z.1))), ?_⟩
  · obtain ⟨b, hb⟩ := exists_antitone_basis (𝓝 (0 : ℝ × ℝ))
    simp only [hb.toHasBasis.tendsto_right_iff, true_implies]
    exact NClosed.forall_countable fun n => NClosed.ev fun i (z : ℝ × ℝ × ℝ) => z.2 - a₀ i z.1 ∈ b n
  intro s hs u hu v
  have hav := ha hs hu
  have hfv := hf hs hu
  constructor
  · rintro ⟨n, r⟩
    have d : PolyGrowth (v - fun i => a₀ i (u i)) :=
      polyGrowth_iff_le_scalePower.mpr ⟨0, scalePower_zero ▸
        n.norm.eventually (ge_mem_nhds (by simp : ‖(0 : ℝ × ℝ)‖ < 1))⟩
    obtain ⟨x, hx⟩ := (poly_iff_represents (X := Plane) (x := v)).mp (by simpa using d.add hav.poly)
    obtain ⟨m, e⟩ := h ((Rep.anear_iff hx hav).mpr n)
    rwa [← e.mp (((he m hx _).mp r).eq hfv)]
  · intro hv
    obtain ⟨m, e⟩ := h (near s)
    exact ⟨(Rep.anear_iff hv hav).mp (near s), (he m hv _).mpr ((e.mpr rfl).symm ▸ hfv)⟩

/-- Lift the perturbed short loop through a near-standard submersion
along the lift of the short circle. -/
lemma lift {a f : 𝓡 → Plane} {r} {P : Plane → Plane} {S}
    (ha : Regular a) (hr : Limited r) (hf : Admissible r f)
    (he : P ∘ a = roundShort r) (hp : RegularOn P S) (hs : IsOpen S)
    (hd : ∀ {s x}, x ≈ₛ a s → x ∈ S ∧ 1 ≼ₐ jac P x)
    (hav : ∀ s, AvMapAt P (a s)) :
    ∃ w, Regular w ∧ (∀ {s x}, x ≈ₛ a s → (P x = f s ↔ x = w s)) ∧
      (∀ s, w s ≈ₛ a s) ∧ (∀ s, deriv w s ≈ₛ deriv a s) ∧
      ∀ s, VJetOffset .poly {v | v ≼ₚ 1} w s 1 := by
  choose g hg left right using fun s =>
    av_inverse (hav s) (fun _ => jac_solve_limited (hav s) (hd (.refl _)).2)
  let w s := g s (f s)
  have close s : f s ≈ₛ (P ∘ a) s := he ▸ hf.close s
  have near s : w s ≈ₛ a s := by
    have e := tendsto_anear (hg s).tendsto (close s)
    rwa [mem_of_aNhd (left s)] at e
  have eqn s : P (w s) = f s := by
    have := (close s).mem (right s)
    exact this
  have unq {s x} (hx : x ≈ₛ a s) : P x = f s ↔ x = w s := by
    constructor
    · intro e; rw [← hx.mem (left s), e]
    · rintro rfl; exact eqn _

  -- Global regularity, by the intrinsic characterization.
  have ni := lift_ni hp.ni ha.ni hf.reg.ni near fun hx => ⟨(hd hx).1, unq hx⟩
  have hw : Regular w := by
    have r : RegularOn (fun z => P z.2) ((univ : Set 𝓡) ×ˢ S) :=
      hp.comp RegularOn.id.snd (fun _ h => h.2)
    refine r.implicit RegularOn.id ni uniqueDiffOn_univ (isOpen_univ.prod hs).uniqueDiffOn
      (hf.reg.congr fun s _ => eqn s) ?_
    intro s _
    obtain ⟨m, d⟩ := hd (near s)
    exact ⟨(hs.eventually_mem m).mono (fun _ h => ⟨trivial, h⟩), bijective_of_jac (by ptrop [d])⟩

  -- Pointwise derivative control from germs of the local inverse.
  have germ (u v : 𝓡 → Plane) (hu : Regular u) (e : P ∘ u = v) (s) (n : u s ≈ₛ a s) :
      u =ᶠ[𝓝 s] g s ∘ v := by
    rw [← e]
    symm
    have b := left s
    rw [← n.aNhd_eq] at b
    exact ((hu.regAt univ_mem).diff.continuousAt.mono_right (nhds_le_aNhd _)).eventually b
  have e s := germ w f hw (funext eqn) s (near s)
  have ga s : AvMapAt (g s) (roundShort r s) := he ▸ hg s
  have gw s := (hf.close s).mem (ga s).eventually
  refine ⟨w, hw, unq, near, ?_, fun s =>
    (((gw s).jetNorm_ball .poly).comp (hf.jet s).offset.map).congr (e s)⟩
  intro s
  have chain {v : 𝓡 → Plane} (h : Regular v) (hg : AvMapAt (g s) (v s)) :
      deriv (g s ∘ v) s = cdir (g s) (v s, deriv v s) := by
    rw [cdir, dirDerivWithin_univ]
    exact (hg.reg.diff.hasFDerivAt.comp_hasDerivAt s (h.regAt univ_mem).diff.hasDerivAt).deriv
  rw [(e s).deriv_eq, (germ _ _ ha he s (.refl _)).deriv_eq,
    chain hf.reg (gw s), chain (regular_roundShort r) (ga s)]
  have hl : Limited (deriv (roundShort r) s) := by rw [deriv_roundShort]; ptrop [hr]
  exact ((ga s).tangent hl).anear (anear_prod.mpr ⟨hf.close s, hf.c1 s⟩)

end Launch

namespace Shoot

/-- Cutoff selecting a band around the equator lift. -/
def badge (t : 𝓡) := cstep (1 / 2 - (circ t).2)

lemma badge_regular : Regular badge := by unfold badge; fun_prop

lemma badge_av (t) : AvRegAt badge t :=
  ((AvRegAt.const (by ptrop)).sub (avAt_circ t).snd).cstep

lemma badge_values {t} (h : t ≈ₛ -(1 / 4)) : badge t = 1 ∧ badge (-t) = 0 := by
  have he := (anear_prod.mp ((avAt_circ _).anear h)).2
  rw [circ_neg, circ_quarter] at he
  change (circ t).2 ≈ₛ -1 at he
  have hb : (circ t).2 - -1 < 1 / 2 := by ptrop [he]
  unfold badge
  rw [circ_neg]
  exact ⟨cstep_one_of_one_le (by linear_combination hb),
    cstep_zero_of_nonpos (show 1 / 2 - -(circ t).2 ≤ 0 by linear_combination hb)⟩

variable (w : 𝓡 → Plane)

def line (s) := (w s).1
def ratio (s) := (deriv w s).2 / speed w s
def grade := ratio w ∘ invFun (line w)
def patch (x : Plane) := grade w x.1 * badge x.2

variable {w} (h : Shoot w)
include h

lemma line_d (s) : deriv (line w) s = speed w s :=
  ((ContinuousLinearMap.fst 𝓡 𝓡 𝓡).hasFDerivAt.comp_hasDerivAt s
    (h.reg.regAt univ_mem).diff.hasDerivAt).deriv

lemma turn : TurnLift (line w) where
  reg := h.reg.fst
  step s := by simp [line, h.circuit]
  pos s := h.line_d s ▸ (h.rate s).1

lemma ratio_regular : Regular (ratio w) :=
  have hd : Regular (deriv w) := deriv_as_dirDerivWithin w ▸ h.reg.cd uniqueDiffOn_univ 1
  hd.snd.div hd.fst (fun s _ => (h.rate s).1.ne')

lemma ratio_step : Function.Periodic (ratio w) 1 := by
  intro s
  have hd : deriv w (s + 1) = deriv w s := by
    rw [← deriv_comp_add_const, funext h.circuit, deriv_add_const]
  simp [ratio, speed, hd]

lemma ratio_deriv (s) : deriv (ratio w) s ≼ₚ 1 := by
  have one : (1 : 𝓡) ≼ₚ 1 := by ptrop
  have hd : VJet .poly {v | v ≼ₚ 1} (deriv w) s 1 := deriv_as_dirDerivWithin w ▸ (h.jet s).cd one
  have hj : VJet .poly {v | v ≼ₚ 1} (ratio w) s (1 / 1) := hd.snd.div hd.fst
    (h.rate s).1.ne' (show 1 ≼ₚ speed w s by ptrop [(h.rate s).2.2])
  have he := (hj.cd (d := 1) one).eval
  rw [dirDerivWithin_univ, fderiv_apply_one_eq_deriv] at he
  ptrop [he]

lemma grade_regular : Regular (grade w) := h.ratio_regular.after h.turn.road.regular_inv

lemma grade_small (s) : grade w s ≺ₐ 1 :=
  have hr t : ratio w t ≺ₐ 1 := by unfold ratio; ptrop [h.tilt t, (h.rate t).2.2]
  hr _

lemma grade_step : Function.Periodic (grade w) 1 := fun s => by
  simp only [grade, Function.comp_apply, h.turn.inv.step, h.ratio_step _]

lemma grade_deriv (s) : deriv (grade w) s ≼ₚ 1 := by
  have hd := h.turn.road.inverse.hd s
  rw [grade, ((h.ratio_regular.regAt univ_mem).diff.hasDerivAt.comp s hd).deriv, h.line_d]
  ptrop [h.ratio_deriv (invFun (line w) s), (h.rate (invFun (line w) s)).2.2]

lemma patch_regular : Regular (patch w) :=
  (h.grade_regular.after RegularOn.id.fst).mul (badge_regular.after RegularOn.id.snd)

lemma patch_period : LatticePeriodic (patch w) := by
  have hb : Function.Periodic badge 1 := fun t => by rw [badge, badge, circ_periodic t]
  intro k hk x
  have h₁ := periodic_cInt_one h.grade_regular.ni h.grade_step hk.1 x.1
  have h₂ := periodic_cInt_one badge_regular.ni hb hk.2 x.2
  simp only [patch, Prod.fst_add, Prod.snd_add, h₁, h₂]

lemma patch_d (x v) : fderiv 𝓡 (patch w) x v ≼ₚ rad v := by
  have hd := ((h.grade_regular.regAt univ_mem).diff.hasFDerivAt.comp x
    (ContinuousLinearMap.fst 𝓡 𝓡 𝓡).hasFDerivAt).mul
      ((badge_regular.regAt univ_mem).diff.hasFDerivAt.comp x
        (ContinuousLinearMap.snd 𝓡 𝓡 𝓡).hasFDerivAt)
  change HasFDerivAt (patch w) _ x at hd
  rw [hd.fderiv]
  simp [fderiv_eq_smul_deriv]
  have hb := (badge_av x.2).map.fderiv limited_one
  rw [fderiv_apply_one_eq_deriv] at hb
  ptrop [hb, (badge_av x.2).limited, h.grade_deriv x.1, h.grade_small x.1]

lemma patch_small (x) : patch w x ≺ₐ 1 := by
  unfold patch
  ptrop [h.grade_small x.1, (badge_av x.2).limited]

lemma thin (x) : patch w x + patch w (-x) ≺ₐ 1 := by
  ptrop [h.patch_small x, h.patch_small (-x)]

lemma seed : Seed w (fun x => patch w x + patch w (-x)) where
  thin := h.thin
  toShoot := h
  field := by
    refine ⟨?_, h.patch_regular.add (h.patch_regular.after RegularOn.id.neg), ?_, ?_,
      fun x => by ptrop [h.thin x], ?_⟩
    · intro s
      obtain ⟨b₁, b₂⟩ := badge_values (h.low s)
      change _ = (grade w (line w s) * _ + _ * badge (-(w s).2)) * _
      rw [b₁, b₂, mul_one, mul_zero, add_zero, grade, Function.comp_apply, h.turn.road.left,
        ratio, div_mul_cancel₀ _ (h.rate s).1.ne']
    · intro k hk x
      simp only [neg_add, h.patch_period k hk x, h.patch_period _ hk.neg (-x)]
    · intro x; rw [neg_neg, add_comm]
    · intro x v
      have hr y := (h.patch_regular.regAt (x := y) univ_mem).diff.hasFDerivAt
      have hd := (hr x).add ((hr _).comp x ((hasFDerivAt_id ..).neg))
      change HasFDerivAt (fun x => patch w x + patch w (-x)) _ x at hd
      rw [hd.fderiv]
      simp
      ptrop [h.patch_d x v, h.patch_d (-x) v]

end Shoot

lemma seed_lift {a : Atlas} (ha : a.Good) {ε}
    (hi : ε ≤ 1 - a.pillow.latitude ^ 2)
    {f : 𝓡 → Plane} (hf : Admissible (a.scale * a.pillow.latitude) f)
    (hb : ∀ x, Disk.q x ≤ -ε → a.place x = (1, 1) + a.scale • x) :
    ∃ w b, Seed w b ∧ ∀ s, a.place (a.pillow.proj (w s)) = f s := by
  obtain ⟨t, ⟨t₀, t₁⟩, ht⟩ := polar a.pillow.anchor
  let r (s : 𝓡) : Plane := (t + s, -(1 / 4))
  let P := a.place ∘ a.pillow.proj
  have hp := ha.pillow
  have lim : Limited (a.scale * a.pillow.latitude) :=
    Limited.mul (by ptrop [ha.scale_bounds.1, ha.scale_bounds.2]) hp.latitude_bounds.1.limited
  have clear s : Clear (r s) := equator_clear _
  have he : P ∘ r = roundShort (a.scale * a.pillow.latitude) := by
    funext s
    dsimp [P, r]
    rw [hp.equator, hb]
    · have e := congrArg (rot (-(t + s))) ht
      rw [rot_smul, rot_circ, show -(t + s) + t = -s by abel] at e
      rw [← e, smul_smul]
      rfl
    · rw [Disk.q, rsq_rot, ← sq_rad]
      exact (neg_le_neg hi).trans_eq' (neg_sub ..)
  have inside {x} (hx : ¬ Center x) : Limited (a.pillow.proj x) := by
    ptrop [hp.inside (fun k => hx k.center)]
  obtain ⟨w, reg, eqn, n, d, jet⟩ := Launch.lift (a := r) (by unfold r; fun_prop) lim hf he
    (ha.place_avr.regOn.comp hp.reg fun _ => inside) noncenter_open.isOpen (by
      intro s x h
      have nc : ¬ Center x := fun k => clear_iff.mp (clear s) x k h.symm
      refine ⟨nc, ?_⟩
      rw [show P = fun x => a.place (a.pillow.proj x) from rfl]
      rw [jac_comp (ha.place_avr (inside nc)).reg.diff (hp.proj_regularAt nc).diff,
        ha.jac_place (inside nc), hp.area nc]
      ptrop [ha.scale_fat, hp.J_fat])
    (fun s => ((ha.place_avr (inside (clear s).not_center)).comp (hp.avr (clear s))).map)

  have project s : P (w s) = f s := (eqn (n s)).mpr rfl
  have dr s : deriv r s = (1, 0) :=
    (((hasDerivAt_id' s).const_add _).prodMk (hasDerivAt_const ..)).deriv
  simp only [dr, anear_prod] at d
  suffices h : Shoot w from ⟨_, _, h.seed, project⟩
  refine ⟨reg, ?_, fun s => (anear_prod.mp (n s)).2, fun s => anear_zero.mp (d s).2,
    fun s => (d s).1.mem Disk.fat_one.eventually, jet, ?_⟩
  · intro s
    have m : w s + (1, 0) ≈ₛ r s + (1, 0) := by simpa only [ANear, add_sub_add_right_eq_sub] using n s
    have hd : Deck ((1, 0) : Plane) := ⟨one_mem _, zero_mem _⟩
    rw [show r s + (1, 0) = r (s + 1) by ext <;> simp [r, add_assoc]] at m
    exact Eq.symm ((eqn m).mp (by simpa [P, hp.deck _ hd, hf.periodic s] using project s))
  · intro s hs
    exact (n s).limited (by unfold r; ptrop [hs, t₀, t₁])

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
