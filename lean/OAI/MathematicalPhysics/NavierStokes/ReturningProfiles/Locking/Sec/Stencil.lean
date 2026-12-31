module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantNonlinear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Action on jets by varying affine stencils

A stencil gathers a field by an affine map and multiplies by a constant
matrix. We can vary both the stencil and the gathered field, provided we
grade the field's bill (two extra derivatives at base, one along changes).

* `Jets.act`: on bounded domains. Supply space to gather also along
  address segments.
* `Jets.act_compact`: on all space for compact parcels.

This covers seat push, pull, turn; frame pull/vorticity pull; etc.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec

open Set StableCascade.Ribbon
open scoped Analysis.VectorCalculus.FastVector

variable {P : Sec} {kb kd k : ℕ} {A₀ A B₀ B R : ℝ}

/-!
## Graded seat bills

General-affine counterpart to `Frames`. We require absolute bounds on
the inverse as well as the forward matrix at all three points of the fork;
we don't require secant billing on the inverse, as it's easily derived.
-/

/-- A family of seats: absolute bounds, differences and secant defect. -/
structure Seats (P : Sec) (M₀ M : ℝ) (s : Fork → Seat) : Prop where
  bounds (b) : (s b).Bounds M₀
  lin : P.Bill M (fun b => (s b).lin)
  c : P.Bill M (fun b => (s b).c)

theorem Seats.weaken {s : Fork → Seat} (h : P.Seats A₀ A s) (h₀ : A₀ ≤ B₀) (h₁ : A ≤ B) :
    P.Seats B₀ B s :=
  ⟨fun b => (h.bounds b).mono h₀, h.lin.weaken h₁, h.c.weaken h₁⟩

/-! ## Stencils -/

/-- Stencil price. -/
structure Stencil (P : Sec) (B₀ B : ℝ) (g : Fork → Wind) (U : Fork → Mat 3 3) : Prop where
  address : ∃ s : Fork → Seat, P.Seats B₀ B s ∧ g = fun b => (s b).place
  coeff : P.Load B₀ B U

section Weight

variable {r : Fork → ℝ} {g : Fork → Wind} {U : Fork → Mat 3 3}

theorem Stencil.weaken (st : P.Stencil A₀ A g U) (h₀ : A₀ ≤ B₀) (h : A ≤ B) :
    P.Stencil B₀ B g U := by
  obtain ⟨s, hs, e⟩ := st.address
  exact ⟨⟨s, hs.weaken h₀ h, e⟩, st.coeff.weaken h₀ h⟩

/-- Include a scalar multiplier in the stencil.
(When its smallness matters, may prefer multiplying the jets instead.) -/
theorem Stencil.smul (st : P.Stencil B₀ B g U) (hr : P.Load A₀ A r) :
    P.Stencil (max B₀ (A₀ * B₀)) (max B (prodFee A₀ A B₀ B)) g
      (fun b => r b • U b) := by
  obtain ⟨s, hs, e⟩ := st.address
  exact ⟨⟨s, hs.weaken (le_max_left ..) (le_max_left ..), e⟩,
    (hr.smul st.coeff).weaken (le_max_right ..) (le_max_right ..)⟩

/-- Same, inside the matrix. -/
theorem Stencil.pre_smul (st : P.Stencil B₀ B g U) (hr : P.Load A₀ A r) :
    P.Stencil (max B₀ (A₀ * B₀)) (max B (prodFee A₀ A B₀ B)) g
      (fun b => U b * (r b • 1)) := by
  simpa only [mul_smul_comm, mul_one] using st.smul hr

end Weight

/-! ## Action on jets -/

section

variable {S T : Set R3}

section Address

-- Jet of an affine map.
private theorem affine {L : Mat 3 3} {c : R3} (hL : ‖L‖ ≤ B) (hc : ‖c‖ ≤ B)
    (rad : ∀ x ∈ S, ‖x‖ ≤ R) :
    JetBoundOn k 1 1 (fun x => L x + c) S ((2 + R) * B) := by
  intro x hx
  refine ((JetBoundAt.id.map L).add (JetBoundAt.const c)).weaken ?_
  rw [max_eq_right zero_le_one]
  exact (add_le_add (mul_le_mul hL (add_le_add (rad x hx) le_rfl) (by positivity)
    ((norm_nonneg _).trans hL)) hc).trans_eq (by ring)

variable {s : Fork → Seat}

theorem Seats.place (hs : P.Seats B₀ B s) (rad : ∀ x ∈ S, ‖x‖ ≤ R) :
    P.Jets kb kd k ((2 + R) * B₀) ((2 + R) * B) (fun b => (s b).place) S := by
  refine Jets.of_read fun a => ?_
  have h : a.read P (fun b => (s b).place) =
      fun x => (a.read P (fun b => (s b).lin)) x + a.read P (fun b => (s b).c) := by
    rw [show (fun b => (s b).place) =
        (fun b => (fun x => (s b).lin x) + (fun _ => (s b).c)) from rfl, a.read_add]
    cases a <;> rfl
  rw [h, a.pick_mul]
  exact affine (hs.lin.read_all (hs.bounds _).lin a) (hs.c.read_all (hs.bounds _).c a) rad

end Address

namespace Jets

variable {f g : Fork → Wind} {U : Fork → Mat 3 3}

/-- Localized action estimate. -/
theorem act (hf : P.Jets (k + 2) (k + 1) k A₀ A f T) (st : P.Stencil B₀ B g U)
    (hk : k ≤ 2 ^ 21) (rad : ∀ x ∈ S, ‖x‖ ≤ R) (maps : ForksTo g S T) :
    P.Jets (k + 2) (k + 1) k ((2 + B₀ + R) ^ (10 ^ 10) * A₀)
      ((2 + B₀ + R + B) ^ (10 ^ 10) * (A + A₀ * B)) (fun b x => U b (f b (g b x))) S := by
  apply of_nonempty; intro hS
  obtain ⟨s, hs, rfl⟩ := st.address
  have ha := hf.nonneg (maps.nonempty hS)
  obtain ⟨hb₀, hb⟩ := st.coeff.nonneg
  have hr := hS.elim (fun x hx => (norm_nonneg _).trans (rad x hx))
  refine (st.coeff.clm_jets (hf.comp (hs.place rad) hk (fun l => ?_) maps)
    (by omega) (by omega)).weaken ?_ ?_
  · exact (affine (hs.bounds _).lin (hs.bounds _).c rad).weaken
      (le_add_of_nonneg_right (by positivity))
  · pay [ha, hb₀, hr]
  · pay [ha, hb₀, hb, hr]

/-- Compact fields: enough to pay on a closed ball. -/
theorem of_ball (hR : 0 ≤ R)
    (supp : ∀ b x, f b x ≠ 0 → ‖x‖ ≤ R)
    (hf : P.Jets kb kd k A₀ A f (Metric.closedBall 0 R)) :
    P.Jets kb kd k A₀ A f univ := by
  have hS : (Metric.closedBall (0 : R3) R).Nonempty := Metric.nonempty_closedBall.mpr hR
  refine of_read fun g =>
    (hf.read g).global (closure_minimal ?_ Metric.isClosed_closedBall) ((hf.read g).nonneg hS)
  intro x hx
  refine mem_closedBall_zero_iff.mpr ?_
  by_contra h
  have e : (fun b => f b x) = 0 := funext fun b => not_ne_iff.mp fun n => h (supp b x n)
  exact hx (by rw [g.read_apply, e, g.read_zero])

/-- Compact parcels need no localization of the target estimate. -/
theorem act_compact (hf : P.Jets (k + 2) (k + 1) k A₀ A f univ) (st : P.Stencil B₀ B g U)
    (hk : k ≤ 2 ^ 21) (hR : 0 ≤ R) (supp : ∀ b x, f b x ≠ 0 → ‖x‖ ≤ R) :
    P.Jets (k + 2) (k + 1) k ((2 + B₀ + R) ^ (10 ^ 12) * A₀)
      ((2 + B₀ + R + B) ^ (10 ^ 12) * (A + A₀ * B)) (fun b x => U b (f b (g b x))) univ := by
  have ha := hf.nonneg univ_nonempty
  obtain ⟨hb₀, hb⟩ := st.coeff.nonneg
  apply of_ball (R := B₀ * (R + B₀)) (by positivity)
  · obtain ⟨s, hs, rfl⟩ := st.address
    intro b x h
    rw [← (s b).home_place x]
    exact ((hs.bounds b).home _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (supp b _ (fun h' => h (by rw [h', map_zero]))) le_rfl) hb₀)
  · refine (hf.act st hk (fun x hx => mem_closedBall_zero_iff.mp hx) .univ).weaken ?_ ?_
    · pay [ha, hb₀, hR]
    · pay [ha, hb₀, hb, hR]

end Jets

end

/-!
## Half-derivative bonus through stencil action

Same grading as on jets: one more derivative at base than for
the changes. To move the address on the base field, integrate
its derivative along the address segment.
-/

namespace Holders

open Metric AffineMap
open scoped ContDiff

variable {K : ℝ} {S T : Set R3}

-- Integrate along straight segments.
private theorem along {f a b : R3 → R3}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HolderJetOn k 0.5 1
      (fun x => fderiv ℝ f (lineMap (a x) (b x) t) (b x - a x)) S A) :
    HolderJetOn k 0.5 1 (f ∘ b - f ∘ a) S A := by
  simpa [Function.comp_def, Pi.sub_def] using HolderJetOn.path
    (fun t x => f (lineMap (a x) (b x) t)) _
    (fun t x => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hasDerivAt_lineMap)
    (by
      unfold Function.uncurry
      simp_rw [lineMap_apply_module]
      have : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
      fun_prop)
    hd

private def Straight (K : ℝ) (a : Wind) : Prop :=
  ∃ (L : Mat 3 3) (p : R3), ‖L‖ ≤ K ∧ a = fun x => p + L x

private theorem Straight.pull {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : Wind} (aff : Straight K a) (maps : MapsTo a S T) (hK : 1 ≤ K) (ht : T.Nonempty)
    {f : R3 → G} (hf : HolderJetOn k 0.5 1 f T A) (hk : k ≤ 2 ^ 21 + 1) :
    HolderJetOn k 0.5 1 (f ∘ a) S (K ^ (10 ^ 7) * A) := by
  obtain ⟨L, p, hL, rfl⟩ := aff
  refine ((hf.scale (by norm_num) hK).pull L (by positivity) (by norm_num)
    (by simpa) maps).weaken (mul_le_mul_of_nonneg_right ?_ (hf.nonneg ht))
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hK (by norm_num))
    (by positivity)).trans (by rw [← pow_succ]; exact pow_le_pow_right₀ hK (by omega))

private theorem Straight.line {a b : Wind} (ha : Straight K a) (hb : Straight K b)
    {t} (ht : t ∈ Icc (0 : ℝ) 1) : Straight K (fun x => lineMap (a x) (b x) t) := by
  obtain ⟨L, p, hL, rfl⟩ := ha
  obtain ⟨M, q, hM, rfl⟩ := hb
  refine ⟨lineMap L M t, lineMap p q t, ?_, ?_⟩
  · exact mem_closedBall_zero_iff.mp ((convex_closedBall (0 : Mat 3 3) K).segment_subset
      (mem_closedBall_zero_iff.mpr hL) (mem_closedBall_zero_iff.mpr hM)
      (lineMap_mem_segment ℝ _ _ ht))
  · funext x
    simp only [lineMap_apply_module, smul_add, add_apply, smul_apply]
    abel

/-- Localized action on the half-derivative bonus.
The estimate is local, but for FTC convenience we use ambient
smoothness of the base field. -/
theorem act {f g : Fork → Wind} {U : Fork → Mat 3 3}
    (hf : P.Holders (k + 1) k A₀ A f T) (smooth : ContDiff ℝ ∞ (f .base))
    (st : P.Stencil B₀ B g U)
    (hk : k ≤ 2 ^ 21) (rad : ∀ x ∈ S, ‖x‖ ≤ R) (maps : ForksTo g S T) :
    P.Holders (k + 1) k ((2 + B₀ + R) ^ (10 ^ 10) * A₀)
      ((2 + B₀ + R + B) ^ (10 ^ 10) * (A + A₀ * B)) (fun b x => U b (f b (g b x))) S := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact ⟨.empty, fun _ => .empty⟩
  obtain ⟨s, hs, heq⟩ := st.address
  have nt := maps.nonempty ne
  have hb₀ := (hs.bounds .base).one_le
  have hb := st.coeff.bill.nonneg
  have ha := hf.nonneg nt
  have hr := ne.elim (fun x hx => (norm_nonneg _).trans (rad x hx))
  have aff b : Straight B₀ (g b) :=
    ⟨(s b).lin, (s b).c, (hs.bounds b).lin, by rw [heq]; exact funext fun _ => add_comm ..⟩
  have base := (aff _).pull maps.base hb₀ nt hf.base (by omega)
  refine ⟨(base.map _).weaken (by pay [st.coeff.bound .base, ha, hb₀, hr]), fun l => ?_⟩
  -- Change of address, in Holder jets of the same order k.
  have dg : HolderJetOn k 0.5 1 (chg l g) S
      (((k : ℝ) + 2) * (P.cost l * ((2 + R) * B))) := by
    rw [heq]
    have j := (hs.place (S := closedBall 0 R) (kb := 0) (kd := k + 1) (k := 0)
      (fun _ hx => mem_closedBall_zero_iff.mp hx)).diff l
    exact (j.holder (convex_closedBall ..) (by constructor <;> norm_num) one_pos).subset
      (fun x hx => mem_closedBall_zero_iff.mpr (rad x hx))
  -- Move the base field.
  have shift : HolderJetOn k 0.5 1 (f .base ∘ g (.tip l) - f .base ∘ g .base) S
      (P.cost l * ((2 + B₀ + R) ^ (10 ^ 8) * A₀ * B)) := by
    have sm b : ContDiff ℝ ∞ (g b) := by rw [heq]; exact (s b).place_smooth
    refine along (sm _) (sm _) smooth ?_
    intro t ht
    have hm : MapsTo (fun x => lineMap (g .base x) (g (.tip l) x) t) S T :=
      fun x hx => maps x hx l (lineMap_mem_segment ℝ _ _ ht)
    have d := ((aff _).line (aff _) ht).pull hm hb₀ nt (hf.base.fderiv one_pos) (by omega)
    have bk : (k : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hk
    exact (d.clm_apply dg).weaken (by pay [ha, hb₀, hb, hr, bk, P.cost_pos l])
  -- Add the field's own change at the tip address. Then change matrix.
  have dif := (aff _).pull (maps.tip l) hb₀ nt (hf.diff l) (by omega)
  have ch : chg l (fun b x => U b (f b (g b x))) =
      (fun x => U (.tip l) (chg l f (g (.tip l) x) +
        (f .base (g (.tip l) x) - f .base (g .base x)))) +
      (fun x => chg l U (f .base (g .base x))) := by
    funext x
    simp only [chg, Pi.add_apply, Pi.sub_apply, sub_apply, sub_add_sub_cancel, map_sub]
  rw [ch]
  exact (((dif.add shift).map _).add ((base.order k.le_succ).map _)).weaken
    (by pay [ha, hb₀, hb, hr, P.cost_pos l, st.coeff.bound (.tip l), st.coeff.bill.diff l])

end Holders

/-!
## Seat algebra and stencils

If a patch changes coordinates through a varying seat we can push/pull
its vorticity (also turn vector fields). For the graded bill with
`k+2,k+1,k` orders, with suitable radius/segment bounds as in
`Jets.act` or `Jets.act_compact`, this costs polynomially and
preserves the grading. Apply with stencils from `Seats.push`,
`Seats.pull`, `Seats.turn`.
-/

namespace Seats

variable {s t : Fork → Seat}

theorem const {v : Seat} (hv : v.Bounds A₀) : P.Seats A₀ 0 (fun _ => v) :=
  ⟨fun _ => hv, .const _, .const _⟩

variable (hs : P.Seats A₀ A s)
include hs

theorem lin_load : P.Load A₀ A (fun b => (s b).lin) :=
  ⟨fun b => (hs.bounds b).lin, hs.lin⟩

theorem c_load : P.Load A₀ A (fun b => (s b).c) :=
  ⟨fun b => (hs.bounds b).c, hs.c⟩

theorem lower : 1 ≤ A₀ ∧ 0 ≤ A :=
  ⟨(hs.bounds .base).one_le, hs.c.nonneg⟩

theorem trans (ht : P.Seats B₀ B t) :
    P.Seats (B₀ * A₀ + B₀) (prodFee B₀ B A₀ A + B) (fun b => (s b).trans (t b)) := by
  have l := ht.lin_load.mul hs.lin_load
  have c := (ht.lin_load.clm_apply hs.c_load).add ht.c_load
  refine ⟨fun b => ?_, l.bill.weaken (le_add_of_nonneg_right ht.lower.2), c.bill⟩
  have m : B₀ * A₀ ≤ B₀ * A₀ + B₀ := le_add_of_nonneg_right (ht.bounds b).nonneg
  refine ⟨(l.bound b).trans m, le_trans ?_ m, c.bound b⟩
  rw [Seat.trans_inv, mul_comm B₀]
  exact (norm_mul_le ..).trans
    (mul_le_mul (hs.bounds b).inv (ht.bounds b).inv (norm_nonneg _) (hs.bounds b).nonneg)

theorem det : P.Load (A₀ ^ 3) ((2 + A₀ + A) ^ 64 * A) (fun b => (s b).det) := by
  have v (i : Fin 3) : P.Load A₀ A (fun b => (s b).lin (unitVec i)) :=
    hs.lin_load.map _ (norm_apply_unitVec_le ℝ R3 i)
  simp only [Seat.det, mat_det_eq]
  have c := (v 0).bilin (crossCLM ℝ) norm_crossCLM_le (v 1)
  exact (c.bilin (dotCLM ℝ) norm_dotCLM_le (v 2)).weaken
    (by rw [pow_succ, sq]) (by pay [hs.lower])

theorem inv : P.Load A₀ ((2 + A₀ + A) ^ 16 * A) (fun b => (s b).inv) :=
  (hs.lin.inverts (fun b => (s b).lin_mul_inv) (fun b => (s b).inv_mul_lin)
    (fun b => (hs.bounds b).inv)).weaken le_rfl (by pay [hs.lower])

theorem symm : P.Seats (A₀ ^ 2) ((2 + A₀ + A) ^ 64 * A) (fun b => (s b).symm) := by
  refine ⟨fun b => (hs.bounds b).symm, hs.inv.bill.weaken (by pay [hs.lower]), ?_⟩
  simp only [Seat.symm_c, Seat.home, zero_sub]
  exact (hs.inv.clm_apply hs.c_load.neg).bill.weaken (by pay [hs.lower])

theorem turn :
    P.Stencil A₀ ((2 + A₀ + A) ^ 16 * A) (fun b => (s b).place) (fun b => (s b).inv) :=
  ⟨⟨s, hs.weaken le_rfl (by pay [hs.lower]), rfl⟩, hs.inv⟩

theorem pull :
    P.Stencil (A₀ ^ 4) ((2 + A₀ + A) ^ 128 * A) (fun b => (s b).place)
      (fun b => (s b).det • (s b).inv) :=
  (hs.turn.smul hs.det).weaken (by pay [hs.lower]) (by pay [hs.lower])

theorem push :
    P.Stencil (A₀ ^ 8) ((2 + A₀ + A) ^ 65536 * A) (fun b => (s b).home) (fun b => (s b).coeff) := by
  have place : ∀ p : Seat, p.symm.place = p.home := fun p => funext p.symm_place
  have t := hs.symm.pull
  simp only [← Seat.symm_coeff, Seat.symm_symm, place] at t
  exact t.weaken (by pay [hs.lower]) (by pay [hs.lower])

end Seats

/-!
## Frame algebra and stencils

Use `Frames.pull` and `Frames.vort` with `Jets.act` or
`Jets.act_compact`. For `Frame.vel` with the local `act`, first subtract
the constant boost (`Jets.sub`, `Jets.const`).
-/

namespace Frames

variable {F G : Fork → Frame}

theorem const {f : Frame} (hl : f.l ≤ A₀) (hi : f.l⁻¹ ≤ A₀)
    (hc : ‖f.c‖ ≤ A₀) (hu : ‖f.u‖ ≤ A₀) :
    P.Frames A₀ 0 (fun _ => f) :=
  ⟨.const ((Real.norm_of_nonneg f.pos.le).trans_le hl), fun _ => hi,
    .const _, .const hc, .const hu⟩

variable (h : P.Frames A₀ A F)
include h

theorem bounds (b) : (F b).seat.Bounds A₀ :=
  (F b).seat_bounds (h.l_le b) (h.linv b) (h.c.bound b)

theorem lower : 1 ≤ A₀ ∧ 0 ≤ A :=
  ⟨(h.bounds .base).one_le, h.l.nonneg.2⟩

theorem R_load : P.Load 1 A (fun b => (F b).R) :=
  ⟨fun b => (F b).rot.op_norm.le, h.R⟩

theorem transp_load : P.Load 1 A (fun b => transp (F b).R) :=
  h.R_load.map (transpCLM ℝ) norm_transpCLM_le

theorem linv_load : P.Load A₀ ((2 + A₀ + A) ^ 16 * A) (fun b => (F b).l⁻¹) :=
  (h.l.bill.inv (fun b => (F b).pos) h.linv).weaken le_rfl (by pay [h.lower])

theorem seat : P.Seats A₀ ((2 + A₀ + A) ^ 16 * A) (fun b => (F b).seat) :=
  ⟨h.bounds, (h.l.smul h.R_load).bill.weaken (by pay [h.lower]),
    h.c.bill.weaken (by pay [h.lower])⟩

theorem pull :
    P.Stencil A₀ ((2 + A₀ + A) ^ 16 * A) (fun b => (F b).space)
      (fun b => (F b).l • transp (F b).R) :=
  ⟨⟨_, h.seat, funext fun b => (F b).seat_place.symm⟩,
    (h.l.smul h.transp_load).weaken (mul_one _).le (by pay [h.lower])⟩

theorem vort :
    P.Stencil (A₀ ^ 2) ((2 + A₀ + A) ^ 64 * A) (fun b => (F b).space)
      (fun b => (F b).l ^ 2 • transp (F b).R) := by
  simp only [sq, mul_smul]
  exact (h.pull.smul h.l).weaken (by pay [h.lower]) (by pay [h.lower])

theorem symm : P.Frames (A₀ ^ 2) ((2 + A₀ + A) ^ 64 * A) (fun b => (F b).symm) := by
  have hi b : ((F b).symm.l)⁻¹ ≤ A₀ ^ 2 := by
    rw [Frame.l_symm, inv_inv]
    exact (h.l_le b).trans (by pay [h.lower])
  refine Frames.mk (h.linv_load.weaken ?_ ?_) hi (h.transp_load.bill.weaken ?_)
    ((h.linv_load.smul (h.transp_load.clm_apply h.c)).neg.weaken ?_ ?_)
    ((h.l.smul (h.transp_load.clm_apply h.u)).neg.weaken ?_ ?_) <;>
    pay [h.lower]

theorem comp (h' : P.Frames B₀ B G) :
    P.Frames (2 * A₀ * B₀) ((2 + A₀ + B₀ + A + B) ^ 256 * (A + B)) (fun b => (F b).comp (G b)) := by
  have hi b : ((F b).comp (G b)).l⁻¹ ≤ 2 * A₀ * B₀ := by
    rw [Frame.l_comp, mul_inv]
    exact (mul_le_mul (h.linv b) (h'.linv b) (inv_nonneg.mpr (G b).pos.le)
      (zero_le_one.trans h.lower.1)).trans (by pay [h.lower, h'.lower])
  refine Frames.mk ((h.l.mul h'.l).weaken ?_ ?_) hi
    ((h.R_load.mul h'.R_load).bill.weaken ?_)
    ((h.c.add (h.l.smul (h.R_load.clm_apply h'.c))).weaken ?_ ?_)
    ((h.u.add (h.linv_load.smul (h.R_load.clm_apply h'.u))).weaken ?_ ?_) <;>
    pay [h.lower, h'.lower]

end Frames

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec
