module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Simulator.Replay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Simulator.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ReductionLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Rational formulas and rank

Connect local replay and the generic simulation. Even for expressions
using inverses (so the literal matrix family needn't be moderate),
we obtain a generic rank bound in terms of literal rank.

* `s.auto B`: evaluation as an automorphism. Total; it works if the matrix
  is moderate and a unit at some finite place, in which case this automorphism
  is even locally valid. It also works if the matrix is moderate
  and has a moderate eventual inverse.
* `s.Clean v B e`: the literal matrix family `B` is integral at `v`, the
  rational map `e` is valid, and they match (`replay` vs `red`) at every depth.
* `s.Tracks v B e`: as above after clearing denominators by a scalar exponential
  multiplier (also ask `e` commutes with the simulation of such multipliers).
  This matching suffices for generic rank bounds, is closed under ring operations,
  and includes both evaluations of moderate matrices and inverses of those
  that are units at `v`.

We also include the local cost formula for the depth given by a tariff.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter

namespace BSD.FullSha.Geo

open P2 P2.H BoardMat

attribute [-simp] End.one_def End.mul_def

universe u

variable {A : Arith.{u}} [Shifts A] {K : Level}

namespace Simulator

variable {X : Axis} {M : A.C} (s : Simulator K X M) {v : FPlace K}
variable {B C : BoardMat X K} {e f : RHom M M} {r t : ℝ}

local notation:max "δ" A:max K:max v:max => (Arith.shiftAt A K (Place.finite v))

/-- Local correspondence. -/
structure Clean (v : FPlace K) (B : BoardMat X K) (e : RHom M M) : Prop where
  localMat : LocalMat B v
  valid : e.Valid (δ A K v).zone
  red ⦃t : ℝ⦄ (ht : 0 ≤ t) : e.redEnd (δ A K v t) = s.replay v t B

/-- Correspondence after clearing denominators. -/
def Tracks (v : FPlace K) (B : BoardMat X K) (e : RHom M M) : Prop :=
  (∀ a, Commute (s.eval (cash X a)) e) ∧
  ∃ a : K, a ≠ 0 ∧ LocalMat (cash X a) v ∧
    s.Clean v (cash X a * B) (s.eval (cash X a) * e)

open Classical in
/-- Evaluation as an automorphism, defaulting to `1` if not invertible. -/
def auto (B : BoardMat X K) : RIso M M :=
  if h : IsUnit (s.eval B) then RIso.ofUnit h.unit else 1

private theorem auto_eq {i : RIso M M} (h : s.eval B = i.hom) : s.auto B = i := by
  have u := h.symm ▸ i.isUnit_hom
  rw [auto, _root_.dite_eq_left u]
  exact RIso.ext h

theorem auto_of_inverse (h : Moderate B) (k : Moderate C)
    (l : ∀ᶠ n in atTop, B n * C n = 1) :
    (s.auto B).hom = s.eval B ∧ (s.auto B).inv = s.eval C := by
  have j : s.eval C * s.eval B = 1 := by
    rw [← s.eval_mul k h, ← s.eval_one]
    exact s.eval_congr (k.mul h) (l.mono fun _ h => mul_eq_one_comm.mp h)
  have i : s.eval B * s.eval C = 1 := by
    rw [← s.eval_mul h k, ← s.eval_one]
    exact s.eval_congr (h.mul k) l
  rw [s.auto_eq (i := ⟨_, _, j, i⟩) rfl]
  exact ⟨rfl, rfl⟩

private theorem rank_cash {a : K} (ha : a ≠ 0) (e : RHom M M) :
    (s.eval (cash X a) * e).rank = e.rank := by
  rw [← (s.auto_of_inverse (moderate_cash X a) (moderate_cash X a⁻¹) ?_).1,
    RHom.rank_iso_mul]
  have h : cash X a * cash X a⁻¹ = 1 := by
    rw [← cash_mul, mul_inv_cancel₀ ha, cash_one]
  exact .of_forall (congrFun h)

variable [Bundle M]

omit [Shifts A] [Bundle M] in
private theorem eq_of_rank (h : Low (B-C) 0 → (e-f).rank ≤ 2*0*mass M)
    (k : ∀ᶠ n in atTop, B n = C n) : e = f := by
  rw [← sub_eq_zero]
  apply RHom.ext
  apply (SharedCat.rk_eq_zero _).mp
  have l : Low (B-C) 0 := by
    filter_upwards [k] with n k using by simp [k]
  exact le_antisymm ((h l).trans_eq (by ring)) (RHom.rank_nonneg _)

namespace Clean

variable {s}

theorem red_zero (h : s.Clean v B e) (ht : 0 ≤ t) (k : Deep B v t) :
    e.redEnd (δ A K v t) = 0 := by
  rw [h.red ht, s.replay_deep ht k]

theorem congr (h : s.Clean v B e) (k : ∀ᶠ n in atTop, B n = C n) :
    s.Clean v C e :=
  ⟨h.localMat.congr k, h.valid, fun _ ht =>
   (h.red ht).trans (s.replay_congr ht h.localMat k)⟩

theorem add (h : s.Clean v B e) (k : s.Clean v C f) :
    s.Clean v (B+C) (e+f) := by
  refine ⟨h.localMat.add k.localMat, h.valid.add k.valid, fun t ht => ?_⟩
  rw [RHom.redEnd_add (h.valid.zone t) (k.valid.zone t), h.red ht, k.red ht,
    s.replay_add ht h.localMat k.localMat]

theorem neg (h : s.Clean v B e) : s.Clean v (-B) (-e) := by
  refine ⟨h.localMat.neg, h.valid.neg, fun t ht => ?_⟩
  rw [RHom.redEnd_neg (h.valid.zone t), h.red ht, s.replay_neg ht h.localMat]

theorem sub (h : s.Clean v B e) (k : s.Clean v C f) :
    s.Clean v (B-C) (e-f) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : s.Clean v B e) (k : s.Clean v C f) :
    s.Clean v (B*C) (e*f) := by
  refine ⟨h.localMat.mul k.localMat, h.valid.mul k.valid, fun t ht => ?_⟩
  rw [RHom.redEnd_mul (h.valid.zone t) (k.valid.zone t), h.red ht, k.red ht,
    s.replay_mul ht h.localMat k.localMat]

theorem rank (h : s.Clean v B e) (k : Low B r) :
    e.rank ≤ 2*r * mass M := by
  refine RHom.rank_le_of_red h.valid fun t ht => ?_
  rw [← RHom.coeHom_redEnd, h.red ht.le, mul_assoc (2*r)]
  exact s.replay_rank ht.le h.localMat k

theorem red_eq (h : s.Clean v B e) (k : s.Clean v C f) (ht : 0 ≤ t)
    (l : Deep (B-C) v t) :
    e.redEnd (δ A K v t) = f.redEnd (δ A K v t) := by
  rw [h.red ht, k.red ht]
  exact s.replay_residue ht h.localMat l

theorem debt (h : s.Clean v B e) (ht : 0 ≤ t) (k : Deep B v t) :
    e.debt (δ A K v).zone 0 (δ A K v t) = 0 :=
  (RHom.red_zero_iff (Shift.zone_le _ _) h.valid).mp <|
    congrArg End.coeHom (h.red_zero ht k)

theorem eq (h : s.Clean v B e) (k : s.Clean v C f) (l : ∀ᶠ n in atTop, B n = C n) :
    e = f := eq_of_rank (h.sub k).rank l

end Clean

theorem clean_eval (h : Moderate B) (k : LocalMat B v) :
    s.Clean v B (s.eval B) := by
  have p {t} (ht : 0 ≤ t) := RHom.valid_red_of_locates (s.locates_replay ht h k)
  exact ⟨k, (p zero_le_one).1, fun _ ht => End.coeHom_injective (p ht).2⟩

theorem clean_zero (v : FPlace K) : s.Clean v 0 0 := by
  rw [← s.eval_zero]
  exact s.clean_eval .zero .zero

theorem clean_one (v : FPlace K) : s.Clean v 1 1 := by
  rw [← s.eval_one]
  exact s.clean_eval .one .one

private theorem auto_unit (h : Moderate B) (k : UnitAt B v) :
    (s.auto B).hom = s.eval B ∧ (s.auto B).Valid (δ A K v).zone := by
  have hi : IsIso ((s.eval B).red (δ A K v 1)) := by
    rw [← RHom.coeHom_redEnd, (s.clean_eval h k.int).red zero_le_one]
    exact ⟨End.coeHom (s.replay v 1 B⁻¹),
      congrArg End.coeHom (s.replay_inv_mul zero_le_one k),
      congrArg End.coeHom (s.replay_mul_inv zero_le_one k)⟩
  obtain ⟨i,e,hv⟩ := (RHom.shift_iso_red_iff one_pos _).mp hi
  rw [s.auto_eq e.symm]
  exact ⟨e,hv⟩

theorem auto_hom (h : Moderate B) (k : UnitAt B v) :
    (s.auto B).hom = s.eval B := (s.auto_unit h k).1

theorem auto_valid (h : Moderate B) (k : UnitAt B v) :
    (s.auto B).Valid (δ A K v).zone := (s.auto_unit h k).2

theorem clean_auto (h : Moderate B) (k : UnitAt B v) :
    s.Clean v B (s.auto B).hom := by
  rw [s.auto_hom h k]
  exact s.clean_eval h k.int

theorem clean_auto_inv (h : Moderate B) (k : UnitAt B v) :
    s.Clean v B⁻¹ (s.auto B).inv := by
  have u := s.auto_valid h k
  refine ⟨k.intInv, u.inv, fun t ht => ?_⟩
  apply left_inv_eq_right_inv _ (s.replay_mul_inv ht k)
  rw [← (s.clean_auto h k).red ht,
    ← RHom.redEnd_mul (u.inv.zone t) (u.hom.zone t), RIso.inv_mul_hom,
    RHom.redEnd_one]

/-! ### Clearing denominators -/

theorem tracks_eval (v : FPlace K) (h : Moderate B) :
    s.Tracks v B (s.eval B) := by
  obtain ⟨a,ne,ca,k⟩ := clear_den v h
  refine ⟨fun b => s.commute (moderate_cash ..) h (commute_cash ..), a, ne, ca, ?_⟩
  rw [← s.eval_mul (moderate_cash ..) h]
  exact s.clean_eval ((moderate_cash ..).mul h) k

theorem tracks_auto (h : Moderate B) (k : UnitAt B v) :
    s.Tracks v B (s.auto B).hom := by
  rw [s.auto_hom h k]
  exact s.tracks_eval v h

theorem tracks_auto_inv (h : Moderate B) (k : UnitAt B v) :
    s.Tracks v B⁻¹ (s.auto B).inv := by
  refine ⟨fun a => RIso.commute_inv_of_commute_hom ((s.tracks_auto h k).1 a), 1, one_ne_zero, ?_⟩
  rw [cash_one, eval_one, one_mul, one_mul]
  exact ⟨.one, s.clean_auto_inv h k⟩

theorem tracks_zero (v : FPlace K) : s.Tracks v 0 0 := by
  rw [← s.eval_zero]
  exact s.tracks_eval v .zero

theorem tracks_one (v : FPlace K) : s.Tracks v 1 1 := by
  rw [← s.eval_one]
  exact s.tracks_eval v .one

namespace Tracks

variable {s}

theorem congr (h : s.Tracks v B e) (k : ∀ᶠ n in atTop, B n = C n) :
    s.Tracks v C e := by
  obtain ⟨hc,a,na,ca,h⟩ := h
  exact ⟨hc, a, na, ca, h.congr (k.mono fun _ h => congrArg (_ * ·) h)⟩

theorem neg (h : s.Tracks v B e) : s.Tracks v (-B) (-e) := by
  obtain ⟨hc,a,na,ca,h⟩ := h
  exact ⟨fun b => (hc b).neg_right, a, na, ca, by simpa using h.neg⟩

theorem add (h : s.Tracks v B e) (k : s.Tracks v C f) :
    s.Tracks v (B+C) (e+f) := by
  obtain ⟨hc,a,na,ca,h⟩ := h
  obtain ⟨kc,b,nb,cb,k⟩ := k
  refine ⟨fun c => (hc c).add_right (kc c), a*b, mul_ne_zero na nb,
    by rw [cash_mul]; exact ca.mul cb, ?_⟩
  rw [mul_add, mul_add]
  apply Clean.add
  · rw [mul_comm a b, cash_mul, s.eval_mul (moderate_cash ..) (moderate_cash ..),
      mul_assoc, mul_assoc]
    exact (s.clean_eval (moderate_cash ..) cb).mul h
  · rw [cash_mul, s.eval_mul (moderate_cash ..) (moderate_cash ..),
      mul_assoc, mul_assoc]
    exact (s.clean_eval (moderate_cash ..) ca).mul k

theorem sub (h : s.Tracks v B e) (k : s.Tracks v C f) :
    s.Tracks v (B-C) (e-f) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : s.Tracks v B e) (k : s.Tracks v C f) :
    s.Tracks v (B*C) (e*f) := by
  obtain ⟨hc,a,na,ca,h⟩ := h
  obtain ⟨kc,b,nb,cb,k⟩ := k
  refine ⟨fun c => (hc c).mul_right (kc c), a*b, mul_ne_zero na nb,
    by rw [cash_mul]; exact ca.mul cb, ?_⟩
  rw [cash_mul, s.eval_mul (moderate_cash ..) (moderate_cash ..),
    (commute_cash b B).mul_mul_mul_comm, (hc b).mul_mul_mul_comm]
  exact h.mul k

theorem rank (h : s.Tracks v B e) (k : Low B r) :
    e.rank ≤ 2*r * mass M := by
  obtain ⟨_,a,na,_,h⟩ := h
  rw [← s.rank_cash na]
  exact h.rank (k.mul_left _)

theorem eq (h : s.Tracks v B e) (k : s.Tracks v C f) (l : ∀ᶠ n in atTop, B n = C n) :
    e = f := eq_of_rank (h.sub k).rank l

end Tracks

theorem rank_eval (h : Moderate B) (k : Low B r) :
    (s.eval B).rank ≤ 2*r * mass M :=
  (s.tracks_eval (Classical.ofNonempty : FPlace K) h).rank k

theorem debt_deep (ht : 0 ≤ t) (h : Moderate B) (k : Deep B v t) :
    (s.eval B).debt (δ A K v).zone 0 (δ A K v t) = 0 :=
  (s.clean_eval h (k.localMat ht)).debt ht k

theorem pole_le {b : Tariff K} (hb : 0 ≤ b) (h : Bound B b) :
    (s.eval B).pole ⊤ ≤ mass M * b.total := by
  refine ((s.eval B).pole_le_debt _ (b.depth A) 0).trans ?_
  rw [RHom.debt_of_carries _ _ (s.carries_to_zero hb h), zero_add, Meter.top_cost,
    Tariff.depth_cost A hb]
  exact mul_le_mul_of_nonneg_right (RHom.rank_le_source _) (Tariff.total_nonneg hb)

end Simulator

theorem Tariff.depth_zone_cost (A : Arith.{u}) [Shifts A] {b : Tariff K} (hb : 0 ≤ b)
    (v : Place K) :
    (A.shiftAt K v).zone.cost (b.depth A) = K.mass v * b v := by
  classical
  have he : 0 ≤ b.erase v := by
    intro w
    by_cases h : v = w
    · simp [h]
    simpa [Finsupp.erase_ne (Ne.symm h)] using hb w
  have hz : (A.shiftAt K v).zone.cost (Tariff.depth A (b.erase v)) = 0 :=
    (Tariff.depth_coprm_local A he (Finsupp.erase_same) 1).symm.zone_cost
  conv_lhs =>
    rw [← Finsupp.single_add_erase v b,
      Tariff.depth_add _ (Finsupp.single_nonneg.mpr (hb v)) he,
      Meter.cost_add, hz, add_zero, Tariff.depth_single _ _ (hb v),
      Shift.zone_cost, ← Tariff.depth_single _ _ (hb v),
      Tariff.depth_cost _ (Finsupp.single_nonneg.mpr (hb v)),
      Tariff.total_single]

end BSD.FullSha.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
