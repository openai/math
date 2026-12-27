module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Matrix

/-!
# Desk: applying cleared matrices

A regular period action with z acting with exact duration a.
If z^k M has integral entries then `cleared` gives the matrix operator
shift^k M. It becomes that formula after inverting the shift (away).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {a b : Cut T} {P : Period}

theorem Map.hasDuration_one (X : Space C T) : (1 : Map X X).HasDuration 0 :=
  ⟨1, bijective_id, by simpa using degree_one X, by simp⟩

theorem Map.HasDuration.pow {f : Map X X} (h : f.HasDuration a) (n : ℕ) :
    (f ^ n).HasDuration (n • a) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; exact hasDuration_one _
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

/-- A regular period action. -/
@[ext] structure Desk (X : Space C T) (a : Cut T) (P : Period) where
  act : P.A →+* Map X X
  degree : ∀ r, (act r).Degree 0
  dur : (act P.z).HasDuration a
  reg : Injective (X.shift a)

/-- Desk on a completion. -/
def WAct.desk (w : WAct X a P.A) (hz : w.Duration P.z a) (hi : Injective (X.shift a)) :
    Desk (X.compAt a) a P :=
  ⟨w.act, w.degree, hz, injective_shift_compAt hi⟩

namespace Desk

variable (d : Desk X a P) (e : Desk Y a P)
variable {k l : ℕ}

def Respects (f : Map X Y) : Prop := ∀ r x, f (d.act r x) = e.act r (f x)

theorem respects_act (r) : d.Respects d (d.act r) := by
  intro r' x
  rw [← Map.mul_apply, ← Map.mul_apply, ← map_mul, ← map_mul, mul_comm]

theorem dur_pow (k : ℕ) : (d.act (P.z ^ k)).HasDuration (k • a) := by
  rw [map_pow]; exact d.dur.pow k

def link (k : ℕ) : Map X X := (d.dur_pow k).choose

theorem bijective_link (k) : Bijective (d.link k) := (d.dur_pow k).choose_spec.1

theorem degree_link (k) : (d.link k).Degree (-((k • a : Cut T) : T)) :=
  (d.dur_pow k).choose_spec.2.1

theorem shift_link (k x) : X.shift (k • a) (d.link k x) = d.act (P.z ^ k) x :=
  Map.congr_fun (d.dur_pow k).choose_spec.2.2.symm x

theorem Respects.link {d : Desk X a P} {e : Desk Y a P} {f : Map X Y}
    (h : d.Respects e f) (k x) :
    f (d.link k x) = e.link k (f x) := by
  apply injective_shift_nsmul e.reg k
  rw [← f.map_shift, shift_link, shift_link, h]

theorem respects_link (k) : d.Respects d (d.link k) :=
  fun r x => ((d.respects_act r).link k x).symm

def extend : P.L →+* Map (X.away a) (X.away a) :=
  P.lift ((X.awayEnd a).comp d.act) (by
    obtain ⟨_, hb, _, he⟩ := d.dur
    rw [RingHom.comp_apply, he, map_mul, awayEnd_apply, Map.away_shift]
    exact ((Map.isUnit_iff _).mpr (X.isAway a).unit).mul
      (((Map.isUnit_iff _).mpr hb).map _))

@[simp] theorem extend_incl (r) : d.extend (P.incl r) = (d.act r).away a :=
  P.lift_incl ((X.awayEnd a).comp d.act) _ _

include d in
theorem injective_toAway : Injective (X.toAway a) := (X.isAway a).injective d.reg

theorem act_eq {r r'} (h : P.incl r = P.incl r') : d.act r = d.act r' := by
  ext x
  apply d.injective_toAway
  rw [← Map.away_toAway, ← Map.away_toAway, ← extend_incl, ← extend_incl, h]

variable {q p : P.L}

/-- Cleared scalar action. -/
def scalar (h : P.Fits q k) : Map X X :=
  (d.link k).inverse (d.bijective_link k) * d.act h.integral

theorem degree_scalar (h : P.Fits q k) : (d.scalar h).Degree (k • a : Cut T) := by
  simpa only [neg_neg, add_zero, scalar] using
    ((d.degree_link k).inverse (d.bijective_link k)).mul (d.degree h.integral)

theorem link_scalar (h : P.Fits q k) {r}
    (hr : P.incl r = P.incl P.z ^ k * q) (x) :
    d.link k (d.scalar h x) = d.act r x := by
  rw [scalar, Map.mul_apply, Map.apply_inverse, d.act_eq (h.incl_integral.trans hr.symm)]

theorem Respects.scalar {d : Desk X a P} {e : Desk Y a P} {f : Map X Y}
    (hf : d.Respects e f) (h : P.Fits q k) (x) :
    f (d.scalar h x) = e.scalar h (f x) := by
  apply (e.bijective_link k).1
  rw [← hf.link, link_scalar _ _ h.incl_integral, link_scalar _ _ h.incl_integral, hf]

theorem respects_scalar (h : P.Fits q k) : d.Respects d (d.scalar h) :=
  fun r x => ((d.respects_act r).scalar h x).symm

theorem toAway_scalar (h : P.Fits q k) (x) :
    X.toAway a (d.scalar h x) =
      (X.away a).shift (k • a) (d.extend q (X.toAway a x)) := by
  have hu : IsUnit (P.incl (P.z ^ k)) := by rw [map_pow]; exact P.unit.pow k
  apply ((Map.isUnit_iff _).mp (hu.map d.extend)).1
  rw [Map.map_shift, ← Map.mul_apply _ (d.extend q), ← map_mul, extend_incl, map_pow P.incl,
    ← h.incl_integral,
    extend_incl, Map.away_toAway, Map.away_toAway, ← d.shift_link,
    link_scalar _ _ h.incl_integral, (X.toAway a).map_shift]

theorem away_scalar (h : P.Fits q k) :
    (d.scalar h).away a = (X.away a).shift (k • a) * d.extend q := by
  apply (X.isAway a).hom_ext (X.isAway a).unit.1
  intro x
  rw [Map.away_toAway, toAway_scalar, Map.mul_apply]

theorem scalar_mul (h : P.Fits q k) (g : P.Fits p l) :
    d.scalar (h.mul g) = d.scalar h * d.scalar g := by
  ext x
  apply d.injective_toAway
  rw [Map.mul_apply, toAway_scalar, toAway_scalar, toAway_scalar, add_nsmul,
    shift_add_apply, map_mul, Map.mul_apply, (d.extend q).map_shift]

theorem scalar_incl (r) (k : ℕ) :
    d.scalar (Period.Fits.incl (k := k) r) = X.shift (k • a) * d.act r := by
  ext x
  apply d.injective_toAway
  rw [toAway_scalar, extend_incl, Map.away_toAway, Map.mul_apply, (X.toAway a).map_shift]

@[simp] theorem scalar_one (k : ℕ) :
    d.scalar (Period.Fits.one (k := k)) = X.shift (k • a) := by
  ext x
  apply d.injective_toAway
  rw [toAway_scalar, map_one, Map.one_apply, (X.toAway a).map_shift]

@[simp] theorem scalar_zero (k : ℕ) : d.scalar (Period.Fits.zero (k := k)) = 0 := by
  ext x
  apply d.injective_toAway
  simp [toAway_scalar]

theorem scalar_congr (h : P.Fits q k) (g : P.Fits p k) (he : q = p) :
    d.scalar h = d.scalar g := by subst p; rfl

variable {s t s' t' u : Type*} [Fintype t] {A : Matrix s t P.L}

/-- Cleared matrix action. -/
def cleared (h : P.Clears A k) : Map (X.arr t) (X.arr s) :=
  block (Matrix.of fun i j => d.scalar (h i j))

theorem degree_cleared (h : P.Clears A k) : (d.cleared h).Degree (k • a : Cut T) :=
  degree_block fun _ _ => d.degree_scalar _

theorem proj_cleared (h : P.Clears A k) (x) (i) :
    proj i (d.cleared h x) = ∑ j, d.scalar (h i j) (proj j x) :=
  proj_block (Matrix.of fun i j => d.scalar (h i j)) ..

theorem cleared_congr (h : P.Clears A k) {B : Matrix s t P.L} (g : P.Clears B l)
    (he : A = B) (he' : k = l) :
    d.cleared h = d.cleared g := by subst B; subst l; rfl

theorem link_cleared (h : P.Clears A k) {M : Matrix s t P.A}
    (hm : M.map P.incl = (P.incl P.z ^ k) • A) (x) :
    (d.link k).arr s (d.cleared h x) = action d.act M x := by
  apply pi_ext
  intro i
  rw [Map.proj_arr, proj_cleared, proj_action, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    d.link_scalar _ (r := M i j) (congrArg (· i j) hm) _

theorem Respects.cleared {d : Desk X a P} {e : Desk Y a P} {f : Map X Y}
    (hf : d.Respects e f) (h : P.Clears A k) (x) :
    f.arr s (d.cleared h x) = e.cleared h (f.arr t x) :=
  Map.arr_block (Matrix.of fun i j => d.scalar (h i j))
    (Matrix.of fun i j => e.scalar (h i j)) f f (fun _ _ => hf.scalar _) _

theorem toAway_cleared (h : P.Clears A k) (x) :
    (X.toAway a).arr s (d.cleared h x) =
      ((X.away a).arr s).shift (k • a) (action d.extend A ((X.toAway a).arr t x)) := by
  apply pi_ext
  intro i
  simp only [Map.proj_arr, proj_cleared, proj_shift, proj_action, map_sum, toAway_scalar]

theorem cleared_mul [Fintype u] (h : P.Clears A k)
    {B : Matrix t u P.L} (g : P.Clears B l) :
    d.cleared (h.mul g) = (d.cleared h).comp (d.cleared g) := by
  ext x
  apply Map.injective_arr d.injective_toAway
  rw [Map.comp_apply, toAway_cleared, toAway_cleared, toAway_cleared, add_nsmul,
    shift_add_apply, action_mul_apply, (action _ _).map_shift]

theorem cleared_smul (h : P.Fits q k) (g : P.Clears A l) :
    d.cleared (g.smul h) = ((d.scalar h).arr s).comp (d.cleared g) := by
  ext x
  apply pi_ext
  intro i
  rw [proj_cleared, Map.comp_apply, Map.proj_arr, proj_cleared, map_sum]
  exact Finset.sum_congr rfl fun j _ => Map.congr_fun (d.scalar_mul h (g i j)) _

theorem cleared_map (M : Matrix s t P.A) (k : ℕ) :
    d.cleared (Period.Clears.map (k := k) M) =
      ((X.arr s).shift (k • a)).comp (action d.act M) := by
  ext x
  apply pi_ext
  intro i
  rw [proj_cleared, Map.comp_apply, proj_shift, proj_action, map_sum]
  exact Finset.sum_congr rfl fun j _ => Map.congr_fun (d.scalar_incl (M i j) k) _

theorem cleared_mono (h : P.Clears A k) (hle : k ≤ l) :
    d.cleared (h.mono hle) = ((X.arr s).shift ((l-k) • a)).comp (d.cleared h) := by
  ext x
  apply Map.injective_arr d.injective_toAway
  rw [Map.comp_apply, toAway_cleared, ((X.toAway a).arr s).map_shift, toAway_cleared,
    ← shift_add_apply, ← add_nsmul, Nat.sub_add_cancel hle]

theorem cleared_add_cost (h : P.Clears A k) (l : ℕ) :
    d.cleared (h.mono (Nat.le_add_right k l)) =
      ((X.arr s).shift (l • a)).comp (d.cleared h) := by
  rw [cleared_mono d h (Nat.le_add_right k l), Nat.add_sub_cancel_left]

theorem reindex_cleared [Fintype t'] (f : s ≃ s') (g : t ≃ t')
    (h : P.Clears A k) (x) :
    X.reindex f (d.cleared h x) = d.cleared (h.submatrix f.symm g.symm) (X.reindex g x) :=
  reindex_block g f (Matrix.of fun i j => d.scalar (h i j)) _

variable [DecidableEq t]

@[simp] theorem cleared_one (k : ℕ) :
    d.cleared (Period.Clears.one (s := t) (k := k)) = (X.arr t).shift (k • a) := by
  ext x
  apply Map.injective_arr d.injective_toAway
  rw [toAway_cleared, action_one, Map.one_apply, ((X.toAway a).arr t).map_shift]

variable {B : (Matrix t t P.L)ˣ}

theorem cleared_inv (h : P.Clears B.val k) (g : P.Clears (B⁻¹).val l) (x) :
    d.cleared h (d.cleared g x) = (X.arr t).shift ((k + l) • a) x := by
  rw [← Map.comp_apply, ← d.cleared_mul, d.cleared_congr _ .one B.val_inv rfl, cleared_one]

theorem inv_cleared (h : P.Clears B.val k) (g : P.Clears (B⁻¹).val l) (x) :
    d.cleared g (d.cleared h x) = (X.arr t).shift ((k + l) • a) x := by
  rw [← Map.comp_apply, ← d.cleared_mul, d.cleared_congr _ .one B.inv_val (add_comm ..),
    cleared_one]

theorem injective_cleared (h : P.Clears B.val k) : Injective (d.cleared h) := by
  obtain ⟨l, g⟩ := P.clear_matrix (B⁻¹).val
  intro x y e
  apply injective_shift_pi (fun _ => injective_shift_nsmul d.reg (k + l))
  rw [← d.inv_cleared h g, ← d.inv_cleared h g, e]

theorem range_cleared (h : P.Clears B.val k) (g : P.Clears (B⁻¹).val l) (x) :
    x ∈ Set.range (d.cleared h) ↔
    d.cleared g x ∈ Set.range ((X.arr t).shift ((k + l) • a)) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (d.inv_cleared h g v).symm⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, d.injective_cleared g ((d.inv_cleared h g v).trans hv)⟩

theorem range_cleared_integral (h : P.Clears B.val k) {M : Matrix t t P.A}
    (hm : M.map P.incl = (P.incl P.z ^ l) • (B⁻¹).val) (x) :
    x ∈ Set.range (d.cleared h) ↔
    action d.act M x ∈ Set.range ((X.arr t).shift ((k + l) • a)) := by
  have g := Period.Clears.of_map hm
  have hb := Map.bijective_arr (d.bijective_link l) t
  rw [range_cleared _ _ g, ← d.link_cleared g hm]
  constructor
  · rintro ⟨v, hv⟩
    rw [← hv, ((d.link l).arr t).map_shift]
    exact ⟨_, rfl⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := hb.2 v
    exact ⟨w, hb.1 (by rw [((d.link l).arr t).map_shift, hv])⟩

theorem range_cleared_away (h : P.Clears B.val k) (x) :
    x ∈ Set.range (d.cleared h) ↔
    action d.extend (B⁻¹).val ((X.toAway a).arr t x)
      ∈ Set.range (((X.toAway a).arr t).comp ((X.arr t).shift (k • a))) := by
  have he v : action d.extend (B⁻¹).val ((X.toAway a).arr t (d.cleared h v)) =
      (X.toAway a).arr t ((X.arr t).shift (k • a) v) := by
    rw [toAway_cleared, (action _ _).map_shift, ← action_mul_apply, Units.inv_mul, action_one,
      Map.one_apply, ((X.toAway a).arr t).map_shift]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (he v).symm⟩
  · rintro ⟨v, hv⟩
    have eqn := congrArg (action d.extend B.val) ((he v).trans hv)
    rw [← action_mul_apply, ← action_mul_apply, Units.mul_inv, action_one, Map.one_apply,
      Map.one_apply] at eqn
    exact ⟨v, Map.injective_arr d.injective_toAway _ eqn⟩

end Desk
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
