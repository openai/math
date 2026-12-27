module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Control
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Stamps = layer & center pairs with nonzero increment; increment, leaf window,
and poset; normalized layer sums and mass estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real

namespace Yard
variable (Y : Yard)

def mesh (s : ℕ) : ℝ := Y.σ / (s + 1 : ℝ)^2

lemma mesh_pos (s : ℕ) : 0 < Y.mesh s :=
  div_pos Y.σ_pos (by positivity)

lemma mesh_le (s : ℕ) : Y.mesh s ≤ Y.σ :=
  div_le_self Y.σ_pos.le (one_le_pow₀ (by simp))

def layer (s : ℕ) (x : ℝ) : ℝ := if s = 0 then Y.f x else Y.σ

lemma layer_nonneg (s : ℕ) (x : ℝ) : 0 ≤ Y.layer s x :=
  by unfold layer; split; exact Y.f.nonneg _; exact Y.σ_pos.le

open scoped ContDiff in
lemma layer_smooth (s : ℕ) : ContDiff ℝ ∞ (Y.layer s) := by
  unfold layer
  split
  · exact Y.f.smooth
  · exact contDiff_const

/-- Transition. Taking the difference yields a normalized bump:
the support lies within .75 mesh steps of the center. -/
def flight (s : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  smoothTransition (2 * (x / Y.mesh s - k + 3/4))

def piece (s : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  Y.layer s x * (Y.flight s k x - Y.flight s (k+1) x)

lemma piece_nonneg (s : ℕ) (k : ℤ) (x : ℝ) : 0 ≤ Y.piece s k x :=
  mul_nonneg (Y.layer_nonneg _ _) (sub_nonneg.mpr (smoothTransition.monotone (by push_cast; linarith)))

lemma piece_support (s : ℕ) (k : ℤ) : Function.support (Y.piece s k) ⊆
    Set.Icc (((k:ℝ) - 3/4) * Y.mesh s) (((k:ℝ) + 3/4) * Y.mesh s) := by
  intro x h
  have hn := right_ne_zero_of_mul h
  constructor <;> by_contra! hx <;> apply hn <;> unfold flight
  · have := (div_lt_iff₀ (Y.mesh_pos _)).mpr hx
    rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by push_cast; linarith), sub_zero]
  · have := (lt_div_iff₀ (Y.mesh_pos _)).mpr hx
    rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by push_cast; linarith), sub_self]

def cut (s : ℕ) (k : ℤ) : Window where
  toFun := Y.piece s k
  compact' := .of_support_subset_isCompact isCompact_Icc (Y.piece_support s k)
  nonneg' := Y.piece_nonneg s k
  smooth' := by
    have h (i : ℤ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (Y.flight s i) :=
      smoothTransition.contDiff.comp (by fun_prop)
    exact (Y.layer_smooth _).mul ((h k).sub (h (k+1)))

end Yard

@[ext]
structure Stamp (Y : Yard) where
  lev : ℕ
  key : ℤ
  ne : Y.cut lev key ≠ 0

namespace Stamp
variable {Y : Yard} (i j : Stamp Y)

def center : ℝ := i.key * Y.mesh i.lev
def charge : ℕ := if Even i.key then 2 * i.lev - 1 else 2 * i.lev
def inc : Window := Y.cut i.lev i.key
def leaf (d : ℝ) : Window := (i.inc.mulExp (-1)).shift (-d)

lemma inc_nonzero : i.inc ≠ 0 := i.ne

lemma inc_pos : ∃ x, 0 < i.inc x := by
  by_contra! h
  exact i.ne (by ext x; exact (h x).antisymm (i.inc.nonneg x))

lemma leaf_apply (d x : ℝ) : i.leaf d x = exp (-(x + d)) * i.inc (x + d) := by
  simp [leaf, mul_comm]

def mass : ℝ := (i.leaf 0).mass

lemma mass_nonneg : 0 ≤ i.mass := (i.leaf 0).mass_nonneg

lemma mass_leaf (d : ℝ) : (i.leaf d).mass = i.mass := by
  simp only [leaf, mass, Window.mass_shift]

lemma near' {x : ℝ} (hx : x ∈ tsupport i.inc) : |x - i.center| ≤ 3/4 * Y.mesh i.lev := by
  obtain ⟨a,b⟩ := closure_minimal (Y.piece_support i.lev i.key) isClosed_Icc hx
  rw [center, abs_le]
  constructor <;> linarith

lemma near {x : ℝ} (hx : x ∈ tsupport i.inc) : |x - i.center| ≤ Y.σ :=
  (i.near' hx).trans (by linarith [Y.mesh_le i.lev, Y.σ_pos])

lemma free_support (hi : i.lev = 0) : tsupport i.inc ⊆ Set.Icc (1 / 2) Y.T := by
  apply Set.Subset.trans _ Y.supp
  apply closure_mono
  intro x hx
  have h : Y.layer i.lev x ≠ 0 := left_ne_zero_of_mul hx
  rw [Function.mem_support]
  simpa only [Yard.layer, _root_.ite_eq_left hi] using h

lemma free_center (hi : i.lev = 0) : i.center ∈ Set.Icc (1/2-Y.σ) (Y.T+Y.σ) := by
  obtain ⟨x,hx⟩ := i.inc_pos
  have h : x ∈ tsupport i.inc := subset_closure hx.ne'
  obtain ⟨a,b⟩ := i.free_support hi h
  obtain ⟨c,d⟩ := abs_le.mp (i.near h)
  constructor <;> linarith

def Edge : Prop :=
  (i.lev = 0 ∧ j.lev = 0 ∧ i.key ≤ j.key) ∨
  (i.lev = j.lev ∧ j.lev ≠ 0 ∧ Even i.key ∧ |i.key - j.key| = 1) ∨
  (i.lev < j.lev ∧ |i.center - j.center| ≤ Y.mesh i.lev + Y.mesh j.lev)

variable {i j}

instance : Preorder (Stamp Y) where
  le := Relation.ReflTransGen Edge
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

lemma edge (h : i.Edge j) : i ≤ j := Relation.ReflTransGen.single h

lemma lev_mono (h : i ≤ j) : i.lev ≤ j.lev := by
  induction h with
  | refl => exact le_rfl
  | tail _ e IH => unfold Edge at e; omega

lemma charge_free (hi : i.lev = 0) : i.charge = 0 := by simp [charge, hi]

private lemma moves (h : i ≤ j) :
    i.charge < j.charge ∨ (i.charge = j.charge ∧
      (i = j ∨ (i.lev = 0 ∧ j.lev = 0 ∧ i.key ≤ j.key))) := by
  induction h with
  | refl => exact .inr ⟨rfl, .inl rfl⟩
  | @tail k j _ e IH =>
    by_cases hj : j.lev = 0
    · have hk : k.lev = 0 ∧ k.key ≤ j.key := by unfold Edge at e; omega
      have := charge_free hj
      have := charge_free hk.1
      rcases IH with h | ⟨_,rfl|_⟩ <;> omega
    · have : k.charge < j.charge := by
        simp only [charge, Edge, Int.even_iff] at e ⊢
        rcases e with e|⟨_,_,_,p⟩|e
        · omega
        · rw [abs_eq (by decide)] at p; split <;> split <;> omega
        · split <;> split <;> omega
      exact .inl (by omega)

instance : PartialOrder (Stamp Y) where
  le_antisymm i j h k := by
    by_contra hne
    have m := moves h
    have n := moves k
    rw [or_iff_right hne] at m
    rw [or_iff_right (Ne.symm hne)] at n
    apply hne
    ext <;> omega

lemma charge_mono (h : i ≤ j) : i.charge ≤ j.charge := by have := moves h; omega

lemma charge_lt (h : i < j) (hj : j.lev ≠ 0) : i.charge < j.charge := by
  rcases moves h.le with p|⟨_,rfl|⟨_,e,_⟩⟩
  · exact p
  · exact (lt_irrefl _ h).elim
  · exact (hj e).elim

lemma free_compare (hi : i.lev = 0) (hj : j.lev = 0) : i ≤ j ∨ j ≤ i := by
  rcases le_total i.key j.key with p|p
  · exact .inl (edge (.inl ⟨hi,hj,p⟩))
  · exact .inr (edge (.inl ⟨hj,hi,p⟩))

lemma compare {x : ℝ} (hi : x ∈ tsupport i.inc) (hj : x ∈ tsupport j.inc) :
    i ≤ j ∨ j ≤ i := by
  have d : |i.center - j.center| ≤ 3/4 * Y.mesh i.lev + 3/4 * Y.mesh j.lev :=
    (abs_sub_le _ x _).trans (add_le_add (by rw [abs_sub_comm]; exact i.near' hi) (j.near' hj))
  have mi := Y.mesh_pos i.lev
  have mj := Y.mesh_pos j.lev
  rcases lt_trichotomy i.lev j.lev with h|h|h
  · exact .inl (edge (.inr (.inr ⟨h, by linarith⟩)))
  · by_cases h0 : i.lev = 0
    · exact free_compare h0 (h.symm.trans h0)
    by_cases he : i.key = j.key
    · exact .inl (Stamp.ext h he).le
    have hgap : |i.key - j.key| = 1 := by
      rw [center, center, h, ← sub_mul, abs_mul, abs_of_pos mj] at d
      have : |(i.key:ℝ) - j.key| < 2 := (mul_lt_mul_iff_left₀ mj).mp (by linarith)
      have : |i.key - j.key| < 2 := by exact_mod_cast this
      have := abs_pos.mpr (sub_ne_zero.mpr he)
      omega
    by_cases he : Even i.key
    · exact .inl (edge (.inr (.inl ⟨h, by omega, he, hgap⟩)))
    · refine .inr (edge (.inr (.inl ⟨h.symm, h0, ?_, by rwa [abs_sub_comm]⟩)))
      rw [Int.even_iff] at he ⊢
      rw [abs_eq (by decide)] at hgap
      omega
  · exact .inr (edge (.inr (.inr ⟨h, by rw [abs_sub_comm]; linarith⟩)))

lemma sep (h : ¬ i ≤ j) (k : ¬ j ≤ i) : Disjoint (tsupport i.inc) (tsupport j.inc) :=
  Set.disjoint_left.mpr fun _ hi hj => h ((compare hi hj).resolve_right k)

/- To budget travel along chains, use the potential drop. At layer zero
potential is constant. At each edge ending in a positive layer, the drop
dominates the distance traveled. -/
private def reserve (i : Stamp Y) : ℝ :=
  6 * Y.σ / (i.lev + 1) +
    if i.lev ≠ 0 ∧ Even i.key then Y.mesh i.lev else 0

private lemma reserve_bounds (i : Stamp Y) : 0 ≤ reserve i ∧ reserve i ≤ 7 * Y.σ := by
  have p := Y.σ_pos
  have m := Y.mesh_pos i.lev
  have h : 6 * Y.σ / ((i.lev:ℝ)+1) ≤ 6 * Y.σ := div_le_self (by positivity) (by simp)
  unfold reserve
  split <;> constructor
  all_goals first | positivity | linarith [Y.mesh_le i.lev]

private lemma same_reserve (hi : i.lev = 0) (hj : j.lev = 0) :
    reserve i = reserve j := by simp [reserve, hi, hj]

private lemma reserve_gap {s t : ℕ} (h : s < t) :
    6 * Y.σ / (t+1) + Y.mesh s + 2 * Y.mesh t ≤ 6 * Y.σ / (s+1) := by
  have p := Y.σ_pos
  calc
    _ ≤ 6 * Y.σ / (s+1+1) + Y.mesh s + 2 * Y.mesh s := by
      unfold Yard.mesh
      have : (s:ℝ)+1 ≤ t := by exact_mod_cast h
      gcongr
    _ ≤ _ := by
      unfold Yard.mesh
      field_simp
      linarith [mul_nonneg p.le (Nat.cast_nonneg s)]

private lemma reserve_travel (h : i.Edge j) (hj : j.lev ≠ 0) :
    |i.center - j.center| ≤ reserve i - reserve j := by
  rcases h with ⟨_,h,_⟩|⟨h,_,he,hk⟩|⟨h,hd⟩
  · exact (hj h).elim
  · have hn : ¬ Even j.key := by
      rw [Int.even_iff] at he ⊢
      rw [abs_eq (by decide)] at hk
      omega
    rw [reserve, reserve, _root_.ite_eq_left ⟨by omega,he⟩, _root_.ite_eq_right (by simp [hn]),
      center, center, h, ← sub_mul, abs_mul, abs_of_pos (Y.mesh_pos _),
      show |(i.key:ℝ)-j.key| = 1 by exact_mod_cast hk]
    linarith
  · unfold reserve
    have hg := reserve_gap (Y := Y) h
    have := Y.mesh_pos i.lev
    have := Y.mesh_pos j.lev
    split <;> split <;> linarith

lemma behind (h : i ≤ j) : i.center ≤ j.center + 7 * Y.σ := by
  suffices i.center - j.center ≤ reserve i - reserve j by
    linarith [(reserve_bounds i).2, (reserve_bounds j).1]
  induction h with
  | refl => simp
  | @tail k j _ e ih =>
    by_cases hj : j.lev = 0
    · have b : k.lev = 0 ∧ k.key ≤ j.key := by unfold Edge at e; omega
      have c : k.center ≤ j.center := by
        rw [center, center, b.1, hj]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.2) (Y.mesh_pos _).le
      linarith [same_reserve b.1 hj]
    · linarith [(abs_le.mp (reserve_travel e hj)).2]

lemma locality_pos (h : i ≤ j) (hi : i.lev ≠ 0) : |i.center - j.center| ≤ 7 * Y.σ := by
  suffices |i.center - j.center| ≤ reserve i - reserve j by
    linarith [(reserve_bounds i).2, (reserve_bounds j).1]
  induction h with
  | refl => simp
  | @tail k j h e ih =>
    have := (lev_mono h).trans (lev_mono (edge e))
    exact (abs_sub_le _ k.center _).trans (by linarith [reserve_travel e (by omega)])

lemma locality_free (h : i ≤ j) (hi : i.lev = 0) :
    j.center ∈ Set.Icc (1/2 - 8 * Y.σ) (Y.T + 8 * Y.σ) := by
  refine ⟨by linarith [behind h, (i.free_center hi).1], ?_⟩
  suffices j.center ≤ Y.T + Y.σ + reserve i - reserve j by
    linarith [(reserve_bounds i).2, (reserve_bounds j).1]
  induction h with
  | refl => linarith [(i.free_center hi).2]
  | @tail k j _ e ih =>
    by_cases hj : j.lev = 0
    · linarith [(j.free_center hj).2, same_reserve hi hj]
    · linarith [(abs_le.mp (reserve_travel e hj)).1]

end Stamp

namespace Yard
variable (Y : Yard)

def slots (m : ℕ) (R : ℝ) : ℕ := ⌈R / Y.mesh m⌉₊

private lemma fits (m : ℕ) (R : ℝ) :
    Set.MapsTo (fun i : Stamp Y => (i.lev,i.key)) {i | i.lev ≤ m ∧ |i.center| ≤ R}
      ↑(Finset.range (m+1) ×ˢ Finset.Icc (-(Y.slots m R:ℤ)) (Y.slots m R)) := by
  rintro i ⟨hi,h⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, ← abs_le]
  refine ⟨Nat.lt_succ_iff.mpr hi, ?_⟩
  suffices |(i.key:ℝ)| ≤ Y.slots m R by exact_mod_cast this
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ (Y.mesh_pos _)]
  rw [Stamp.center, abs_mul, abs_of_pos (Y.mesh_pos _)] at h
  apply le_trans _ h
  unfold mesh
  have := Y.σ_pos
  gcongr

lemma finite (m : ℕ) (R : ℝ) : {i : Stamp Y | i.lev ≤ m ∧ |i.center| ≤ R}.Finite :=
  .of_injOn (Y.fits m R)
    (fun _ _ _ _ h => Stamp.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    (Finset.finite_toSet _)

def range (m : ℕ) (R : ℝ) : Finset (Stamp Y) := (Y.finite m R).toFinset

lemma mem_range {m : ℕ} {R : ℝ} {i : Stamp Y} :
    i ∈ Y.range m R ↔ i.lev ≤ m ∧ |i.center| ≤ R := Set.Finite.mem_toFinset _

lemma card_range (m : ℕ) (R : ℝ) :
    (Y.range m R).card ≤ (m+1)*(2*Y.slots m R+1) := by
  refine (Finset.card_le_card_of_injOn _
    (fun i hi => Y.fits m R ((Y.mem_range).mp hi))
    (fun _ _ _ _ h => Stamp.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)).trans ?_
  rw [Finset.card_product, Finset.card_range, Int.card_Icc]
  exact Nat.mul_le_mul_left _ (by omega)

def cap : ℕ := 10 * Y.n * Y.n^18

def book : Finset (Stamp Y) := Y.range Y.cap (Y.T + 2)

lemma mem_book {i : Stamp Y} :
    i ∈ Y.book ↔ i.lev * Y.σ ≤ 10 * Y.n ∧ |i.center| ≤ Y.T + 2 := by
  have := Y.n_pos
  rw [book, mem_range, cap, σ, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  norm_cast

end Yard

namespace Stamp
variable {Y : Yard}

lemma finite_le (i : Stamp Y) : (Set.Iic i).Finite := by
  refine (Y.finite i.lev (|i.center| + Y.T + 8 * Y.σ)).subset ?_
  intro j h
  have := Y.T_ge
  have := Y.σ_pos
  refine ⟨lev_mono h, ?_⟩
  by_cases hj : j.lev = 0
  · obtain ⟨a,b⟩ := j.free_center hj
    rw [abs_le]; constructor <;> linarith [abs_nonneg i.center]
  · rw [← sub_add_cancel j.center i.center]
    exact (abs_add_le _ _).trans (by linarith [locality_pos h hj])

def down (i : Stamp Y) : Finset (Stamp Y) := i.finite_le.toFinset

lemma mem_down {i j : Stamp Y} : i ∈ j.down ↔ i ≤ j := Set.Finite.mem_toFinset _

end Stamp

namespace Yard
variable (Y : Yard) {S : Finset (Stamp Y)} {s : ℕ} {x : ℝ}

lemma cover {i : Stamp Y} (hi : i.lev ≤ s) (hp : 0 < i.inc x) :
    i ∈ Y.range s (|x| + Y.σ) := by
  have h := i.near (subset_closure hp.ne')
  exact Y.mem_range.mpr ⟨hi, by
    rw [← sub_sub_self x i.center]
    exact (abs_sub _ _).trans (by linarith)⟩

lemma layer_eq (h : ∀ i ∈ S, i.lev = s)
    (hs : ∀ i : Stamp Y, i.lev = s → 0 < i.inc x → i ∈ S) :
    ∑ i ∈ S, i.inc x = Y.layer s x := by
  let k := ⌊x / Y.mesh s⌋
  have lo : (k : ℝ) ≤ x / Y.mesh s := Int.floor_le _
  have hi : x / Y.mesh s < (k : ℝ) + 1 := Int.lt_floor_add_one _
  trans ∑ j ∈ ({k, k+1} : Finset ℤ), Y.piece s j x
  · apply Finset.sum_bij_ne_zero (fun i _ _ => i.key)
    · intro i hmem hp
      obtain ⟨a,b⟩ := Y.piece_support i.lev i.key hp
      rw [h _ hmem, ← le_div_iff₀ (Y.mesh_pos _)] at a
      rw [h _ hmem, ← div_le_iff₀ (Y.mesh_pos _)] at b
      have o : k-1 < i.key ∧ i.key < k+2 := by
        exact_mod_cast (show (k:ℝ)-1 < i.key ∧ (i.key:ℝ) < (k:ℝ)+2 by constructor <;> linarith)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro i him _ j hjm _ e
      exact Stamp.ext ((h _ him).trans (h _ hjm).symm) e
    · intro j _ hp
      have hn : Y.cut s j ≠ 0 := fun e => hp (congrArg (fun w : Window => w x) e)
      exact ⟨⟨s,j,hn⟩, hs _ rfl ((Y.piece_nonneg _ _ _).lt_of_ne' hp), hp, rfl⟩
    · intro i him _
      rw [← h i him]
      rfl
  · have f1 : Y.flight s k x = 1 := smoothTransition.one_of_one_le (by linarith)
    have f2 : Y.flight s (k+1+1) x = 0 := smoothTransition.zero_of_nonpos (by push_cast; linarith)
    rw [Finset.sum_insert (by simp), Finset.sum_singleton, piece, piece, f1, f2]
    ring

lemma layer_le (h : ∀ i ∈ S, i.lev = s) (x : ℝ) :
    ∑ i ∈ S, i.inc x ≤ Y.layer s x := by
  classical
  let F := (Y.range s (|x| + Y.σ)).filter (fun i => i.lev = s)
  rw [← Y.layer_eq (S := S ∪ F)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => (Window.nonneg _ _))
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (h i) (fun h => (Finset.mem_filter.mp h).2)
  · intro i hi hp
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Y.cover hi.le hp, hi⟩)

lemma layers_sum (s : ℕ) (x : ℝ) :
    ∑ ℓ ∈ Finset.range (s+1), Y.layer ℓ x = Y.f x + Y.σ*s := by
  rw [Finset.sum_range_succ']
  simp [layer, mul_comm, add_comm]

lemma through_le (h : ∀ i ∈ S, i.lev ≤ s) (x : ℝ) :
    ∑ i ∈ S, i.inc x ≤ Y.f x + Y.σ*s := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (h i hi))),
    ← layers_sum]
  exact Finset.sum_le_sum fun _ _ =>
    Y.layer_le (fun _ hi => (Finset.mem_filter.mp hi).2) x

lemma through_eq (h : ∀ i ∈ S, i.lev ≤ s)
    (hs : ∀ i : Stamp Y, i.lev ≤ s → 0 < i.inc x → i ∈ S) :
    ∑ i ∈ S, i.inc x = Y.f x + Y.σ*s := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (h i hi))),
    ← layers_sum]
  exact Finset.sum_congr rfl fun _ hk =>
    Y.layer_eq (fun _ hi => (Finset.mem_filter.mp hi).2) (fun i hi hp =>
      Finset.mem_filter.mpr ⟨hs _ (by rw [hi]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hp,hi⟩)

lemma exists_last :
    ∃ j : Stamp Y, ∀ i : Stamp Y, i ≤ j ↔ i.lev = 0 := by
  have fin : {i : Stamp Y | i.lev = 0}.Finite := by
    refine (Y.finite 0 (Y.T+Y.σ)).subset ?_
    intro i hi
    change i.lev = 0 at hi
    obtain ⟨a,b⟩ := i.free_center hi
    exact ⟨hi.le, abs_le.mpr ⟨by linarith [Y.T_ge],b⟩⟩
  have ne : {i : Stamp Y | i.lev = 0}.Nonempty := by
    by_contra h
    have hf (x : ℝ) : 0 = Y.f x := by
      simpa [layer] using Y.layer_eq (x := x) (s := 0) (S := ∅) (by simp)
        (fun i hi => (h ⟨i,hi⟩).elim)
    have hb := Y.b_pos
    simp [Profile.b, ← hf] at hb
  obtain ⟨j,hj,hm⟩ := fin.exists_maximalFor id _ ne
  refine ⟨j, fun i => ⟨fun hi => Nat.le_zero.mp ((Stamp.lev_mono hi).trans (le_of_eq hj)), fun hi => ?_⟩⟩
  exact (Stamp.free_compare hi hj).elim id (hm hi)

def last : Stamp Y := Y.exists_last.choose

lemma le_last {i : Stamp Y} : i ≤ Y.last ↔ i.lev = 0 := Y.exists_last.choose_spec i
lemma last_lev : Y.last.lev = 0 := Y.le_last.mp le_rfl

open MeasureTheory

lemma mass_sum_leaf (S : Finset (Stamp Y)) (d : ℝ) :
    (∑ i ∈ S, i.leaf d).mass = ∑ i ∈ S, i.mass := by
  simp only [Window.mass, Window.sum_apply,
    integral_finsetSum _ (fun _ _ => (Window.integrable _))]
  exact Finset.sum_congr rfl fun i _ => i.mass_leaf d

lemma mass_last : (∑ i ∈ Y.last.down, i.mass) = Y.b := by
  have layerEq (x : ℝ) : ∑ i ∈ Y.last.down, i.inc x = Y.f x :=
    Y.layer_eq (s := 0) (by simp [Stamp.mem_down, Y.le_last])
      (fun i hi _ => Stamp.mem_down.mpr (Y.le_last.mpr hi))
  rw [← Y.mass_sum_leaf _ 0]
  simp only [Window.mass, Window.sum_apply, Stamp.leaf_apply, add_zero, ← Finset.mul_sum, layerEq]
  rfl

lemma layer_mass (h : ∀ i ∈ S, i.lev = s)
    (hp : ∀ i ∈ S, tsupport i.inc ⊆ Set.Ici 0) :
    ∑ i ∈ S, i.mass ≤ if s = 0 then Y.b else Y.σ := by
  split
  next he =>
    rw [← Y.mass_last]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Stamp.mem_down.mpr (Y.le_last.mpr ((h i hi).trans he)))
      (fun i _ _ => i.mass_nonneg)
  next he =>
    rw [← Y.mass_sum_leaf _ 0, Window.mass,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici 0),
      integral_Ici_eq_integral_Ioi]
    · calc
        _ ≤ ∫ x in Set.Ioi 0, exp (-x) * Y.σ := by
          apply setIntegral_mono_on (Window.integrable _).integrableOn
            ((integrableOn_exp_neg_Ioi 0).integrable.mul_const _) measurableSet_Ioi
          intro x _
          simp only [Window.sum_apply, Stamp.leaf_apply, add_zero, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (by simpa [layer,he] using Y.layer_le h x) (exp_pos _).le
        _ = _ := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
    · intro x hx
      rw [Window.sum_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have he : i.inc x = 0 := by_contra fun h => hx (hp i hi (subset_closure h))
      rw [Stamp.leaf_apply, add_zero, he, mul_zero]

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
