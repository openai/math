module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdKitTangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Selecting seeds tangent for prescribed tests

We give a coding proof. Main result: `Scale.tangent`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
open Filter Topology
open scoped Classical

-- begin internal

namespace Tcount
open scoped Dominance Price

open scoped Accelerate FastAdditive
variable (K : Scale)

/-! ## Avoiding countably many small bad sets -/

section
variable {G : ℋ Type} [∀ [Cur], Fintype G]

def Tiny (S : ℋ (Finset G)) : Prop :=
  ¬ K.Lo 0 ((S.card : ℝ) / Fintype.card G)

lemma empty : Tiny K (G := G) ∅ := by
  simp only [Tiny, Finset.card_empty, Nat.cast_zero, zero_div]; dominance

lemma tiny_union (S T : ℋ (Finset G)) (hS : Tiny K S) (hT : Tiny K T) :
    Tiny K (S ∪ T) := by
  unfold Tiny at *
  have e : Ev (‖(((S∪T).card : ℝ) / Fintype.card G)‖ ≤
      S.card / Fintype.card G + T.card / Fintype.card G) := Ev.all fun {_} => by
    rw [← add_div, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact_mod_cast Finset.card_union_le _ _
  dominance

lemma avoid [∀ [Cur], Nonempty G] (S : ℕ → ℋ (Finset G)) (h : ∀ n, Tiny K (S n)) :
    ∃ x : ℋ G, ∀ n, Ev (x ∉ S n) := by
  refine Sat.compact_nat (fun n => Sat.ev (fun x => x ∉ S n)) fun n => ?_
  have claim : ∃ U : ℋ (Finset G), Tiny K U ∧ ∀ i ≤ n, Ev (S i ⊆ U) := by
    induction n with
    | zero => exact ⟨S 0, h 0, by rintro i hi; interval_cases i; exact Ev.all fun {_} => le_rfl⟩
    | succ n ih =>
      obtain ⟨U, hU, he⟩ := ih
      refine ⟨_, tiny_union K _ _ hU (h (n+1)), fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl|lt
      · exact Ev.all fun {_} => Finset.subset_union_right
      · exact (he i (by omega)).mono fun e => e.trans Finset.subset_union_left
  obtain ⟨U, hU, he⟩ := claim
  have e : Ev (((U.card : ℝ) / Fintype.card G) < 1) := by unfold Tiny at hU; dominance
  have f : Ev (∃ x, x ∉ U) := e.mono fun h => by
    by_contra! h'
    have : U = Finset.univ := Finset.eq_univ_of_forall h'
    rw [this, Finset.card_univ, div_self (Nat.cast_pos.mpr Fintype.card_pos).ne'] at h
    exact lt_irrefl _ h
  obtain ⟨x, hx⟩ := Ev.exists_dep.mp f
  exact ⟨x, fun i hi => (hx.and (he i hi)).mono fun h hm => h.1 (h.2 hm)⟩

def huge : Filter (ℋ G) where
  sets := {s | ∃ S : ℕ → ℋ (Finset G), (∀ n, Tiny K (S n)) ∧
    ∀ x : ℋ G, (∀ n, Ev (x ∉ S n)) → @x ∈ s}
  univ_sets := ⟨fun _ => ∅, fun _ => empty K, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨_, h, f⟩ le => ⟨_, h, fun x hx => le (f x hx)⟩
  inter_sets := fun ⟨_, h, f⟩ ⟨_, k, g⟩ =>
    ⟨_, fun i => tiny_union K _ _ (h i) (k i), fun x hx =>
      ⟨f x (fun i => (hx i).mono fun e m => e (Finset.mem_union_left _ m)),
       g x (fun i => (hx i).mono fun e m => e (Finset.mem_union_right _ m))⟩⟩

instance [∀ [Cur], Nonempty G] : (huge K (G := G)).NeBot := by
  constructor
  intro eq
  have : ∅ ∈ huge K (G := G) := by rw [eq]; trivial
  obtain ⟨S, h, f⟩ := this
  obtain ⟨x, hx⟩ := avoid K S h
  exact f x hx

end

/-! ## Counting collisions

For an arbitrary relation of input x, auxiliary point u, output y:
call input x bad if for every auxiliary point it can achieve some
output that cannot be achieved with any other input-auxiliary pair.
Thus (bad inputs) × (auxiliary) injects into (outputs).
-/

section
variable {G U Y : Type} (r : G → U → Y → Prop)

def Collision (x : G) (u : U) : Prop :=
  ∀ y, r x u y → ∃ x' u', r x' u' y ∧ ¬ (x=x' ∧ u=u')

variable [Fintype G]

def bad : Finset G := Finset.univ.filter fun x => ¬ ∃ u, Collision r x u

lemma not_bad {x : G} : x ∉ bad r ↔ ∃ u, Collision r x u := by simp [bad]

lemma count [Fintype U] [Fintype Y] :
    ((bad r).card : ℝ) * Fintype.card U ≤ Fintype.card Y := by
  have claim (p : (bad r) × U) :
      ∃ y, r p.1 p.2 y ∧ ∀ p' : (bad r) × U, r p'.1 p'.2 y → p=p' := by
    have m : ¬ ∃ u, Collision r p.1 u := fun e => (not_bad _).mpr e p.1.2
    have h : ¬Collision r p.1 p.2 := fun c => m ⟨_, c⟩
    unfold Collision at h; push Not at h
    obtain ⟨y, hy, f⟩ := h
    exact ⟨y, hy, fun p' hp => (f p'.1 p'.2 hp).elim fun a b => Prod.ext (Subtype.ext a) b⟩
  choose f h g using claim
  have e := Fintype.card_le_of_injective f fun x y eq => g x y (eq.symm ▸ h y)
  rw [Fintype.card_prod, Fintype.card_coe] at e
  exact_mod_cast e
end

/-! ## Digits -/

section
variable [Cur]

def N (p : ℝ) : ℕ := ⌈K.val ^ p⌉₊ + 1
abbrev Digit (p : ℝ) := Fin (N K p)

instance (p) : NeZero (N K p) := ⟨Nat.succ_ne_zero _⟩

end

lemma num_pos [Cur] (p : ℝ) : 0 < (N K p : ℝ) := by unfold N; positivity

lemma num {p : ℝ} (hp : 0 ≤ p) : K.Mag p (Nat.cast (R := ℝ) (N K p)) := by
  have lo : Ev (K.val ^ p ≤ (N K p : ℝ)) := Ev.all fun {_} => (Nat.le_ceil _).trans (by
    unfold N; norm_cast; omega)
  have hi : Ev (‖(N K p : ℝ)‖ ≤ K.val ^ p + 2) := Ev.all fun {_} => by
    rw [Real.norm_of_nonneg (num_pos K p).le]
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg K.pos.le p)
    unfold N; push_cast; price
  dominance

section
variable {n : ℕ} {q : ℝ}

lemma dig_exists (hq : 0 < q) {z : ℝ} (hz : z ∈ Set.Ico 0 (n*q)) :
    ∃ i : Fin n, z - i.val*q ∈ Set.Ico 0 q := by
  have hp := div_nonneg hz.1 hq.le
  refine ⟨⟨⌊z/q⌋₊, (Nat.floor_lt hp).mpr ((div_lt_iff₀ hq).mpr hz.2)⟩, ?_⟩
  have := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one (z/q))
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hq).mp (Nat.floor_le hp)), ?_⟩
  show z - (⌊z/q⌋₊ : ℝ)*q < q
  rwa [sub_lt_comm, sub_lt_iff_lt_add, ← add_one_mul]

lemma dig_gap (hq : 0 < q) {i j : Fin n} (h : i ≠ j) :
    q ≤ |i.val*q - j.val*q| := by
  rw [← sub_mul, abs_mul, abs_of_pos hq]
  apply le_mul_of_one_le_left hq.le
  have ne : (i.val : ℤ) - j.val ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h))
  exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr ne)

lemma dig_center (hq : 0 < q) {z : ℝ} (hz : |z| < (n*q)/2) :
    ∃ i : Fin n, |i.val*q - (n*q)/2 - z| ≤ q := by
  rw [abs_lt] at hz
  obtain ⟨i, h₁, h₂⟩ := dig_exists (n := n) (z := z + (n*q)/2) hq
    ⟨by price, by price⟩
  refine ⟨i, ?_⟩
  rw [abs_sub_comm, sub_sub_eq_add_sub, abs_of_nonneg h₁]
  exact h₂.le

end

-- Centered digit, read in mesh K^(-p); interval width ≈ K^b.

abbrev FieldDig [Cur] (b p : ℝ) := Digit K (b+p)

def read [Cur] (b p : ℝ) (i : FieldDig K b p) : ℝ :=
  i.val * K.val ^ (-p) - (N K (b+p) * K.val ^ (-p))/2

lemma reads {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) :
    Ev (∀ z : ℝ, |z| ≤ K.val ^ (b/2) →
      ∃ i, |read K b p i - z| ≤ K.val ^ (-p)) := by
  have hn : Ev (0 < (N K (b+p) : ℝ)) := Ev.all fun {_} => num_pos K _
  have e : Ev (K.val ^ (b/2) < (N K (b+p) * K.val ^ (-p))/2) := by
    dominance [num K (p := b+p) (add_nonneg hb.le hp)]
  evt [e]
  intro z hz
  exact dig_center (Real.rpow_pos_of_pos K.pos _) (hz.trans_lt e)

lemma reads_vec {b p : ℝ} {m : ℕ} (hb : 0 < b) (hp : 0 ≤ p)
    (z : ℋ (X m)) (hz : K.Bd 0 z) :
    ∃ d : ℋ (Fin m → FieldDig K b p),
      Ev (‖(fun j => read K b p (d j)) - z‖ ≤ K.val ^ (-p)) := by
  have e : Ev (‖z‖ ≤ K.val ^ (b/2)) := by dominance
  apply (Ev.exists_dep (r := fun d : Fin m → FieldDig K b p =>
    ‖(fun j => read K b p (d j)) - z‖ ≤ K.val ^ (-p))).mp
  evt [e, reads K hb hp] with h g
  choose d hd using fun j => g (z j) ((norm_le_pi_norm z j).trans h)
  exact ⟨d, (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg K.pos.le _)).mpr hd⟩

/-! ## The grid, the auxiliary points, and output format -/

section
variable [Cur]

abbrev Grid (D : Type) := D → Digit K 1

def mesh : ℝ := (N K 1 : ℝ)⁻¹

lemma mesh_pos : 0 < mesh K := inv_pos.mpr (num_pos K _)

def place {D : Type} (x : Grid K D) : D → ℝ := fun d => (x d).val * mesh K

lemma place_mem {D : Type} (x : Grid K D) (d : D) :
    place K x d ∈ Set.Ico (0:ℝ) 1 := by
  rw [place, mesh, ← div_eq_mul_inv]
  exact ⟨div_nonneg (by positivity) (num_pos K _).le,
    (div_lt_one (num_pos K _)).mpr (by exact_mod_cast (x d).isLt)⟩

lemma place_ball {D : Type} [Fintype D] (x : Grid K D) : ‖place K x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro d
  rw [Real.norm_of_nonneg (place_mem K x d).1]
  exact (place_mem K x d).2.le

abbrev Aux (n : ℕ) (a b : ℝ) := Fin n → Digit K (a-b)

def vec {n : ℕ} (a b : ℝ) (u : Aux K n a b) : X n := fun j => (u j).val * K.val ^ (-a)

lemma vec_gap {n : ℕ} {a b : ℝ} {u v : Aux K n a b} (h : u ≠ v) :
    K.val ^ (-a) ≤ ‖vec K a b u - vec K a b v‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  exact (dig_gap (Real.rpow_pos_of_pos K.pos _) hj).trans (norm_le_pi_norm (vec K a b u - vec K a b v) j)

-- Code a ≤s-row sparse seed strategy in n directions, with bias bit per row.

abbrev Rows (D : Type) (n s : ℕ) (b : ℝ) :=
  (Fin s → Option D) × (Fin s → Bool) × (Fin s → Fin n → FieldDig K b b)

abbrev Columns (m : ℕ) (b : ℝ) :=
  Fin (m+1) → Fin m → FieldDig K b b

-- Output: test index, strategy + bias, shifted seed and nuisance point.

abbrev Out (D : Type) {ι : Type} (I : Finset ι) (m s : ℕ) (a b : ℝ) :=
  I × Rows K D (m+1) s b × Columns K m b × Grid K D × (Fin m → FieldDig K b (a+b))

end

lemma vec_bd {n : ℕ} {a b : ℝ} (hab : b < a)
    (u : ℋ (Aux K n a b)) : K.Bd (-b) (vec K a b u) := by
  have e : Ev (‖vec K a b u‖ ≤ N K (a-b) * K.val ^ (-a)) := Ev.all fun {_} => by
    have h := Real.rpow_nonneg K.pos.le (-a)
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (num_pos K _).le h)).mpr
    intro j; unfold vec
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (u j).isLt.le
  dominance! [num K (sub_nonneg.mpr hab.le),
    show Ev (0 < (N K (a-b) : ℝ)) from Ev.all fun {_} => num_pos K _]

def overhead (m s : ℕ) (a b : ℝ) : ℝ :=
  s * (↑m + 1 : ℝ) * (b+b) + ((m:ℝ)+1)*m*(b+b) + m*(b+(a+b))

structure Room (m s : ℕ) (a b : ℝ) : Prop where
  pos : 0 < b
  gap : b < a
  mesh : a < 1
  cost : overhead m s a b < ((m:ℝ)+1)*(a-b)

lemma room (m s : ℕ) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ b, Room m s a b := by
  have h0 : overhead m s a 0 < ((m:ℝ)+1)*(a-0) := by
    unfold overhead
    price
  have h : ∀ᶠ b in 𝓝 (0:ℝ), overhead m s a b < ((m:ℝ)+1)*(a-b) :=
    (isOpen_lt (by unfold overhead; fun_prop) (by fun_prop)).mem_nhds h0
  have p : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  have g : ∀ᶠ b in 𝓝 (0:ℝ), b < a := gt_mem_nhds ha
  obtain ⟨b, p, g, c⟩ := (p.and ((g.and h).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨b, p, g, ha', c⟩

variable {D ι : ℋ Type} [∀ [Cur], Fintype D]

lemma counting {m s : ℕ} {a b : ℝ} (h : Room m s a b)
    {I : ℋ (Finset ι)}
    (hD : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card D)))
    (hI : K.Bd 0 (Nat.cast (R := ℝ) I.card))
    (r : ℋ (Grid K D → Aux K (m+1) a b → Out K D I m s a b → Prop)) :
    Tiny K (bad r) := by
  have haux : K.Mag (((m:ℝ)+1)*(a-b))
      (Nat.cast (R := ℝ) (Fintype.card (Aux K (m+1) a b))) := by
    simp only [Aux, Digit, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [mul_comm]
    simpa using (num K (sub_nonneg.mpr h.gap.le)).pow (m+1)
  have gp : Ev (0 < (Fintype.card (Grid K D) : ℝ)) :=
    Ev.all fun {_} => Nat.cast_pos.mpr Fintype.card_pos
  have hout : K.Bd (overhead m s a b)
      ((Fintype.card (Out K D I m s a b) : ℝ) / Fintype.card (Grid K D)) := by
    simp only [Out, Rows, Columns, Grid, FieldDig, Digit,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_option,
      Fintype.card_bool, Fintype.card_fin] at gp ⊢
    push_cast at gp ⊢
    unfold overhead
    have ap := h.pos.trans h.gap
    have loc := (hD.add (show K.Bd 0 1 from by dominance only)).pow s
    have bit : K.Bd 0 ((2:ℝ)^s) := by dominance only
    have fld := (num K (add_nonneg h.pos.le h.pos.le)).bd
    have row := loc.mul (bit.mul ((fld.pow (m+1)).pow s))
    have cols := (fld.pow m).pow (m+1)
    have w := (num K (add_nonneg h.pos.le (add_nonneg ap.le h.pos.le))).bd.pow m
    apply ((hI.mul (row.mul (cols.mul w))).mono (by push_cast; exact le_of_eq (by ring))).congr
    evt [gp]
    rw [eq_div_iff gp.ne']
    ring
  have e : Ev (‖(((bad r).card : ℝ) / Fintype.card (Grid K D)) *
      Fintype.card (Aux K (m+1) a b)‖ ≤
      Fintype.card (Out K D I m s a b) / Fintype.card (Grid K D)) := by
    evt [gp]
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    gcongr
    exact count r
  unfold Tiny
  dominance only [e, haux, hout, h.cost]

/-! ## Coding strategies -/

variable {n m s : ℕ} {a b : ℝ}

section
variable {D : Type}

def pull (f : Fin s → Option D) (v : Fin s → ℝ) (d : D) : ℝ :=
  if h : ∃ i, f i = some d then v h.choose else 0

lemma supportCode (S : Finset D) (h : S.card ≤ s) :
    ∃ f : Fin s → Option D, ∀ d : D, (∃ i, f i = some d) ↔ d ∈ S := by
  let e : S ↪ Fin s := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using h))
  refine ⟨Function.extend e (fun d => some d.val) (fun _ => none), fun d => ⟨?_, ?_⟩⟩
  · rintro ⟨i, h⟩
    by_cases h' : ∃ z, e z = i
    · obtain ⟨z, rfl⟩ := h'
      rw [e.injective.extend_apply, Option.some.injEq] at h
      exact h ▸ z.2
    · rw [Function.extend_apply' _ _ _ h'] at h; contradiction
  · intro hd
    exact ⟨e ⟨d, hd⟩, e.injective.extend_apply _ _ _⟩

def strat [Cur] (b : ℝ) (r : Rows K D n s b) (j : Fin n) : D → ℝ :=
  pull r.1 (fun i => read K b b (r.2.2 i j))

def bias [Cur] (b : ℝ) (r : Rows K D n s b) : D → ℝ :=
  pull r.1 (fun i => if r.2.1 i then (1/4 : ℝ) else -1/4)

def nuisance [Cur] (b : ℝ) (c : Columns K m b) (j : Fin (m+1)) : X m :=
  fun i => read K b b (c j i)

def SmallSupport (s : ℕ) (A : Fin n → D → ℝ) : Prop :=
  ∃ S : Finset D, S.card ≤ s ∧ ∀ d ∉ S, ∀ j, A j d = 0

def BiasOK (z : D → ℝ) (L : Fin n → D → ℝ) (w : D → ℝ) : Prop :=
  ∀ d, (w d = if z d ≤ 1/2 then 1/4 else -1/4) ∨
       (w d = 0 ∧ ∀ j, L j d = 0)

end

lemma rowCode (hb : 0 < b)
    (z : ℋ (D → ℝ)) (A : ℋ (Fin n → D → ℝ))
    (hA : K.Bd 0 A) (hs : Ev (SmallSupport s A)) :
    ∃ r : ℋ (Rows K D n s b), ¬ K.Lo 0 (strat K b r - A) ∧
      Ev (BiasOK z (strat K b r) (bias K b r)) ∧
      Ev (∀ d, (∀ j, A j d = 0) → ∀ j, strat K b r j d = 0) := by
  have h : Ev (‖A‖ ≤ K.val ^ (b/2)) := by dominance only [hb, hA]
  have e : Ev (∃ r : Rows K D n s b, ‖strat K b r - A‖ ≤ K.val ^ (-b) ∧
      BiasOK z (strat K b r) (bias K b r) ∧
      ∀ d, (∀ j, A j d = 0) → ∀ j, strat K b r j d = 0) := by
    evt [hs, h, reads K hb hb.le] with hs h g
    obtain ⟨S, hS, gS⟩ := hs
    obtain ⟨f, hf⟩ := supportCode (S.filter fun d => ¬∀ j, A j d = 0)
      ((Finset.card_filter_le _ _).trans hS)
    have hf (d) : (∃ i, f i = some d) ↔ ¬ ∀ j, A j d = 0 := by
      rw [hf, Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨by_contra fun m => h (gS d m), h⟩⟩
    choose dig hd using fun d j => g (A j d)
      ((norm_le_pi_norm (A j) d).trans ((norm_le_pi_norm A j).trans h))
    let r : Rows K D n s b := ⟨f,
      fun i => ((f i).map fun d => decide (z d ≤ 1/2)).getD false,
      fun i => ((f i).map dig).getD default⟩
    have zero d (h : ∀ j, A j d = 0) (j) : strat K b r j d = 0 :=
      dite_eq_right (fun e => ((hf d).mp e) h)
    refine ⟨r, ?_, ?_, zero⟩
    · have pos := Real.rpow_nonneg K.pos.le (-b)
      refine (pi_norm_le_iff_of_nonneg pos).mpr fun j =>
        (pi_norm_le_iff_of_nonneg pos).mpr fun d => ?_
      change |strat K b r j d - A j d| ≤ _
      by_cases h : ∀ j, A j d = 0
      · rw [zero d h, h, sub_zero, abs_zero]; exact pos
      · have hm := (hf d).mpr h
        simpa [strat, pull, r, dite_eq_left hm, hm.choose_spec] using hd d j
    · intro d
      by_cases h : ∀ j, A j d = 0
      · exact .inr ⟨dite_eq_right (fun e => ((hf d).mp e) h), zero d h⟩
      · have hm := (hf d).mpr h
        left; simp [bias, pull, r, dite_eq_left hm, hm.choose_spec]
  obtain ⟨r, h⟩ := Ev.exists_dep.mp e
  rw [Ev.and_iff, Ev.and_iff] at h
  exact ⟨r, by dominance only [hb, h.1], h.2⟩

lemma colCode (hb : 0 < b)
    (B : ℋ (Fin (m+1) → X m)) (hB : K.Bd 0 B) :
    ∃ c : ℋ (Columns K m b), ¬ K.Lo 0 (nuisance K b c - B) := by
  have h : Ev (‖B‖ ≤ K.val ^ (b/2)) := by dominance only [hb, hB]
  have e : Ev (∃ c : Columns K m b, ‖nuisance K b c - B‖ ≤ K.val ^ (-b)) := by
    evt [h, reads K hb hb.le] with h g
    choose c hc using fun j i => g (B j i)
      ((norm_le_pi_norm (B j) i).trans ((norm_le_pi_norm B j).trans h))
    have pos := Real.rpow_nonneg K.pos.le (-b)
    exact ⟨c, (pi_norm_le_iff_of_nonneg pos).mpr fun j =>
      (pi_norm_le_iff_of_nonneg pos).mpr (hc j)⟩
  obtain ⟨c, h⟩ := Ev.exists_dep.mp e
  exact ⟨c, by dominance only [hb, h]⟩

/-! ## Recording shifted points -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shift (L : Fin n → E) (v : X n) : E := ∑ j, v j • L j

lemma shift_norm (L : Fin n → E) (v : X n) :
    ‖shift L v‖ ≤ n * (‖v‖ * ‖L‖) := by
  unfold shift
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, ‖v‖ * ‖L‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

lemma shift_diff (L : Fin n → E) (v w : X n) :
    shift L (v-w) = shift L v - shift L w := by
  simp [shift, sub_smul, Finset.sum_sub_distrib]

lemma shift_zero {D : Type} [Fintype D] (L : Fin n → D → ℝ) (v : X n) (d : D)
    (h : ∀ j, L j d = 0) : shift L v d = 0 := by
  simp [shift, Finset.sum_apply, h]

end

section
variable {E : ℋ Type} [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]

-- Macroscopic derivative recovered from collision displacement, with power-small error.

lemma recover
    (A L : ℋ (Fin n → E)) (v : ℋ (X n)) (x : ℋ E)
    (hL : ¬ K.Lo 0 (L-A)) (hp : Ev (0 < ‖v‖))
    (he : ¬ K.Lo 0 (‖v‖⁻¹ • (x - shift L v))) :
    ¬ K.Lo 0 (‖v‖⁻¹ • x - shift A (‖v‖⁻¹ • v)) := by
  have eq : Ev (‖v‖⁻¹ • x - shift A (‖v‖⁻¹ • v) =
      ‖v‖⁻¹ • (x - shift L v) + ‖v‖⁻¹ • shift (L-A) v) := Ev.all fun {_} => by
    simp only [shift, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib, Finset.smul_sum, ← mul_smul]
    abel
  have h : Ev (‖shift (L-A) v‖ ≤ n * (‖v‖ * ‖L-A‖)) := Ev.all fun {_} => shift_norm _ _
  dominance only [h, hL, hp, eq, he]

lemma shift_bd
    (L : ℋ (Fin n → E)) (hL : K.Bd 0 L)
    (u : ℋ (Aux K n a b)) (hb : 0 < b) (hab : b < a) :
    ¬ K.Lo 0 (shift L (vec K a b u)) := by
  have h : Ev (‖shift L (vec K a b u)‖ ≤ n * (‖vec K a b u‖ * ‖L‖)) :=
    Ev.all fun {_} => shift_norm _ _
  dominance only [h, hL, hb, vec_bd K hab u]

end

section
lemma bias_in {x q : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (hq : |q| < 1/4) :
    x + q + (if x ≤ 1/2 then 1/4 else -1/4) ∈ Set.Ico (0:ℝ) 1 := by
  simp only [Set.mem_Ico, abs_lt] at *
  split <;> price

variable [Cur] {D : Type}

def Records (x : Grid K D) (q w : D → ℝ) (y : Grid K D) : Prop :=
  ∀ d, place K x d + q d + w d - place K y d ∈ Set.Ico 0 (mesh K)

lemma record_exists [Fintype D] (x : Grid K D) (q w : D → ℝ) (hq : ‖q‖ < 1/4)
    (hw : ∀ d, (w d = if place K x d ≤ 1/2 then 1/4 else -1/4) ∨
      (w d = 0 ∧ q d = 0)) :
    ∃ y, Records K x q w y := by
  have e (d) : place K x d + q d + w d ∈ Set.Ico 0 (N K 1 * mesh K) := by
    rw [mesh, mul_inv_cancel₀ (num_pos K _).ne']
    have h := place_mem K x d
    rcases hw d with h' | ⟨h', e⟩
    · rw [h']
      exact bias_in h ((norm_le_pi_norm q d).trans_lt hq)
    · rw [h', e, add_zero, add_zero]; exact h
  choose y hy using fun d => dig_exists (mesh_pos K) (e d)
  exact ⟨y, hy⟩

variable {x x' y : Grid K D} {q q' w : D → ℝ}

lemma record_bound
    (h : Records K x q w y) (h' : Records K x' q' w y) (d : D) :
    |place K x' d - place K x d - (q d - q' d)| < mesh K := by
  rw [show place K x' d - place K x d - (q d - q' d) =
    (place K x' d + q' d + w d - place K y d) -
    (place K x d + q d + w d - place K y d) by abel]
  exact abs_sub_lt_iff.mpr
    ⟨(sub_le_self _ (h d).1).trans_lt (h' d).2, (sub_le_self _ (h' d).1).trans_lt (h d).2⟩

lemma record_freeze
    (h : Records K x q w y) (h' : Records K x' q' w y) (d : D)
    (e : q d = q' d) : x' d = x d := by
  have k := record_bound K h h' d
  rw [e, sub_self, sub_zero] at k
  exact by_contra fun ne => k.not_ge (dig_gap (mesh_pos K) ne)

end

/-! ## The coding relation

The output supplies its own index and strategies. There must exist
a low-error nuisance for this index at the input seed; shifting seed
and nuisance by the output strategies on the auxiliary vector must
match the grid records in the output (within one-sided mesh tolerance
for the seed, two-sided for the nuisance).
-/

def rel {D ι : Type} [Fintype D] [Cur] (m s : ℕ) (a b : ℝ) (I : Finset ι)
    (err : ι → (D → ℝ) → X m → ℝ)
    (x : Grid K D) (u : Aux K (m+1) a b) (o : Out K D I m s a b) : Prop :=
  let r := o.2.1
  let c := o.2.2.1
  let y := o.2.2.2.1
  let d := o.2.2.2.2
  let v := vec K a b u
  Records K x (shift (strat K b r) v) (bias K b r) y ∧
  ∃ t, |err o.1 (place K x) t| ≤ K.val ^ (-2*a) ∧
    ‖(fun j => read K b (a+b) (d j)) - (t + shift (nuisance K b c) v)‖ ≤ K.val ^ (-(a+b))

/-- The same-output certificate gives a second witness. -/
lemma companion (h : Room m s a b)
    (I : ℋ (Finset ι)) (err : ℋ (ι → (D → ℝ) → X m → ℝ))
    (x : ℋ (Grid K D))
    (hx : Ev (x ∉ bad (rel K m s a b I err)))
    (i : ℋ ι) (hi : Ev (i ∈ I))
    (t : ℋ (X m)) (ht : K.Bd 0 t)
    (he : Ev (|err i (place K x) t| ≤ K.val ^ (-2*a)))
    (A : ℋ (Fin (m+1) → D → ℝ)) (B : ℋ (Fin (m+1) → X m))
    (hA : K.Bd 0 A) (hB : K.Bd 0 B) (hs : Ev (SmallSupport s A)) :
    ∃ (w : ℋ ℝ) (v : ℋ (X (m+1))) (x' : ℋ (D → ℝ)) (t' : ℋ (X m)),
      K.SeedPair (err i) (place K x) t A B w v x' t' := by
  -- Build the output for a collision-producing u.
  obtain ⟨u, hu⟩ := Ev.exists_dep.mp (hx.mono fun hx => (not_bad _).mp hx)
  obtain ⟨r, hr, hbias, hfreeze⟩ := rowCode K h.pos (place K x) A hA hs
  obtain ⟨c, hc⟩ := colCode K h.pos B hB
  let v : ℋ (X (m+1)) := vec K a b u
  let L : ℋ _ := strat K b r
  let M : ℋ _ := nuisance K b c
  change ¬ K.Lo 0 (L-A) at hr
  change ¬ K.Lo 0 (M-B) at hc
  have hq : Ev (‖shift L v‖ < 1/4) := by
    unfold v
    dominance only [shift_bd K L (by dominance only [hr, hA]) u h.pos h.gap]
  have hp : K.Bd 0 (t + shift M v) := by
    unfold v
    dominance only [ht, shift_bd K M (by dominance only [hc, hB]) u h.pos h.gap]
  have ha := h.pos.trans h.gap
  obtain ⟨d, hd⟩ := reads_vec K h.pos (add_nonneg ha.le h.pos.le) _ hp
  -- Read off the second witness and bounds from matching records.
  have e : Ev (∃ (x' : Grid K D) (u' : Aux K (m+1) a b) (t' : X m),
      let diff := v - vec K a b u'
      u ≠ u' ∧
      |err i (place K x') t'| ≤ K.val ^ (-2*a) ∧
      ‖place K x' - place K x - shift L diff‖ ≤ mesh K ∧
      ‖t' - t - shift M diff‖ ≤ 2 * K.val ^ (-(a+b)) ∧
      (∀ j, (∀ k, A k j = 0) → place K x' j = place K x j)) := by
    evt [hu, hbias, hq, hi, he, hd, hfreeze]
    obtain ⟨y, hy⟩ := record_exists K x _ (bias K b r) hq fun j =>
      (hbias j).imp_right fun h => ⟨h.1, shift_zero L v j h.2⟩
    obtain ⟨x', u', ⟨hy', t', he', hd'⟩, hne⟩ :=
      hu (⟨i, hi⟩, r, c, y, d) ⟨hy, t, he, hd⟩
    refine ⟨x', u', t', ?_, he', ?_, ?_, ?_⟩
    · intro eq; subst u'
      exact hne ⟨(funext fun j => record_freeze K hy hy' j rfl).symm, rfl⟩
    · rw [shift_diff]
      exact (pi_norm_le_iff_of_nonneg (mesh_pos K).le).mpr fun j =>
        (record_bound K hy hy' j).le
    · rw [shift_diff, two_mul]
      let rcd := fun j => read K b (a+b) (d j)
      rw [show t'-t-(shift M v - shift M (vec K a b u')) =
        (rcd-(t + shift M v)) - (rcd-(t' + shift M (vec K a b u'))) by abel]
      exact (norm_sub_le _ _).trans (add_le_add hd hd')
    · intro j h
      have hz := hfreeze j h
      unfold place
      rw [record_freeze K hy hy' j ((shift_zero L v j hz).trans (shift_zero L _ j hz).symm)]
  obtain ⟨x', e⟩ := Ev.exists_dep.mp e
  obtain ⟨u', e⟩ := Ev.exists_dep.mp e
  obtain ⟨t', e⟩ := Ev.exists_dep.mp e
  simp only [Ev.and_iff] at e
  obtain ⟨hne, he', hL, hM, hfreeze⟩ := e
  -- Take h the auxiliary vector gap; the errors are small even after dividing by h.
  have low : Ev (K.val ^ (-a) ≤ ‖v - vec K a b u'‖) := hne.mono fun h => vec_gap K h
  have pos := low.mono fun h => lt_of_lt_of_le (Real.rpow_pos_of_pos K.pos _) h
  refine ⟨_, _, place K x', t', {
    small := ?_
    pos := pos
    unit := ?_
    ball := Ev.all fun {_} => place_ball K _
    error := by dominance only [he, low, ha]
    error' := by dominance only [he', low, ha]
    seed := recover K A L _ _ hr pos ?_
    param := recover K B M _ _ hc pos (by dominance only [hM, low, h.pos])
    freeze := hfreeze
  }⟩
  · unfold v
    dominance only [vec_bd K h.gap u, vec_bd K h.gap u', h.pos]
  · evt [pos]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr pos.le), inv_mul_cancel₀ pos.ne']
  · unfold mesh at hL
    dominance only [hL, low, h.mesh, num K zero_le_one]

/-! ## Assembling the filter and selecting scales -/

lemma coord {I : ℋ (Finset ι)}
    (hD : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card D)))
    (hI : K.Bd 0 (Nat.cast (R := ℝ) I.card))
    (err : ℋ (ι → (D → ℝ) → X m → ℝ)) :
    ∀ᶠ (x : ℋ (Grid K D)) in huge K, K.Tangent m I err (place K x) := by
  obtain ⟨a, -, ha, lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  choose b hb using fun s => room m s (a s) (ha s).1 (ha s).2
  refine ⟨_, fun s => counting K (hb s) hD hI (rel K m s (a s) (b s) I err), ?_⟩
  intro x hx i t hi ht he A B hA hB hs
  obtain ⟨s, hs⟩ := hs
  obtain ⟨c, p, hc⟩ := not_lo_iff.mp he
  obtain ⟨n, hn, ha⟩ := ((eventually_ge_atTop s).and
    (lim.eventually (gt_mem_nhds (show 0 < -c/2 by price only [p])))).exists
  have hca : c < -2 * a n := by
    change a n < _ at ha
    price only [ha]
  exact companion K (hb n) I err x (hx _) i hi t ht (by dominance only [hc, hca])
    A B hA hB (hs.mono fun ⟨S, h, g⟩ => ⟨S, h.trans hn, g⟩)

variable {T U : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma transport {I : ℋ (Finset ι)} (e : T ≃L[ℝ] U)
    (err : ℋ (ι → (D → ℝ) → T → ℝ)) (x : ℋ (D → ℝ)) :
    K.Tangent m I (fun i x t => err i x (e.symm t)) x → K.Tangent m I err x := by
  intro hx i t hi ht he A B hA hB hs
  have te : Ev (‖e t‖ ≤ ‖e.toContinuousLinearMap‖ * ‖t‖) :=
    Ev.all fun {_} => e.toContinuousLinearMap.le_opNorm t
  have Be : Ev (‖fun j => e (B j)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖B‖) :=
    Ev.all fun {_} => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      (e.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _))
  obtain ⟨h, v, x', t', g⟩ := hx (t := e t) hi
    (by dominance only [ht, te]) (by simpa using he)
    A (fun j => e (B j)) hA (by dominance only [hB, Be]) hs
  refine ⟨h, v, x', e.symm t', {
    small := g.small
    pos := g.pos
    unit := g.unit
    ball := g.ball
    error := by simpa using g.error
    error' := g.error'
    seed := g.seed
    param := ?_
    freeze := g.freeze
  }⟩
  have est : Ev (‖h⁻¹ • (e.symm t'-t) - ∑ j, v j • B j‖ ≤ ‖e.symm.toContinuousLinearMap‖ *
      ‖h⁻¹ • (t'-e t) - ∑ j, v j • e (B j)‖) :=
    Ev.all fun {_} => by
      simpa using e.symm.toContinuousLinearMap.le_opNorm (h⁻¹ • (t'-e t) - ∑ j, v j • e (B j))
  dominance! only [est, g.param]

end Tcount

open Tcount

-- end internal

/-- Filter of large events for a seed in the hypercube. -/
public def seeds (K : Scale) (D : ℋ Type) [∀ [Cur], Fintype D] : Filter (ℋ (D → ℝ)) := /-impl-/
  (huge K (G := Grid K D)).map (fun (x : ℋ (Grid K D)) => place K x)

variable (K : Scale)
variable (D : ℋ Type) [∀ [Cur], Fintype D]

public instance : (K.seeds D).NeBot := /-impl-/ by
  unfold seeds; infer_instance

public theorem seeds_ball : ∀ᶠ (x : ℋ (D → ℝ)) in K.seeds D, Ev (‖x‖ ≤ 1) := /-impl-/ by
  rw [seeds, eventually_map]
  exact Eventually.of_forall fun _ => Ev.all fun {_} => place_ball K _

variable {D} {ι : ℋ Type}
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable [FiniteDimensional ℝ T]

/-- Tangent selection. The same filter works for all tests. -/
public theorem tangent {m : ℕ} {I : ℋ (Finset ι)}
    (hD : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card D)))
    (hm : Module.finrank ℝ T = m)
    (hI : K.Bd 0 (Nat.cast (R := ℝ) I.card))
    (err : ℋ (ι → (D → ℝ) → T → ℝ)) :
    ∀ᶠ (x : ℋ (D → ℝ)) in K.seeds D, K.Tangent m I err x := /-impl-/ by
  let e : T ≃L[ℝ] X m := .ofFinrankEq (by simp [hm, X])
  rw [seeds, eventually_map]
  exact (coord K hD hI _).mono fun x => transport K e err _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
