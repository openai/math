module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Letters

/-!
# Ordered words in bridge masks

Take a finite roster of legs. Labels follow cumulated endpoints.
The operators per word need not commute; we choose a fixed order of
composition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.CategoryTheory CategoryTheory Common Classical P2 SharedCat

section
variable {A : Type*} [Ring A]

/-- Ordered product. -/
def splice {n : ℕ} (f : Fin n → A) := (List.ofFn f).prod

lemma splice_zero (f : Fin 0 → A) : splice f = 1 := by simp [splice]

lemma splice_succ {n : ℕ} (f : Fin (n+1) → A) :
    splice f = f 0 * splice (fun i => f i.succ) := by
  simp [splice, List.ofFn_succ]

variable {n : ℕ}

lemma splice_one : splice (fun _ : Fin n => (1 : A)) = 1 := by
  induction n with
  | zero => exact splice_zero _
  | succ _ ih => rw [splice_succ,one_mul,ih]

lemma splice_zero_of (f : Fin n → A) (i : Fin n) (hi : f i = 0) :
    splice f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ _ ih =>
    rw [splice_succ]
    cases i using Fin.cases with
    | zero => rw [hi,zero_mul]
    | succ i => rw [ih _ i hi,mul_zero]

variable {I : Fin n → Type*} [∀ i, Fintype (I i)]


lemma sum_pi_cons {J : Fin (n+1) → Type*} [∀ i, Fintype (J i)]
    (f : (∀ i, J i) → A) :
    ∑ u, f u = ∑ a, ∑ v, f (Fin.cons a v) := by
  rw [← (Fin.consEquiv J).sum_comp f,Fintype.sum_prod_type]
  rfl

lemma sum_splice (f : ∀ i, I i → A) :
    ∑ u : ∀ i, I i, splice (fun i => f i (u i)) = splice (fun i => ∑ a, f i a) := by
  induction n with
  | zero => rw [Fintype.sum_unique,splice_zero,splice_zero]
  | succ _ ih =>
    rw [sum_pi_cons]
    simp_rw [splice_succ,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum]
    rw [← Finset.sum_mul, ih (fun i => f i.succ)]

lemma sum_splice_one (f : ∀ i, I i → A) (h : ∀ i, ∑ a, f i a = 1) :
    ∑ u : ∀ i, I i, splice (fun i => f i (u i)) = 1 := by
  simp_rw [sum_splice,h]
  exact splice_one

lemma weight_splice (f : ∀ i, I i → A) (h : ∀ i, ∑ a, f i a = 1)
    (i : Fin n) (z : I i → ℤ) :
    ∑ u : ∀ j, I j, z (u i) • splice (fun j => f j (u j)) = ∑ a, z a • f i a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ _ ih =>
    rw [sum_pi_cons]
    simp_rw [splice_succ,Fin.cons_zero,Fin.cons_succ]
    cases i using Fin.cases with
    | zero =>
      simp_rw [Fin.cons_zero, ← Finset.smul_sum, ← Finset.mul_sum,
        sum_splice_one (fun i => f i.succ) (fun _ => h _), mul_one]
    | succ i =>
      simp_rw [Fin.cons_succ, ← mul_smul_comm, ← Finset.mul_sum]
      rw [← Finset.sum_mul, h 0, one_mul]
      exact ih (fun i => f i.succ) (fun _ => h _) i z

lemma bucket_splice {J : Fin n → Type*} (f : ∀ i, I i → A)
    (p : ∀ i, I i → J i) (j : ∀ i, J i) :
    ∑ u : ∀ i, I i, keep ((fun i => p i (u i)) = j) (splice (fun i => f i (u i))) =
      splice (fun i => ∑ a, keep (p i a = j i) (f i a)) := by
  rw [← sum_splice (fun i a => keep (p i a = j i) (f i a))]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : (fun i => p i (u i)) = j
  · subst j; simp [keep]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [keep_no h]
  symm
  exact splice_zero_of _ i (keep_no hi _)

end

section
variable {n : ℕ} {C : Type*} [Category* C] [Preadditive C] {W : Pole ⥤ C}
  {p : Fin n → Pole} (f : Fin n → Op W)

lemma splice_admits (h : ∀ i, (f i).Admits (p i)) :
    (splice f).Admits (∑ i, p i) := by
  induction n with
  | zero => rw [splice_zero,Finset.univ_eq_empty,Finset.sum_empty]; exact .one
  | succ _ ih =>
    rw [splice_succ, Fin.sum_univ_succ]
    exact (h 0).mul (ih _ fun _ => h _)

lemma splice_silent (h : ∀ i, (f i).Admits (p i))
    {d : ℝ} {v : Place ℚ} {z : Local v ℤ}
    (i : Fin n) (hi : Silent d (p i) (scalar W z * fixed v (f i))) :
    Silent d (∑ i, p i) (scalar W z * fixed v (splice f)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ _ ih =>
    rw [splice_succ,map_mul,← mul_assoc,Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero => exact hi.mul (.fixed v (splice_admits _ (fun _ => h _)))
    | succ i =>
      rw [scalar_central,mul_assoc]
      exact .mul_left (.fixed v (h 0)) (ih _ (fun _ => h _) i hi)

lemma admits_weight {I J : Type*} [Fintype I] [Fintype J] {q : Pole} (a : I → Op W)
    (b : I → J) (h : ∀ j, (∑ i, keep (b i = j) (a i)).Admits q) (z : J → ℤ) :
    (∑ i, z (b i) • a i).Admits q := by
  have : (∑ j, z j • ∑ i, keep (b i = j) (a i)) = ∑ i, z (b i) • a i := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [keep]
  rw [← this]
  exact Motion.Admits.sum fun j _ => (h j).zsmul _

end

local notation "Ω" => AlgebraicClosure ℚ

variable {Y : GS ℚ} {a : Shape}

/-- List of legs with the target equation: multiplying total
displacement by m gives the point for the prescribed boundary h. -/
structure Roster (M : OneMotive Y a) where
  d : ℕ
  leg : Fin d → Leg Y
  m : ℕ
  h : a → ℤ
  mul : m • (∑ i, (leg i).δ) = Y.extend ℚ Ω (M.points h)

variable {M : OneMotive Y a}

namespace Roster

variable (A : Roster M) (r : Round) (R : Realization) (x : ℝ) [R.World]

def y := ∑ i, (A.leg i).δ

def origin : Origin M A.m A.y where
  arc := .sum (fun i => (A.leg i).arc) rfl
  h := A.h
  mul := A.mul

abbrev Word := ∀ i, (A.leg i).Letter r

def price := ∑ i, (A.leg i).price r

lemma nonneg : 0 ≤ A.price r :=
  Finset.sum_nonneg fun i _ => (A.leg i).nonneg r

lemma le_price (i) : (A.leg i).price r ≤ A.price r :=
  Finset.single_le_sum (f := fun j => (A.leg j).price r)
    (fun j _ => (A.leg j).nonneg r) (Finset.mem_univ i)

def op (u : A.Word r) := splice fun i => (A.leg i).op r R x (u i)

lemma sum_op : ∑ u, A.op r R x u = 1 :=
  sum_splice_one _ (fun i => (A.leg i).sum_op ..)

lemma weight_op (i) (z : (A.leg i).Letter r → ℤ) :
    ∑ u, z (u i) • A.op r R x u = ∑ l, z l • (A.leg i).op r R x l :=
  weight_splice _ (fun j => (A.leg j).sum_op ..) i z

lemma admits (u) : (A.op r R x u).Admits (A.price r) :=
  splice_admits _ fun i => (A.leg i).admits ..

variable {m : ℕ+} (h : (m : ℕ) ∣ r.n)

def down (u : A.Word r) : A.Word (r.lower m) := fun i => (A.leg i).down r h (u i)

lemma admits_down (z : A.Word (r.lower m) → ℤ) :
    (∑ u, z (A.down r h u) • A.op r R x u).Admits (A.price (r.lower m)) := by
  refine admits_weight _ _ (fun j => ?_) _
  unfold op down
  rw [bucket_splice]
  exact splice_admits _ fun i => (A.leg i).bucket ..

def point (u : A.Word r) := ∑ i, (A.leg i).point r (u i)

lemma point_down (u) :
    A.point (r.lower m) (A.down r h u) = ((r.n : ℕ) / m) • A.point r u := by
  simp [point,down,Leg.point_down,Finset.smul_sum]

variable {v : Place ℚ} {d : ℝ}

abbrev Clash (v : Place ℚ) (d : ℝ) := ∀ i, (A.leg i).Clash r v d

def dead (D : A.Clash r v d) (u : A.Word r) : Zone v :=
  Finset.univ.sup fun i => (D i).dead (u i)

lemma single_live (D : A.Clash r v d) (u) (x) (hx : x ∉ A.dead r D u) (i) :
    x ∉ (D i).dead (u i) :=
  have : (D i).dead (u i) ≤ A.dead r D u :=
    Finset.le_sup (f := fun j => (D j).dead (u j)) (Finset.mem_univ i)
  fun h => hx (this h)

lemma silent (D : A.Clash r v d) (u) :
    Silent d (A.price r) (scalar _ (flag (A.dead r D u)) * fixed v (A.op r R x u)) :=
  Silent.flag_finsup (fun i _ => splice_silent _ (fun j => (A.leg j).admits ..)
    i ((A.leg i).silent r R x v d (D i) (u i)))

variable [Y.IsSemiAV]

def shade (u : A.Word r) := ∑ i, (A.leg i).shade r M (u i)

def color (u : A.Word r) := A.origin.coloring (A.shade r u)

lemma tracks (u) : Tracks M A.origin.arc r.n (A.point r u) (A.shade r u) :=
  Tracks.sum (fun i => (A.leg i).tracks r M (u i)) rfl

lemma transform (u) (γ : ArchSector) :
    M.Transform γ.gal m
      (A.origin.vector m (A.point (r.lower m) (A.down r h u))) (A.color r u γ) := by
  rw [point_down]
  exact A.origin.transform ((A.tracks r u).down h) _

lemma weight_color (γ) (b : M.shape) :
    ∑ u, A.color r u γ b • A.op r R x u =
      A.origin.base γ b • (1 : Op (R.sWire x)) +
        A.m • ∑ i, ∑ l, (A.leg i).shade r M l γ b • (A.leg i).op r R x l := by
  simp only [color, Origin.coloring_apply, shade, loc_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, add_smul, smul_assoc, Finset.sum_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_op, ← Finset.smul_sum,
    Finset.sum_comm]
  simp_rw [A.weight_op r R x _ (fun l => (A.leg _).shade r M l γ b)]

end Roster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
