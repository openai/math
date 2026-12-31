module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.PathSlot

/-!
# Matrix calculus with paths

Lift scalar rewrites to commute scalar paths past operator matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
open Studio Fabric.Op

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {a b c d e : D}

variable {X Y Z : Node R D} {J L : Type}

variable [Fintype L]

/-- Displaying the coefficients of a path between amplified nodes. -/
structure Table (p : Path (X.pow L) (Y.pow J)) (entry : J → L → Path X Y) : Prop where
  fee (j l) : (entry j l).fee = p.fee
  unpack {a b : D} (le : a+p.fee ≤ b) (x : L → X.obj a) (j : J) :
    p.map le x j = ∑ l, (entry j l).map ((add_le_add_right (fee j l).le _).trans le) (x l)

variable {p : Path (X.pow L) (Y.pow J)} {e : J → L → Path X Y}

theorem Table.left (T : Table p e) (q : Path Y Z) :
    Table (p ≫ₛ q.pow J) (fun j l => e j l ≫ₛ q) where
  fee j l := by simp [T.fee]
  unpack {a b} le x j := by
    erw [seq_map, LinearMap.comp_apply, pow_map, T.unpack, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_map _ _ _ _ _

theorem Table.right (T : Table p e) (q : Path Z X) :
    Table (q.pow L ≫ₛ p) (fun j l => q ≫ₛ e j l) where
  fee j l := by simp [T.fee]
  unpack {a b} le x j := by
    rw [seq_map, LinearMap.comp_apply, T.unpack]
    exact Finset.sum_congr rfl fun _ _ => rfl

theorem Table.neg (T : Table p e) : Table (-p) (fun j l => -(e j l)) where
  fee := T.fee
  unpack {a b} le x j := by
    rw [neg_map, LinearMap.neg_apply, Pi.neg_apply, T.unpack]
    simp

theorem Table.le {p' : Path (X.pow L) (Y.pow J)} {e' : J → L → Path X Y}
    (T : Table p e) (T' : Table p' e')
    (h : p.fee ≤ p'.fee) (le : ∀ j l, e j l ≤ e' j l) :
    p ≤ p' :=
  le_test p p' h fun _ => LinearMap.ext fun x => funext fun j => by
    rw [T.unpack, T'.unpack]
    apply Finset.sum_congr rfl
    intro l _
    exact LinearMap.congr_fun ((le j l).eqn _ _) (x l)

theorem Table.eq {p' : Path (X.pow L) (Y.pow J)} {e' : J → L → Path X Y}
    (T : Table p e) (T' : Table p' e')
    (h : p.fee = p'.fee) (eqn : ∀ j l, e j l = e' j l) :
    p = p' :=
  eq_of_same_fee (T.le T' h.le fun j l => (eqn j l).le) h

variable {F G H : Fabric R D} {K K' : Set D} {r s : D}

/-- A path from a matrix of slot operators. -/
def mat (M : Matrix J L (F.Op G K r)) (i : ℤ) :
    Path ((stage F K i).pow L) ((stage G K i).pow J) where
  fee := r
  map le := mh M i le
  pre h k := LinearMap.ext fun x => mh_pre M i h k x
  post h k := LinearMap.ext fun x => mh_post M i h k x

@[simp] theorem mat_fee (M : Matrix J L (F.Op G K r)) (i : ℤ) : (mat M i).fee = r := rfl

theorem mat_runs (M : Matrix J L (F.Op G K r)) (i : ℤ) (le : a+r ≤ b) :
    Runs (mat M i) a b (mh M i le) :=
  (mat M i).runs le

theorem table_mat (M : Matrix J L (F.Op G K r)) (i : ℤ) :
    Table (mat M i) (fun j l => op (M j l) i) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mat_mpay (M : Matrix J L (F.Op G K r)) (i : ℤ) (le : r ≤ s) :
    mat (mpay M le) i = (mat M i).pay le := rfl

theorem mat_diagMatrix [DecidableEq L] (f : F.Op G K r) (i : ℤ) :
    mat (diagMatrix L f) i = (op f i).pow L := by
  refine ext rfl ?_
  intro _ _ h _
  exact LinearMap.ext fun x => funext fun j => mh_diagMatrix f i h x j

theorem mat_mid [DecidableEq L] (F : Fabric R D) (K : Set D) (i) :
    mat (mid F K L) i = unit _ :=
  mat_diagMatrix ..

theorem mat_mcomp [Fintype J] {ι : Type}
    (N : Matrix ι J (G.Op H K s)) (M : Matrix J L (F.Op G K r)) (i) :
    mat (mcomp N M) i = mat M i ≫ₛ mat N i := by
  refine eq_of_tie (r+s) rfl rfl ?_
  intro a b e
  exact (mat_runs _ _ e.le).tie
    ((mat_runs _ _ le_rfl).seq (mat_runs _ _ ((add_assoc ..).le.trans e.le)))
    (mh_mcomp N M i ..)

theorem cut_mat (M : Matrix J L (F.Op G K r)) (h : K ⊆ K') (i) :
    (cut F h i).pow L ≫ₛ mat (mcut M h) i = mat M i ≫ₛ (cut G h i).pow J := by
  refine ((table_mat ..).right _).eq ((table_mat ..).left _) (by simp) ?_
  exact fun _ _ => cut_op ..

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
