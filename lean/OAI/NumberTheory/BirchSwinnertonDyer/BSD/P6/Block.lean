module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Coord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Coordinate blocks and static arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open SharedCat

variable {I : Type*} {x y z : I → RList}

namespace PMatrix

variable {R : Type*}

/-- Take a submatrix (families). -/
def submatrix {x' y' : I → RList} (F : PMatrix R y x)
    (r : ∀ i, y' i → y i) (c : ∀ i, x' i → x i) : PMatrix R y' x' :=
  of fun i a b => F i (r i a) (c i b)

@[simp] theorem submatrix_apply {x' y' : I → RList} (F : PMatrix R y x)
    (r : ∀ i, y' i → y i) (c : ∀ i, x' i → x i) (i a b) :
    F.submatrix r c i a b = F i (r i a) (c i b) := rfl

variable [Ring R]

/-- `e` identifies `F` with a diagonal block of `G`, with both off-diagonal
rectangles vanishing. -/
structure IsBlock (e : ∀ i, x i ↪ y i) (F : PMatrix R x x) (G : PMatrix R y y) : Prop where
  diag : ∀ i r c, G i (e i r) (e i c) = F i r c
  row : ∀ i r c, c ∉ Set.range (e i) → G i (e i r) c = 0
  col : ∀ i r c, r ∉ Set.range (e i) → G i r (e i c) = 0

def rows (G : PMatrix R y z) (e : ∀ i, x i ↪ y i) : PMatrix R x z :=
  G.submatrix (fun i => e i) (fun _ => id)

def cols (G : PMatrix R z y) (e : ∀ i, x i ↪ y i) : PMatrix R z x :=
  G.submatrix (fun _ => id) (fun i => e i)

omit [Ring R] in
@[simp] theorem rows_apply (G : PMatrix R y z) (e : ∀ i, x i ↪ y i) (i r c) :
    G.rows e i r c = G i (e i r) c := rfl

omit [Ring R] in
@[simp] theorem cols_apply (G : PMatrix R z y) (e : ∀ i, x i ↪ y i) (i r c) :
    G.cols e i r c = G i r (e i c) := rfl

variable [TopologicalSpace R] {e : ∀ i, x i ↪ y i}
  {F F' : PMatrix R x x} {G G' : PMatrix R y y}

namespace IsBlock

theorem mul_rows (h : IsBlock e F G) (H : PMatrix R y z) :
    F * H.rows e = (G * H).rows e := by
  ext i r c
  rw [rows_apply, mul_apply, mul_apply]
  rw [← (e i).injective.tsum_eq]
  · simp [h.diag]
  · intro k hk
    by_contra hne
    exact hk (by simp [h.row i r k hne])

theorem cols_mul (h : IsBlock e F G) (H : PMatrix R z y) :
    H.cols e * F = (H * G).cols e := by
  ext i r c
  rw [cols_apply, mul_apply, mul_apply]
  rw [← (e i).injective.tsum_eq]
  · simp [h.diag]
  · intro k hk
    by_contra hne
    exact hk (by simp [h.col i k c hne])

theorem mul (h : IsBlock e F G) (h' : IsBlock e F' G') :
    IsBlock e (F * F') (G * G') where
  diag i r c := by
    rw [← rows_apply (G * G') e, ← h.mul_rows, mul_apply, mul_apply]
    simp [h'.diag]
  row i r c hc := by
    rw [← rows_apply (G * G') e, ← h.mul_rows, mul_apply]
    simp [fun a => h'.row i a c hc]
  col i r c hr := by
    rw [← cols_apply (G * G') e, ← h'.cols_mul, mul_apply]
    simp [fun a => h.col i r a hr]

theorem idem (h : IsBlock e F G) (hg : G * G = G) :
    F * F = F := by
  ext i r c
  rw [← (h.mul h).diag, hg, h.diag]

end IsBlock
end PMatrix

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C} {b : PBase W I}

namespace PMatrix

/-- A tame depth-diagonal static matrix. -/
structure Vertical (b : PBase W I) (F : PMatrix (End W) y x) : Prop where
  depth : ∀ i r c, (y i).d r ≠ (x i).d c → F i r c = 0
  supported : ∀ i r c, F i r c ∈ b.S i
  weight : Weight (PCoord.param b.u) (fun _ => 0) F.entry

variable {F : PMatrix (End W) y x}

theorem Vertical.submatrix (h : F.Vertical b) {x' y' : I → RList}
    (r : ∀ i, y' i → y i) (c : ∀ i, x' i → x i)
    (hr : ∀ i a, (y i).d (r i a) = (y' i).d a)
    (hc : ∀ i a, (x i).d (c i a) = (x' i).d a) :
    (F.submatrix r c).Vertical b where
  depth _ _ _ hd := h.depth _ _ _ (by rwa [hr, hc])
  supported _ _ _ := h.supported ..
  weight := by
    refine (h.weight.reindex
      (fun e : PCoord y' x' => ⟨e.i, r e.i e.row, c e.i e.col⟩)).mono ?_
    apply (Poly.refl _).congr
    intro e
    simp only [PCoord.param, PCoord.dx, PCoord.dy, hr, hc]

theorem Vertical.supported_const (h : F.Vertical b) : F.const.Supported b :=
  fun _ _ _ => (Formal.const_mem_support _).2 (h.supported ..)

theorem Vertical.decay [CostLinear ℝ C] (h : F.Vertical b) :
    F.const.Decay b 0 dropF :=
  decay_const_triangular h.weight (fun _ _ _ hd => h.depth _ _ _ hd.ne)

end PMatrix

namespace PCat

variable {X Y Z : PCat b}

theorem vertical (X : PCat b) : X.e.Vertical b :=
  ⟨X.depth, X.supported, X.weight⟩

section
variable [CostLinear ℝ C]
variable (F : PMatrix (End W) Y.l X.l) (h : F.Vertical b)
  (hs : F * X.e = F) (ht : Y.e * F = F)

/-- Arrow given by a vertical matrix. -/
def ofVertical (F : PMatrix (End W) Y.l X.l) (h : F.Vertical b)
    (hs : F * X.e = F) (ht : Y.e * F = F) : X ⟶ Y :=
  ⟨F.const, h.supported_const, ⟨0, h.decay.delay_of_dropF⟩,
    by rw [← PMatrix.const_mul, hs], by rw [← PMatrix.const_mul, ht]⟩

@[simp] theorem ofVertical_mat : (ofVertical F h hs ht).mat = F.const := rfl

theorem forward_ofVertical : Forward (ofVertical F h hs ht) := h.decay
end

/-- A coordinate block: the first object identified as a diagonal block of
the second, preserving depth. -/
structure Block (X Y : PCat b) where
  inc : ∀ i, X.l i ↪ Y.l i
  depth : ∀ i a, (Y.l i).d (inc i a) = (X.l i).d a
  isBlock : PMatrix.IsBlock inc X.e Y.e

namespace Block

variable [CostLinear ℝ C] (e : Block X Y)

def ι : X ⟶ Y :=
  ofVertical (Y.e.cols e.inc) (Y.vertical.submatrix _ _ (fun _ _ => rfl) e.depth)
    (by rw [e.isBlock.cols_mul, Y.idem]) (congrArg (fun M => M.cols e.inc) Y.idem)

def π : Y ⟶ X :=
  ofVertical (Y.e.rows e.inc) (Y.vertical.submatrix _ _ e.depth (fun _ _ => rfl))
    (congrArg (fun M => M.rows e.inc) Y.idem) (by rw [e.isBlock.mul_rows, Y.idem])

@[simp] theorem forward_ι : Forward e.ι := forward_ofVertical ..

@[simp] theorem forward_π : Forward e.π := forward_ofVertical ..

theorem ι_mat (i r c) : e.ι.mat i r c = Y.e.const i r (e.inc i c) := rfl

theorem π_mat (i r c) : e.π.mat i r c = Y.e.const i (e.inc i r) c := rfl

/-- Precomposing with block inclusion selects columns. -/
theorem ι_comp_mat (f : Y ⟶ Z) :
    (e.ι ≫ f).mat = f.mat.cols e.inc :=
  congrArg (fun M => M.cols e.inc) f.mat_e

/-- Postcomposing with block projection selects rows. -/
theorem comp_π_mat (f : Z ⟶ Y) :
    (f ≫ e.π).mat = f.mat.rows e.inc :=
  congrArg (fun M => M.rows e.inc) f.e_mat

@[reassoc (attr := simp)]
theorem ι_π : e.ι ≫ e.π = 𝟙 _ := by
  apply Hom.ext; rw [ι_comp_mat, mat_id]
  apply PMatrix.ext; intro i r c
  simp only [PMatrix.cols_apply, π_mat, PMatrix.const_apply, e.isBlock.diag]

@[reassoc]
theorem ι_π_disjoint (d : Block Z Y) (h : ∀ i a a', e.inc i a ≠ d.inc i a') :
    e.ι ≫ d.π = 0 := by
  apply Hom.ext; rw [ι_comp_mat, mat_zero]
  apply PMatrix.ext; intro i r c
  have hc : e.inc i c ∉ Set.range (d.inc i) := fun ⟨_,hc⟩ => h _ _ _ hc.symm
  simp [π_mat, d.isBlock.row i r _ hc]

theorem cover_ext {T : Type*} {X : T → PCat b} (e : ∀ t, Block (X t) Y)
    (cover : ∀ i a, ∃ t, a ∈ Set.range ((e t).inc i))
    {f g : Y ⟶ Z} (h : ∀ t, (e t).ι ≫ f = (e t).ι ≫ g) :
    f = g := by
  apply Hom.ext; apply PMatrix.ext; intro i r c
  obtain ⟨t,c,rfl⟩ := cover i c
  have h' := congrArg Hom.mat (h t)
  rw [ι_comp_mat, ι_comp_mat] at h'
  exact congrArg (fun F => F i r c) h'

/-- A finite partition into blocks gives a fast sum. -/
@[instance_reducible] def sum {T : Type*} {X : T → PCat b} (e : ∀ t, Block (X t) Y)
    (cover : ∀ i a, ∃ t, a ∈ Set.range ((e t).inc i))
    (disj : ∀ t u, t ≠ u → ∀ i a a', (e t).inc i a ≠ (e u).inc i a') :
    FastSum X where
  obj := Y
  ι t := (e t).ι
  π t := (e t).π
  ι_π_self t := (e t).ι_π
  ι_π_ne h := ι_π_disjoint _ _ (disj _ _ h)
  ι_del _ := (forward_ι _).del
  π_del _ := (forward_π _).del
  total := by
    intro _
    apply cover_ext e cover
    intro t
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · simp
    intro u _ h
    rw [ι_π_disjoint_assoc _ _ (disj _ _ h.symm), Limits.zero_comp]

end Block

section Restrict

variable (X) (s : I → Set ℕ)

abbrev restrList (i : I) : RList :=
  (X.l i).sub {a | (X.l i).d a ∈ s i}

abbrev restrInc (i) : X.restrList s i ↪ X.l i :=
  ⟨Subtype.val, Subtype.val_injective⟩

abbrev restrMat : PMatrix (End W) (X.restrList s) (X.restrList s) :=
  X.e.submatrix (fun _ => Subtype.val) (fun _ => Subtype.val)

theorem restrMat_isBlock :
    PMatrix.IsBlock (X.restrInc s) (X.restrMat s) X.e where
  diag _ _ _ := rfl
  row i r c hc := by
    apply X.depth
    change (X.l i).d r.val ≠ (X.l i).d c
    intro h
    have hr : (X.l i).d r.val ∈ s i := r.property
    rw [h] at hr
    exact hc ⟨⟨c, hr⟩, rfl⟩
  col i r c hr := by
    apply X.depth
    change (X.l i).d r ≠ (X.l i).d c.val
    intro h
    have hc : (X.l i).d c.val ∈ s i := c.property
    rw [← h] at hc
    exact hr ⟨⟨r, hc⟩, rfl⟩

theorem restrMat_vertical : (X.restrMat s).Vertical b :=
  X.vertical.submatrix _ _ (fun _ _ => rfl) (fun _ _ => rfl)

/-- Restrict to a set of depths. -/
@[instance_reducible] def restrict : PCat b where
  l := X.restrList s
  e := X.restrMat s
  format := X.format.sub _
  depth := (X.restrMat_vertical s).depth
  supported := (X.restrMat_vertical s).supported
  weight := (X.restrMat_vertical s).weight
  idem := (X.restrMat_isBlock s).idem X.idem

@[instance_reducible] def restrictBlock : Block (X.restrict s) X where
  inc := X.restrInc s
  depth _ _ := rfl
  isBlock := X.restrMat_isBlock s

end Restrict

end PCat

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
