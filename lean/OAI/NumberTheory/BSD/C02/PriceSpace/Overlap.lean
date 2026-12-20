module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Recovery
public import OAI.NumberTheory.BSD.C02.Studio.PaintMore
public import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Overlapping outputs of equation presentations

On a direct sum of rows (equations + outputs), regard the *restriction*
as the value presented. To take the supremum of two presented values we
concatenate the equations in disjoint blocks, but overlap the outputs. We
record formulas for this operation both in panel tensors and in row models.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u} {K S : Type} [Field K]
variable {a : Atmos I K} {E D O : Row I} {C : Catalog S}

namespace Mat

variable (a E D O)

def overlap : Mat a (E+D+O) (E+O+(D+O)) :=
  copair ((inl a E D).block 1) ((inr a E D).block 1)

def overlapSection : Mat a (E+O+(D+O)) (E+D+O) :=
  pair ((fst a E D).block 1) ((snd a E D).block 0)

theorem overlap_split : overlap a E D O * overlapSection a E D O = 1 := by
  rw [overlap, overlapSection, copair_mul_pair, block_mul_block, block_mul_block,
    one_mul, one_mul]
  apply pair_ext
  · rw [mul_add, fst_mul_block, fst_mul_block, ← add_mul, inl_fst_add_inr_snd, one_mul, mul_one]
  · rw [mul_add, snd_mul_block, snd_mul_block, one_mul, zero_mul, add_zero, mul_one]

theorem fst_overlap :
    fst a (E+D) O * overlap a E D O = (fst a E O).block (fst a D O) := by
  rw [overlap, mul_copair, fst_mul_block, fst_mul_block, inl_mul, inr_mul]
  exact (block_eq ..).symm

end Mat

namespace RowModel
variable (F : RowModel a)

def overlap (X : F.Sub (E+O)) (Y : F.Sub (D+O)) : F.Sub (E+D+O) :=
  F.im (Mat.overlap a E D O) (F.sum X Y)

theorem pr_overlap (X : F.Sub (E+O)) (Y : F.Sub (D+O)) :
    F.pr (F.overlap X Y) = F.sum (F.pr X) (F.pr Y) := by
  unfold overlap pr
  rw [← F.im_mul, Mat.fst_overlap, F.im_block]

theorem map_overlap_pair (x : F.V (E+O)) (y : F.V (D+O)) :
    F.map (Mat.overlap a E D O) (F.pair x y) =
      F.pair (F.pair (F.fst x) (F.fst y)) (F.snd x + F.snd y) := by
  rw [Mat.overlap, F.copair_map, F.fst_pair, F.snd_pair, F.block_map, F.block_map,
    F.one_map, F.one_map, ← F.pair_add]
  rfl

theorem res_overlap (X : F.Sub (E+O)) (Y : F.Sub (D+O)) :
    F.res (F.overlap X Y) = F.res X ⊔ F.res Y := by
  ext z
  rw [AddSubgroup.mem_sup, F.mem_res, overlap, F.mem_im]
  constructor
  · rintro ⟨w,hw,e⟩
    obtain ⟨x,y,rfl⟩ := F.exists_pair w
    rw [F.pair_mem_sum] at hw
    rw [F.map_overlap_pair, F.pair_eq_pair] at e
    obtain ⟨hxy,rfl⟩ := e
    rw [← F.pair_zero_zero, F.pair_eq_pair] at hxy
    refine ⟨_, ?_, _, ?_, rfl⟩
    · rw [F.mem_res, ← hxy.1, F.pair_fst_snd]
      exact hw.1
    · rw [F.mem_res, ← hxy.2, F.pair_fst_snd]
      exact hw.2
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [F.mem_res] at hx hy
    refine ⟨_, (F.pair_mem_sum ..).mpr ⟨hx,hy⟩, ?_⟩
    simp [F.map_overlap_pair]

end RowModel

namespace Panel
variable (P : Panel a C) {R : Rack C}

theorem post_overlap_sum (x : P.T R (E+O)) (y : P.T R (D+O)) :
    P.post (Mat.overlap a E D O) (P.sum x y) = P.overlap x y :=
  P.post_copair_sum ..

theorem fst_overlap (x : P.T R (E+O)) (y : P.T R (D+O)) :
    P.post (Mat.fst a (E+D) O) (P.overlap x y) =
      P.sum (P.post (Mat.fst a E O) x) (P.post (Mat.fst a D O) y) := by
  rw [← P.post_overlap_sum, ← P.post_mul, Mat.fst_overlap, P.post_block_sum]

end Panel

section
variable [CharZero K] [a.Air] {R : Rack C}

theorem Paint.good_overlap {P : Panel a C} (N : Paint P) [N.Valid]
    (h : Row.Match a.U E O) (k : Row.Match a.U D O)
    {x : P.T R (E+O)} {y : P.T R (D+O)} (hx : N.Good x) (hy : N.Good y) :
    N.Good (P.overlap x y) :=
  N.good_post_sup (h.right.symm.trans (h.add k).right)
    (k.right.symm.trans (h.add k).right) _ _ _ (Mat.overlap_split a E D O) hx hy

end

/-! ## Split epimorphisms -/

variable {A B : Row I}

namespace Mat

structure Cover (m : Mat a B A) : Prop where
  frac : Row.Match a.U B A
  split : ∃ n : Mat a A B, m * n = 1

def Cover.sec {m : Mat a B A} (h : m.Cover) := h.split.choose

theorem Cover.section_eq {m : Mat a B A} (h : m.Cover) : m * h.sec = 1 :=
  h.split.choose_spec

theorem cover_one : (1 : Mat a A A).Cover := ⟨.refl _, 1, one_mul _⟩

theorem cover_hom (g : Change a A B) : g.hom.Cover :=
  ⟨g.matches.symm, g.inv, g.hom_inv⟩

theorem Cover.mul {m : Mat a D B} {n : Mat a B A} (h : m.Cover) (k : n.Cover) :
    (m * n).Cover := by
  refine ⟨h.frac.trans k.frac, k.sec * h.sec, ?_⟩
  rw [Mat.mul_assoc, ← Mat.mul_assoc n, k.section_eq, Mat.one_mul, h.section_eq]

theorem cover_fst (h : Row.Match a.U A B) : (fst a A B).Cover :=
  ⟨h.left, _, fst_mul_inl⟩

theorem Cover.block {m : Mat a D A} {n : Mat a E B} (hm : m.Cover) (hn : n.Cover)
    (h : Row.Match a.U A B) :
    (m.block n).Cover :=
  ⟨(hm.frac.add (hn.frac.trans h.symm)).trans h.left,
    hm.sec.block hn.sec, by
      rw [block_mul_block, hm.section_eq, hn.section_eq, block_one]⟩

theorem cover_overlap (h : Row.Match a.U E O) (k : Row.Match a.U D O) :
    (overlap a E D O).Cover := by
  refine ⟨?_, _, overlap_split ..⟩
  exact (h.add k).right.symm.trans ((h.right.symm.add k.right.symm).symm)

end Mat

/-! ## Interpretation on row algebra -/

theorem RowModel.pr_complete (F : RowModel a)
    {m : Mat a B A} (h : m.Cover) (Y : F.Sub B) (X : F.Sub A) :
    F.pr (F.act (.complete m h.sec) (F.sum Y X)) = F.im m X := by
  unfold pr act
  rw [← F.im_mul, Change.fst_mul_complete _ _ h.section_eq, F.im_copair]
  apply sup_eq_right.mpr
  apply F.im_le
  intro x _
  rw [F.zero_map]
  exact (F.im m X).zero_mem

namespace WOps

variable [CharZero K] [a.Air] {R : Rack C}
variable (W : WOps a C)

/-- Image by a split epimorphism, realized with dummy rows. -/
def push {m : Mat a B A} (h : m.Cover) (x : W R A) : W R B :=
  W.pr h.frac (W.act (.complete m h.sec) (W.sum h.frac 0 x))

def overlap (h : Row.Match a.U E O) (k : Row.Match a.U D O)
    (x : W R (E+O)) (y : W R (D+O)) : W R (E+D+O) :=
  W.push (Mat.cover_overlap h k) (W.sum (h.right.symm.trans k.right) x y)

namespace Realizer.Rel

variable {W} {M : W.Realizer R}

theorem push {m : Mat a B A} {x : W R A} {X} (hx : M.Rel x X) (h : m.Cover) :
    M.Rel (W.push h x) (M.F.im m X) := by
  rw [← M.F.pr_complete h (M.orig B)]
  exact (((M.rel_zero _).sum _ hx).act _).pr _

theorem overlap {x : W R (E+O)} {y : W R (D+O)} {X Y}
    (hx : M.Rel x X) (hy : M.Rel y Y) (h : Row.Match a.U E O) (k : Row.Match a.U D O) :
    M.Rel (W.overlap h k x y) (M.F.overlap X Y) :=
  (hx.sum _ hy).push _

end Realizer.Rel

variable [WAlgebra W]

theorem push_one (x : W R A) : W.push Mat.cover_one x = x := by
  let M := W.model R
  exact M.eq ((M.r x).push _) (M.r x) (M.F.im_one _)

theorem push_mul {m : Mat a D B} {n : Mat a B A} (h : m.Cover) (k : n.Cover) (x : W R A) :
    W.push (h.mul k) x = W.push h (W.push k x) := by
  let M := W.model R
  exact M.eq ((M.r x).push _) (((M.r x).push _).push _) (M.F.im_mul ..)

theorem push_hom (g : Change a A B) (x : W R A) :
    W.push (Mat.cover_hom g) x = W.act g x := by
  let M := W.model R
  exact M.eq ((M.r x).push _) ((M.r x).act _) rfl

theorem push_fst (h : Row.Match a.U A B) (x : W R (A+B)) :
    W.push (Mat.cover_fst h) x = W.pr h x := by
  let M := W.model R
  exact M.eq ((M.r x).push _) ((M.r x).pr _) rfl

theorem push_block {m : Mat a D A} {n : Mat a E B} (hm : m.Cover) (hn : n.Cover)
    (h : Row.Match a.U A B) (k : Row.Match a.U D E) (x : W R A) (y : W R B) :
    W.push (hm.block hn h) (W.sum h x y) = W.sum k (W.push hm x) (W.push hn y) := by
  let M := W.model R
  exact M.eq (((M.r x).sum _ (M.r y)).push _)
    (((M.r x).push _).sum _ ((M.r y).push _)) (M.F.im_block ..)

section
variable (h : Row.Match a.U E O) (k : Row.Match a.U D O)

theorem pr_overlap (x : W R (E+O)) (y : W R (D+O)) :
    W.pr (h.add k) (W.overlap h k x y) =
      W.sum (h.trans k.symm) (W.pr h x) (W.pr k y) := by
  let M := W.model R
  exact M.eq (((M.r x).overlap (M.r y) _ _).pr _)
    (((M.r x).pr _).sum _ ((M.r y).pr _)) (M.F.pr_overlap ..)

theorem res_overlap (x : W R (E+O)) (y : W R (D+O)) :
    W.res (h.add k) (W.overlap h k x y) =
      W.res h x ⊔ W.res k y := by
  let M := W.model R
  exact M.eq (((M.r x).overlap (M.r y) _ _).res _)
    (((M.r x).res _).sup ((M.r y).res _)) (M.F.res_overlap ..)

end

end WOps
end OAI.NumberTheory.BSD.C02
