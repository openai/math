module
public import OAI.NumberTheory.EllipticRank.Dense.Torsion
public import OAI.NumberTheory.EllipticRank.Down.Pencil

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense

lemma rank_pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) :
    (f.pair g).rank = f.rank + (g.image f.ker).dim := by
  have h := (f.pair g).dim_ker_add_range
  rw [show (f.pair g).ker = f.ker ⊓ g.ker by ext; simp] at h
  unfold Hom.rank
  linarith only [h, f.dim_ker_add_range, g.dim_inf_ker_add_image f.ker]

lemma range_copair (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) :
    (f.copair g).range = f.range ⊔ g.range := by
  ext
  simp only [Sub.mem_sup,Hom.mem_range]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩, by rw [Hom.copair_apply]⟩
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨x.pair y, by simp⟩

lemma rank_block (f : I → (X ⟶ₕ Y)) (lf : Legal f := by legal) :
    (Hom.block f).rank = Scale.sum (fun i => (f i).rank) := by
  unfold Hom.rank
  rw [Hom.range_block, Sub.dim_pi (fun i => (f i).range)]

lemma rank_pow (f : X ⟶ₕ Y) (I : NSA.Obj.{0}) [G.Small I] :
    (f.pow I).rank = G.res (hcard I) * f.rank := by
  rw [Hom.pow,rank_block (fun _ : I => f),Scale.sum_const]

lemma rank_kernel {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} (h : f.ker ≤ g.ker) : g.rank ≤ f.rank := by
  unfold Hom.rank
  linarith only [Sub.dim_mono h,g.dim_ker_add_range,f.dim_ker_add_range]

/-- Augment sample diagonal by a row of `v`. -/
def rows (p : I → (X ⟶ₕ Y)) (v : X ⟶ₕ Y) :
    X.pow I ⟶ₕ Y.pow I ×ₕ Y :=
  (Hom.block p).pair (Hom.copi (fun _ => v))

/-- Augment sample diagonal by a column of `v`. -/
def cols (p : J → (X ⟶ₕ Y)) (v : X ⟶ₕ Y) :
    (X.pow J ×ₕ X) ⟶ₕ Y.pow J :=
  (Hom.block p).copair (Hom.pi (fun _ => v))

/-- Rank gains from row and column augmentation together cost only one `v`-rank. -/
lemma split_capacity
    (p : I → (X ⟶ₕ Y)) (q : J → (X ⟶ₕ Y)) (v : X ⟶ₕ Y)
    (compat : ∀ i j, v.image (p i).ker ≤ (q j).range)
    (lp : Legal p := by legal) (lq : Legal q := by legal) :
    (rows p v).rank + (cols q v).rank ≤
      Scale.sum (fun i => (p i).rank) + Scale.sum (fun j => (q j).rank) + v.rank := by
  let W := (Hom.copi (fun _ : I => v)).image (Hom.block p).ker
  rw [rows,rank_pair,←rank_block p,←rank_block q,cols]
  let copy := Hom.pi (fun _ : J => Hom.id Y)

  have sub {Z : Y.Sub} (hz : ∀ i, v.image (p i).ker ≤ Z) : W ≤ Z := by
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
    rw [Hom.ker_block, Sub.mem_pi] at hx
    rw [Hom.copi_apply]
    exact Z.sum_mem fun i => hz i (Hom.mem_image.mpr ⟨_,hx i,rfl⟩)
  have h₁ : W ≤ v.range := sub fun i => v.image_mono le_top
  have h₂ : copy.image W ≤ (Hom.block q).range := by
    rw [Hom.range_block,Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
    rw [Sub.mem_pi]
    intro j
    simpa (disch := licit) [copy] using sub (fun i => compat i j) hx
  have h₃ : W.dim + (copy.image v.range).dim ≤ (copy.image W).dim + v.range.dim := by
    linarith only [copy.dim_inf_ker_add_image W,copy.dim_inf_ker_add_image v.range,
      Sub.dim_mono (inf_le_inf_right copy.ker h₁)]
  change _ + W.dim + _ ≤ _
  unfold Hom.rank
  rw [range_copair,
    show Hom.pi (fun _ : J => v) = copy.comp v by ext; simp (disch := licit) [copy],
    show (copy.comp v).range = copy.image v.range from Hom.image_comp ..]
  linarith only [h₃,(Hom.block q).range.dim_inf_add_sup (copy.image v.range),
    Sub.dim_mono (le_inf h₂ (copy.image_mono h₁))]

lemma row_affine (p q : I → (X ⟶ₕ Y)) (u v : X ⟶ₕ Y) (a : G.Integer)
    (lp : Legal p := by legal) (lq : Legal q := by legal) :
    rows (fun i => p i + a • q i) (u + a • v) = rows p u + a • rows q v := by
  refine Hom.pi_left_ext ?_
  intro i
  ext x : 1
  apply El.ext
  · simp (disch := licit) [rows]
  · simp (disch := licit) [rows]

lemma col_affine (p q : J → (X ⟶ₕ Y)) (u v : X ⟶ₕ Y) (a : G.Integer)
    (lp : Legal p := by legal) (lq : Legal q := by legal) :
    cols (fun i => p i + a • q i) (u + a • v) = cols p u + a • cols q v := by
  ext x j
  simp (disch := licit) [cols,smul_add]
  abel

/-- Pencil inequality. -/
lemma rank_affine [Flat Y] [Nonempty I] (A B : X ⟶ₕ Y) (t : I → G.Integer)
    (p : I → (X ⟶ₕ Y)) (hp : ∀ i, p i = A + t i • B) (ht : Function.Injective t)
    (lp : Legal p := by legal) :
    (G.res (hcard I)-1) * A.rank ≤ Scale.sum (fun i => (p i).rank) ∧
    (G.res (hcard I)-1) * B.rank ≤ Scale.sum (fun i => (p i).rank) := by
  let T i := Hom.scalar Y (t i)
  have h₀ : ∀ i W, (T i).image W ≤ W := fun i W =>
    Hom.image_le_iff.mpr fun _ => smul_mem _

  have h₁ : ∀ i j, i ≠ j → (T i - T j).Injective := by
    intro i j h
    unfold T
    rw [← Hom.scalar_sub]
    exact Flat.inj (sub_ne_zero.mpr (ht.ne h))
  have he : ∀ i, p i = A + (T i).comp B := hp
  constructor
  · have h := Pencil.eval ⊤ ⊥ A B T h₀ h₁ p he 0 0 (by
      intro s _ W
      refine le_of_eq (Sub.leak_eq_zero.mpr ?_)
      rw [Hom.image_le_iff]; intro; simp)
    simpa [Hom.rank,show Hom.comp (0 : Y ⟶ₕ Y) B = 0 by ext; simp] using h
  · have h := Pencil.leading ⊤ ⊥ B p (Pencil.diff_affine _ _ _ _ _ _ he h₀ h₁)
    simpa [Hom.rank] using h

/-- Split capacity for a pencil: if ranks of sample values and leading coefficient are
bounded, bound on sum of augmented ranks. -/
lemma split_affine [Flat Y] (u v : X ⟶ₕ Y) (r : I → G.Integer) (c : J → G.Integer)
    (disj : ∀ i j, r i ≠ c j) (z : G.R)
    (a : ∀ i, (u + r i • v).rank ≤ z)
    (b : ∀ j, (u + c j • v).rank ≤ z) (d : v.rank ≤ z)
    (lr : Legal r := by legal) (lc : Legal c := by legal) :
    (rows (fun i => u + r i • v) v).rank + (cols (fun j => u + c j • v) v).rank ≤
      (G.res (hcard I) + G.res (hcard J) + 1) * z := by
  refine (split_capacity _ _ v ?_).trans ?_
  · intro i j
    rw [Hom.image_le_iff]
    intro x hx
    apply Flat.unsmul_mem (sub_ne_zero.mpr (disj i j).symm)
    refine Hom.mem_range.mpr ⟨x,?_⟩
    have h := Hom.mem_ker.mp hx
    simp [sub_smul] at h ⊢
    rw [eq_neg_of_add_eq_zero_left h]
    abel
  · rw [add_mul,add_mul,one_mul,← Scale.sum_const,← Scale.sum_const]
    exact add_le_add (add_le_add
      (Scale.sum_mono (by legal) (by legal) a)
      (Scale.sum_mono (by legal) (by legal) b)) d

lemma shuffle (a b : G.Integer) (u p v q : X ⟶ₕ Y) :
    u + a • p + b • (v + a • q) = u + b • v + a • (p + b • q) := by
  rw [smul_add,smul_add,smul_comm b]
  abel

/-- Compression: bounding all point samples bounds row capacity of the first
pencil PLUS column capacity of the second pencil. -/
lemma compress {K : NSA.Obj.{0}} [G.Small K] [Nonempty K] [Flat Y]
    (u v p q : X ⟶ₕ Y) (r : I → G.Integer) (c : J → G.Integer)
    (disj : ∀ i j, r i ≠ c j) (t : K → G.Integer) (ht : Function.Injective t)
    (z : G.R)
    (a : ∀ k i, (u + t k • p + r i • (v + t k • q)).rank ≤ z)
    (b : ∀ k j, (u + t k • p + c j • (v + t k • q)).rank ≤ z)
    (d : ∀ k, (v + t k • q).rank ≤ z)
    (lr : Legal r := by legal) (lc : Legal c := by legal) (lt : Legal t := by legal) :
    (G.res (hcard K)-1) *
      ((rows (fun i => u + r i • v) v).rank + (cols (fun j => p + c j • q) q).rank) ≤
      G.res (hcard K) * ((G.res (hcard I) + G.res (hcard J) + 1) * z) := by
  let row (u v : X ⟶ₕ Y) := rows (fun i => u + r i • v) v
  let col (u v : X ⟶ₕ Y) := cols (fun j => u + c j • v) v

  have : Flat (Y.pow I ×ₕ Y) := Flat.instProd
  have hr := (rank_affine (row u v) (row p q) t _ (fun _ => rfl) ht).1
  have hc := (rank_affine (col u v) (col p q) t _ (fun _ => rfl) ht).2
  rw [mul_add]
  refine (add_le_add hr hc).trans ?_
  rw [←Scale.sum_const,←Scale.sum_add]
  · refine Scale.sum_mono (by legal) (by legal) fun k => ?_
    dsimp [row,col]
    rw [← row_affine (fun i => u + r i • v) (fun i => p + r i • q),
        ← col_affine (fun j => u + c j • v) (fun j => p + c j • q)]
    have h := split_affine (u + t k • p) (v + t k • q) r c disj z
      (a k) (b k) (d k)
    simp only [shuffle (t k) _ u p v q] at h
    exact h
  all_goals legal

end Dense
end OAI.NumberTheory.RankCircuits.HX
