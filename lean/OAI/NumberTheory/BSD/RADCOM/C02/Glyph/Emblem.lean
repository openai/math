module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Flatten
import Mathlib.RingTheory.Flat.Basic

/-! # Special codes and literal ranks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology

open scoped Classical
variable {X Y Z T : Mold} {n m k : ℕ} {W : Coh} {F : NF}

namespace Glyph

lemma rank_base {K L : Type*} [Field K] [Field L] [Algebra K L]
    {i j : Type*} [Fintype i] [Fintype j] (A : Matrix i j K) :
    (A.map (algebraMap K L)).rank = A.rank := by
  let b := Pi.basisFun K i
  let c := Pi.basisFun K j
  obtain ⟨f,rfl⟩ := (LinearMap.toMatrix c b).surjective A
  rw [← LinearMap.toMatrix_baseChange,
    Matrix.rank_eq_finrank_range_toLin _ (Algebra.TensorProduct.basis L b)
      (Algebra.TensorProduct.basis L c),
    Matrix.rank_eq_finrank_range_toLin _ b c,
    Matrix.toLin_toMatrix, Matrix.toLin_toMatrix]
  have h : (f.baseChange L).range = f.range.baseChange L := by
    have e : f.baseChange L =
        (f.range.subtype.baseChange L) ∘ₗ (f.rangeRestrict.baseChange L) :=
      LinearMap.baseChange_comp f.rangeRestrict f.range.subtype
    rw [e, LinearMap.range_comp, LinearMap.range_eq_top.mpr
      (LinearMap.baseChange_surjective L f.surjective_rangeRestrict),
      Submodule.map_top]
    rfl
  rw [h, ← (Submodule.toBaseChange.toLinearEquiv L f.range).finrank_eq, Module.finrank_baseChange]

abbrev mask (X Y : Mold) : lane (X+Y) → Bool := Sum.isLeft

structure Emblem (a : Form X n) (b : Form Y n) (A : X.Mat Y) (c : Code F (lane (X+Y)) n) :
    Prop where
  src : c.src = mask X Y
  rep (i j) : Represents c (Sum.inr i) (Sum.inl j) (tile a b A i j)
  ore (i j) : Ore F (tile a b A i j)

variable {A : X.Mat Y}
open Budget

lemma emblem_fee (a : Form X n) (b : Form Y n) (p : A.Prim F)
    {h g : ℝ} (paid : Pays (h • Bill.atRP none) (entries A)) (l : h < g) (ng : 0 ≤ g) :
    ∃ c, Emblem (F := F) a b A c ∧ c.fee = g := by
  let M : lane (X+Y) → lane (X+Y) → Bar n :=
    Sum.elim (fun _ _ => 0) (fun i => Sum.elim (tile a b A i) (fun _ => 0))
  have t i j : Ore F (M i j) ∧ PaysFee (M i j) h := by
    rcases i with i|i
    · exact ⟨Ore.zero,PaysFee.zero h⟩
    rcases j with j|j
    · exact ⟨tile_ore a b p i j, tile_fee a b paid i j⟩
    · exact ⟨Ore.zero,PaysFee.zero h⟩
  obtain ⟨c,s,e,r⟩ := lift_fee (mask X Y) M (fun i j => (t i j).1) (fun i j => (t i j).2) l ng
  exact ⟨c, ⟨s, fun _ _ => r _ _ rfl rfl, tile_ore a b p⟩, e⟩

lemma emblem (a : Form X n) (b : Form Y n) (p : A.Prim F) :
    ∃ c, Emblem (F := F) a b A c := by
  obtain ⟨h,paid⟩ := p.paid
  obtain ⟨g,g'⟩ := exists_gt (max h 0)
  obtain ⟨hg,z⟩ := max_lt_iff.mp g'
  obtain ⟨c,t,_⟩ := emblem_fee a b p paid hg z.le
  exact ⟨c,t⟩

abbrev blank (F : NF) (X Y : Mold) (n) := axes F _ n (mask X Y)

lemma emblem_blank (a : Form X n) (b : Form Y n) :
    Emblem a b 0 (blank F X Y n) :=
  ⟨rfl, fun _ _ => represents_axes .., fun _ _ => Ore.zero⟩

variable {a : Form X n} {b : Form Y n} {c : Code F (lane (X+Y)) n}

lemma Emblem.card (h : Emblem a b A c) :
    Fintype.card (Src c) = Fintype.card (lane X) := by
  let f : lane X → Src c := fun j => ⟨Sum.inl j, by rw [h.src]; rfl⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_,?_⟩).symm
  · exact fun _ _ e => Sum.inl.inj (congrArg Subtype.val e)
  · rintro ⟨i|j,hs⟩
    · exact ⟨_,rfl⟩
    · rw [h.src] at hs; cases hs

def image (c : Code F (lane (X+Y)) n) (D) :
    Matrix (Ix (lane Y) n D) (Ix (lane X) n D) F :=
  Matrix.of fun i j => brick c D (Sum.inr i.1) (Sum.inl j.1) i.2 j.2

lemma Emblem.image_eq (h : Emblem a b A c) :
    ∀ᶠ D in divFilter, (image c D).map (ι F) = (A D).submatrix (b.coord D) (a.coord D) := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h.rep i)] with D e
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (e i j) x) y

variable {D : ℕ}

private def launch (X Y : Mold) (n D : ℕ) (F : NF) :
    (Ix (lane X) n D → F) →ₗ[F] Ix (lane (X+Y)) n D → F where
  toFun x := Function.uncurry (Sum.elim (Function.curry x) 0)
  map_add' := by
    intro x y
    funext ⟨i,r⟩
    cases i
    · rfl
    · exact (zero_add _).symm
  map_smul' := by
    intro c x
    funext ⟨i,r⟩
    cases i
    · rfl
    · exact (mul_zero c).symm

private lemma span :
    (blank F X Y n).literal D = LinearMap.range (launch X Y n D F) := by
  ext y
  rw [literal_solution, axes_solution]
  constructor
  · intro h
    refine ⟨fun p => y (Sum.inl p.1,p.2), ?_⟩
    funext ⟨i,r⟩
    rcases i with i|i
    · rfl
    · exact (congrFun (h (Sum.inr i) rfl) r).symm
  · rintro ⟨x,rfl⟩ (i|i) hi
    · cases hi
    · rfl

private lemma pre (s : c.src = mask X Y) :
    (c.literal D).comap (launch X Y n D F) = LinearMap.ker (image c D).mulVecLin := by
  ext x
  let y := Function.curry (launch X Y n D F x)
  have step i r :
      (∑ j, (brick c D (Sum.inr i) j).mulVec (y j)) r =
        (image c D).mulVec x (i,r) := by
    have z (t : lane (X+Y) → Vec n D F) (ht : ∀ k, t (Sum.inr k) = 0) :
        (∑ j, t j) = ∑ j : lane X, t (Sum.inl j) := by
      change (∑ j : lane X ⊕ lane Y, t j) = _
      rw [Fintype.sum_sum_type]
      simp [ht]
    rw [z, Finset.sum_apply]
    · unfold Matrix.mulVec dotProduct
      rw [Fintype.sum_prod_type]
      rfl
    · intro k
      rw [show y (Sum.inr k) = 0 from rfl, Matrix.mulVec_zero]
  rw [Submodule.mem_comap, literal_solution]
  change Solution c y ↔ (image c D).mulVec x = 0
  constructor
  · intro h
    funext ⟨i,r⟩
    rw [← step, ← h _ (by rw [s]; rfl)]
    rfl
  · rintro h (i|i) hi
    · rw [s] at hi; cases hi
    funext r
    rw [step, h]; rfl

lemma Emblem.limit (S : Stencil W F) (h : Emblem a b A c) :
    Tendsto A.rate S.U
      (𝓝 (Fintype.card (lane X) - len (S.cut c ⊓ S.cut (blank F X Y n)))) := by
  refine (tendsto_const_nhds.sub (S.link c _)).congr' ?_
  apply Eventually.filter_mono S.fine
  filter_upwards [divFilter.eventually_pos,h.image_eq] with D d e
  have eq : (A D).rank + Module.finrank F ↥(c.literal D ⊓ (blank F X Y n).literal D)
      = Fintype.card (lane X) * (D^2)^n := by
    have inj : Function.Injective (launch X Y n D F) :=
      fun _ _ E => funext fun p => congrFun E (Sum.inl p.1,p.2)
    have R : (A D).rank = (image c D).rank := by
      rw [← Matrix.rank_submatrix (A D) (b.coord D) (a.coord D), ← e, rank_base]
    rw [inf_comm, span, ← Submodule.map_comap_eq, pre h.src,
      ← (Submodule.equivMapOfInjective _ inj _).finrank_eq,
      R, Matrix.rank, LinearMap.finrank_range_add_finrank_ker]
    simp [Ix, card_word]
  rw [Mold.Mat.rate, a.grade, dsq, sub_eq_iff_eq_add, ← add_div,
    eq_div_iff (by positivity)]
  exact_mod_cast eq.symm

lemma Emblem.close (h : Emblem a b A c)
    {r : RP} {v : Abs r} {s t : ℝ}
    (low : Low v (-t) (entries A)) (l : s < t) :
    Code.Close (fun x : F => v.abs x) s c (blank F X Y n) := by
  refine ⟨h.src,?_⟩
  filter_upwards [low _ (sub_pos.mpr l), h.image_eq] with D d e
  rw [show -t + (t - s) = -s by ring] at d
  rintro ⟨i,u⟩ ⟨j,w⟩
  rw [show (blank F X Y n).mat D (i,u) (j,w) = 0 by rfl, sub_zero]
  by_cases z : c.mat D (i,u) (j,w) = 0
  · simp [z,Real.exp_nonneg]
  apply d
  obtain ⟨hi,hj⟩ := c.support D _ _ z
  rw [h.src] at hi hj
  rcases i with i|i
  · cases hi
  rcases j with j|j
  · change ((image c D).map (ι F)) (i,u) (j,w) ∈ _
    rw [e]
    exact entry_mem A _ _
  · cases hj

end Glyph
end OAI.NumberTheory.BSD.RADCOM.Graph
