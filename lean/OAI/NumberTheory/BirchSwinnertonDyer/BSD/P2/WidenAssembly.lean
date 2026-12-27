module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Small
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestThin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

@[expose] public section
noncomputable section

/-!
# Shadow: Shadow masks: the pointwise estimate

Compute on a horizontal slot. For a seam covering each cell and
its vertical shadow, the sum of the cell-wise shadow projections
acts as identity on the image from the seam decrease.

For two disjoint shadows on each cell we can use the two projections
F,G with F+G−1 landing in the simultaneous decrease. This gives the
three length estimates we'll use to identify the image square.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

-- uniform hypotheses throughout

namespace GreenDiagram

variable {C : Type*} [Category* C] [Abelian C]

lemma sub_image
    [Length C] {X Y : C}
    {f g : X ⟶ Y} {S : Subobject Y}
    (a : imageSubobject f ≤ S) (b : imageSubobject g ≤ S) :
    imageSubobject (f - g) ≤ S := by
  rw [← Subobject.kernel_proj S, Subobject.image_le_kernel_iff] at a b ⊢
  simp [a,b]

lemma sum_image
    [Length C] {X Y : C}
    {N : Type*} {f : N → (X ⟶ Y)} {s : Finset N} {S : Subobject Y}
    (a : ∀ n ∈ s, imageSubobject (f n) ≤ S) :
    imageSubobject (∑ n ∈ s, f n) ≤ S := by
  rw [← Subobject.kernel_proj S] at a ⊢
  simp only [Subobject.image_le_kernel_iff] at a ⊢
  rw [sum_comp]
  exact Finset.sum_eq_zero a

open Twist WidthVol

variable [Length C]
variable {I P S : Type*} [Finite I]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Nulls S] [Mass S ℝ]
variable {D E : Twist I P S} {i j : I} {p q : Cut P}

lemma FilterMask.image
    [LatticeApart P] [PoleSite P] {V : GreenDiagram I P S C} {b : ℝ} (m : V.Measured b)
    {d : D.Green} {c : Completes p q (D.width i)}
    {f : V.sec d ⟶ V.sec d} (hf : FilterMask d c f) :
    imageSubobject f ≤ V.fil d (D - unary i p.val) := by
  obtain ⟨_,rfl⟩ := hf.range m.binary
  rw [V.fil_eq d (c.green d) (sub_le_self _ (unary_nonneg _ p.2))]
  exact imageSubobject_comp_le _ _

lemma fil_anti
    [LatticeApart P] [PoleSite P] {V : GreenDiagram I P S C}
    (d : D.Green) (l : p.val ≤ q.val) (w : mass q.val ≤ D.width i) :
    V.fil d (D - unary i q.val) ≤ V.fil d (D - unary i p.val) :=
  V.fil_le d (d.sub_unary _ _ ((mass.monotone' l).trans w))
    (sub_le_sub_left (unary_mono i l) _) (sub_le_self _ (unary_nonneg _ p.2))

section
variable [LatticeApart P] [PoleSite P]
variable {V : GreenDiagram I P S C} {b : ℝ}
variable {N : Type*} [Fintype N]

structure CellMasks {d : D.Green} (i : I) (p : Cut P) (c : N → Cut P)
    (h : N → (V.sec d ⟶ V.sec d)) : Prop extends Cells c p where
  fits : mass p.val ≤ D.width i
  mask (n : N) : ∃ q : Cut P, ∃ k : Completes q (c n) (D.width i),
    FilterMask d k (h n) ∧ (∀ t, t ≠ n → c t ≤ q)

def Wing {d : D.Green} (j : I) (v : N → (V.sec d ⟶ V.sec d))
    (q q' : N → Cut P) : Prop :=
  ∀ n, ∃ r : Cut P, ∃ k : Completes (q n) r (D.width j),
    FilterMask d k (v n) ∧ q' n ≤ r

end

lemma CellMasks.kernel
    [LatticeApart P] [PoleSite P] {V : GreenDiagram I P S C}
    {N : Type*} [Fintype N] {d : D.Green} {c : N → Cut P} {h : N → (V.sec d ⟶ V.sec d)}
    (M : CellMasks i p c h)
    (n : N) : V.fil d (D - unary i (c n).val) ≤ kernelSubobject (h n) := by
  obtain ⟨_,k,f,_⟩ := M.mask n
  rw [V.fil_eq d (k.symm.green d) (sub_le_self _ (unary_nonneg _ (c n).2))]
  exact Subobject.image_le_kernel_iff.mpr f.kill

lemma Wing.horizontal
    [LatticeApart P] [PoleSite P] {V : GreenDiagram I P S C} {b : ℝ}
    {N : Type*} [Fintype N] {d : D.Green} {c q q' : N → Cut P} {h v : N → (V.sec d ⟶ V.sec d)}
    (M : CellMasks i p c h) (m : V.Measured b) (ij : i ≠ j) (w : Wing j v q q')
    (n : N) :
    V.fil d (D - unary i (c n).val) ≤ kernelSubobject (v n ≫ h n) := by
  obtain ⟨_,k,f,_⟩ := w n
  obtain ⟨_,a,g,_⟩ := M.mask n
  have e := a.symm.green d
  have k' := k.congr (y := (D - unary i (c n).val).width j) (by simp [ij.symm])
  have l := sub_le_self D (unary_nonneg i (c n).2)
  rw [V.fil_eq d e l, Subobject.image_le_kernel_iff,
    ← (Binary.filterMask m.binary e k').natural_assoc m.binary f l]
  rw [show V.inc _ _ _ ≫ h n = 0 from g.kill, comp_zero]

variable [LatticeApart P] [PoleSite P]
variable {V : GreenDiagram I P S C} {b : ℝ}

section
variable (m : V.Measured b)
include m

lemma FilterMask.image_le {d : D.Green} {c : Completes p q (D.width i)}
    {f : V.sec d ⟶ V.sec d} (hf : FilterMask d c f) {r : Cut P} (l : r ≤ p) :
    imageSubobject f ≤ V.fil d (D - unary i r.val) :=
  (hf.image m).trans (fil_anti d l c.le)
end

variable {N : Type*}

lemma Wing.mixed
    [Fintype N] {d : D.Green} {q q' : N → Cut P} {v v' : N → (V.sec d ⟶ V.sec d)}
    (w : Wing j v q q')
    (w' : Wing j v' q' q) (m : V.Measured b) (n : N) :
    mass (q n + q' n).val ≤ D.width j ∧
    imageSubobject (v n + v' n - 𝟙 _) ≤ V.fil d (D - unary j (q n + q' n).val) := by
  obtain ⟨r,k,f,l⟩ := w n
  obtain ⟨r',k',f',l'⟩ := w' n
  have le : mass (q n + q' n).val ≤ D.width j := by
    rw [Nonneg.coe_add,map_add]
    exact (add_le_add le_rfl (mass.monotone' (show (q' n).val ≤ r.val from l))).trans k.total.le
  have o : apart (q n).val (q' n).val := Apart.symm (apart_le k.symm.apart l)
  constructor
  · exact le
  rw [← (m.crt d d le_rfl o le).1]
  apply le_inf
  · rw [show v n + v' n - 𝟙 _ = v n - (𝟙 _ - v' n) by abel]
    exact sub_image (f.image m) (f'.symm.image_le m l')
  · rw [show v n + v' n - 𝟙 _ = v' n - (𝟙 _ - v n) by abel]
    exact sub_image (f'.image m) (f.symm.image_le m l)

variable [Fintype N]

namespace CellMasks
variable {d : D.Green} {c : N → Cut P} {h : N → (V.sec d ⟶ V.sec d)}
variable (M : CellMasks i p c h) (m : V.Measured b)
include M m

lemma total_image :
    imageSubobject (𝟙 _ - ∑ n, h n) ≤ V.fil d (D - unary i p.val) := by
  classical
  apply M.toCells.fold (Q := fun p => imageSubobject (𝟙 _ - ∑ n, h n) ≤ V.fil d (D - unary i p.val))
  · intro a b l o x y
    rw [← (m.crt d d le_rfl o ((mass.monotone' (show (a+b).val ≤ p.val from l)).trans M.fits)).1]
    exact le_inf x y
  · simp
  · intro n
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), ← sub_sub]
    obtain ⟨_,_,f,_⟩ := M.mask n
    refine sub_image (f.symm.image m) (sum_image ?_)
    intro t ht
    obtain ⟨_,_,g,k⟩ := M.mask t
    exact g.image_le m (k n (Finset.mem_erase.mp ht).1.symm)

lemma total {X : C} (π : V.sec d ⟶ X)
    (e : V.inU d i p (d.sub_unary _ _ M.fits) ≫ π = 0) :
    (∑ n, h n) ≫ π = π := by
  have y := M.total_image m
  rw [V.fil_eq d (d.sub_unary _ _ M.fits) (sub_le_self _ (unary_nonneg _ p.2))] at y
  have z := Subobject.image_le_kernel_iff.mp (y.trans (Subobject.image_le_kernel_iff.mpr e))
  rw [sub_comp, id_comp, sub_eq_zero] at z
  exact z.symm

/-- Rank cost for a vertical decrease of mass at least s.
Used with three different systems of vertical masks. -/
lemma cost (ij : i ≠ j) (v : N → (V.sec d ⟶ V.sec d)) (s : ℝ)
    (range : ∀ n, ∃ r : Cut P, s ≤ mass r.val ∧ mass r.val ≤ D.width j ∧
      imageSubobject (v n) ≤ V.fil d (D - unary j r.val)) :
    rk (∑ n, v n ≫ h n) ≤
      mass p.val * ((D.width j - s) * spect b D.width i j) := by
  apply le_trans (rk_sum_le ..)
  rw [← M.toCells.mass_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  obtain ⟨r,lo,hi,e⟩ := range n
  rw [rk_comp_eq_dirDist]
  apply le_trans (dirDist_mono e (M.kernel n))
  have s0 := M.mask n
  obtain ⟨_,k,_⟩ := s0
  have seq : spect b (D - unary j r.val).width i j = spect b D.width i j :=
    spect_congr b (fun l _ hl => by simp [hl])
  rw [m.cross_gap d d (d.sub_unary _ _ hi) le_rfl
      (sub_le_self _ (unary_nonneg _ r.2)) (by simp [ij]) _ k.symm.le,
    two_axis b ij, seq]
  apply mul_le_mul_of_nonneg_left _ (map_nonneg _ (c n).2)
  apply mul_le_mul_of_nonneg_right _ (spect_nonneg m.pos.le d.nn _ _)
  simpa using sub_le_sub_left lo (D.width j)

end CellMasks

namespace Wing

variable {d : D.Green} {c q q' : N → Cut P} {h v v' : N → (V.sec d ⟶ V.sec d)}
variable (M : CellMasks i p c h) (m : V.Measured b) (ij : i ≠ j) (w : Wing j v q q')
include w M m ij

lemma covers (s : Cut (Twist I P S))
    (k : ∀ n, V.Incidence (unaryCut i (c n)) (unaryCut j (q n)) s D)
    (ds : (D - s.val).Green) :
    V.lower d s ds ≫ (∑ n, v n ≫ h n) = V.lower d s ds ≫ (∑ n, h n) := by
  rw [comp_sum, comp_sum]
  apply Finset.sum_congr rfl
  intro n _
  obtain ⟨_,a,f,_⟩ := w n
  obtain ⟨_,b,g,_⟩ := M.mask n
  rw [← sub_eq_zero, ← comp_sub, ← Subobject.image_le_kernel_iff]
  apply (k n d (b.symm.green d) (a.green d) ds).trans
  apply sup_le
  · have l := w.horizontal M m ij n
    rw [V.fil_eq d (b.symm.green d) (sub_le_self _ (unary_nonneg _ (c n).2)),
      Subobject.image_le_kernel_iff] at l
    rw [Subobject.image_le_kernel_iff, comp_sub, sub_eq_zero]
    exact l.trans g.kill.symm
  · rw [Subobject.image_le_kernel_iff, comp_sub, sub_eq_zero]
    exact f.fix_assoc _

lemma desc (dp : (D - unary i p.val).Green) :
    V.inU d i p dp ≫ (∑ n, v n ≫ h n) = 0 := by
  rw [comp_sum]
  apply Finset.sum_eq_zero
  intro n _
  have t : V.fil d (D - unary i p.val) ≤ V.fil d (D - unary i (c n).val) :=
    fil_anti d (M.toCells.le n) M.fits
  rw [V.fil_eq d dp (sub_le_self _ (unary_nonneg _ p.2))] at t
  exact Subobject.image_le_kernel_iff.mp (t.trans (w.horizontal M m ij n))

end Wing

section

variable (X : V.Slice i p D)

structure TwinReport (b ε : ℝ) (j : I) (s t : Cut (Twist I P S))
    (f g : X.ob ⟶ X.ob) : Prop where
  first (ds : (D - s.val).Green) :
    V.lower X.d s ds ≫ X.π ≫ f = V.lower X.d s ds ≫ X.π
  second (dt : (D - t.val).Green) :
    V.lower X.d t dt ≫ X.π ≫ g = V.lower X.d t dt ≫ X.π
  left : rk f ≤ mass p.val * ((D.width j - (s.val.width j - ε)) * spect b D.width i j)
  right : rk g ≤ mass p.val * ((D.width j - (t.val.width j - ε)) * spect b D.width i j)
  mixed : rk (f + g - 𝟙 _) ≤
    mass p.val * ((D.width j - ((s+t).val.width j - 2 * ε)) * spect b D.width i j)

variable {c q q' : N → Cut P} {h v v' : N → (V.sec X.d ⟶ V.sec X.d)}

lemma twin_estimate {ε : ℝ} (m : V.Measured b) (ij : i ≠ j) (s t : Cut (Twist I P S))
    (M : CellMasks i p c h) (L : Wing j v q q') (R : Wing j v' q' q)
    (k : ∀ n, V.Incidence (unaryCut i (c n)) (unaryCut j (q n)) s D)
    (k' : ∀ n, V.Incidence (unaryCut i (c n)) (unaryCut j (q' n)) t D)
    (a : ∀ n, s.val.width j - ε ≤ mass (q n).val)
    (a' : ∀ n, t.val.width j - ε ≤ mass (q' n).val)
    (σ : X.ob ⟶ V.sec X.d) (e : σ ≫ X.π = 𝟙 _) :
    TwinReport X b ε j s t
      (σ ≫ (∑ n, v n ≫ h n) ≫ X.π) (σ ≫ (∑ n, v' n ≫ h n) ≫ X.π) := by
  have dsc {α : V.sec X.d ⟶ V.sec X.d} (h : V.inU X.d i p X.dp ≫ α = 0) :
      X.π ≫ σ ≫ α = α := by
    obtain ⟨_,rfl⟩ := X.ses.desc _ h
    rw [← assoc σ, e, id_comp]
  have y := M.total m X.π X.zero
  have cost (α : V.sec X.d ⟶ V.sec X.d) : rk (σ ≫ α ≫ X.π) ≤ rk α :=
    (rk_comp_le_right ..).trans (rk_comp_le_left ..)
  constructor
  · intro ds
    rw [reassoc_of% dsc (L.desc M m ij X.dp),
      reassoc_of% L.covers M m ij s k ds, y]
  · intro dt
    rw [reassoc_of% dsc (R.desc M m ij X.dp),
      reassoc_of% R.covers M m ij t k' dt, y]
  · apply (cost _).trans
    apply M.cost m ij
    intro n
    obtain ⟨_,w,f,_⟩ := L n
    exact ⟨_, a n, w.le, f.image m⟩
  · apply (cost _).trans
    apply M.cost m ij
    intro n
    obtain ⟨_,w,f,_⟩ := R n
    exact ⟨_, a' n, w.le, f.image m⟩
  · have e' : σ ≫ (∑ n, h n) ≫ X.π = 𝟙 _ := by rw [y, e]
    have x : (∑ n, v n ≫ h n) + (∑ n, v' n ≫ h n) - (∑ n, h n) =
        ∑ n, (v n + v' n - 𝟙 _) ≫ h n := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← e', ← comp_add, ← add_comp, ← comp_sub, ← sub_comp, x]
    apply (cost _).trans
    apply M.cost m ij (fun n => v n + v' n - 𝟙 _)
    intro n
    refine ⟨_, ?_, L.mixed R m n⟩
    simp only [Nonneg.coe_add, width_add, Pi.add_apply, map_add]
    linarith only [a n, a' n]

end
end GreenDiagram
end BSD.P2

/-!
# Assembly: Controlled assembly of shadow masks
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open Twist GreenDiagram

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]

variable [Mass P ℝ] [Apart P]

namespace Port

section
variable [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}
variable (w : Port S I ι) {i j : I} {D : w.twists}

def HasTwin (i j : I) (s t : Cut w.twists) (ε : ι → ℝ) (p : Cut w.poles) : Prop :=
  ∀ D (X : w.green.Slice i p D), (s + t).val.width j ≤ D.width j →
    ∃ f g : X.ob ⟶ X.ob, ∀ x a,
      TwinReport (w.senseSlice x a X) (mass r) (ε x) j (evalDrop s x) (evalDrop t x)
        ((w.sense x a).map f) ((w.sense x a).map g)

abbrev fan (N : ι → Type) : Port S I (Σ x, N x) := w.reindex Sigma.fst

variable {N : ι → Type} [∀ x, Fintype (N x)]

structure Grid (c : Cut (w.fan N).poles) (p : Cut w.poles) : Prop where
  cells (x : ι) : Cells (fun z => evalCut c ⟨x,z⟩) (evalCut p x)

structure Shadow (i j : I) (c q : Cut (w.fan N).poles)
    (s : Cut w.twists) (ε : ι → ℝ) : Prop where
  le (xz : Σ x, N x) :
    mass (q.val xz) ≤ (s.val.width j) xz.1
  ge (xz : Σ x, N x) :
    (s.val.width j) xz.1 - ε xz.1 ≤ mass (q.val xz)
  incidence (xz : Σ x, N x) (a : J) :
    ∀ D, (S.view (w.k xz.1) a).Incidence (unaryCut i (evalCut c xz))
      (unaryCut j (evalCut q xz)) (evalDrop s xz.1) D

abbrev Endos (N : ι → Type) (U : w.Cat) :=
  let Y := (w.lift (fun xz : Σ x, N x => xz.1)).obj U
  Y ⟶ Y

abbrev read {U : w.Cat} (f : w.Endos N U) (x : ι) (a : J) (z : N x) :
    (w.sense x a).obj U ⟶ (w.sense x a).obj U :=
  ((w.fan N).sense ⟨x,z⟩ a).map f

abbrev wt (w : Port S I ι) (N : ι → Type) (D : w.twists) : (w.fan N).twists :=
  D.reindex _ (w.lift_lin Sigma.fst)
end

lemma cross_sum
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I]
    {S : Seed L M hr C}
    (w : Port S I ι) {N : ι → Type} [∀ x, Fintype (N x)]
    {U : w.Cat} (card : Bound.ExpLin w.u (fun x => Fintype.card (N x)))
    (v h : w.Endos N U) :
    ∃ f : U ⟶ U, ∀ x a, (w.sense x a).map f = ∑ z, w.read v x a z ≫ w.read h x a z := by
  classical
  have batch : w.b.Batch N := w.b.scaledModerate_of_expLin card
  refine ⟨(VP.adj batch).sum (v ≫ h), fun x a => ?_⟩
  change (S.F.eval a).map (((VP.adj batch).sum (v ≫ h) : U ⟶ U).raw x) = _
  rw [VP.adj_sum_raw, Functor.map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [VP.Hom.raw_comp, Functor.map_comp]
  rfl

variable [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}
variable (w : Port S I ι) {i j : I} {D : w.twists}
variable {N : ι → Type}

lemma wt_apply
    [∀ x, Fintype (N x)]
    (xz : Σ x, N x) (j : I) :
    ((w.wt N D).width j) xz = (D.width j) xz.1 := by simp [wt]

/-- A joint family of masks. -/
lemma joint
    [∀ x, Fintype (N x)] (d : D.Green)
    (p q : Cut (w.fan N).poles)
    (k : Completes p q ((w.wt N D).width i)) :
    ∃ f : w.Endos N (w.green.sec d),
      ∀ (x : ι) (a : J) (z : N x),
        ∃ k' : Completes (evalCut p ⟨x,z⟩) (evalCut q ⟨x,z⟩) ((D.eval x).width i),
          FilterMask (V := S.view (w.k x) a) (d.eval x) k' (w.read f x a z) := by
  let d₀ : (w.wt N D).Green := d.reindex _ _
  exact ⟨Binary.mask (w.fan N).binary d₀ k, fun x a z =>
    ⟨_, (w.fan N).sense_mask ⟨x,z⟩ a d₀ k _ (Binary.filterMask (w.fan N).binary d₀ k)⟩⟩

variable {w}

lemma shadow_unary
    [∀ x, Fintype (N x)]
    (i j : I) {ε : ι → ℝ} (hε : 0 ≤ ε) (c : Cut (w.fan N).poles)
    (q : Cut w.poles) :
    w.Shadow i j c (reindexCut q _ (w.lift_lin Sigma.fst)) (unaryCut j q) ε where
  le := by simp
  ge := by simpa using (show ∀ xz : Σ x,N x, 0 ≤ ε xz.1 from fun xz => hε xz.1)
  incidence := by
    intro xz a D
    rw [evalDrop_unary]
    intro _ _ _ _
    exact le_sup_right

lemma shadow_seam
    [∀ x, Fintype (N x)] {c q : Cut (w.fan N).poles}
    (ij : i ≠ j) {s : Cut w.seams} (hs : s.val ∈ nulls w.seams)
    {ε : ι → ℝ} (hε : 0 ≤ ε)
    (hc : ∀ xz : Σ x, N x, covers (c.val xz) (q.val xz) (s.val xz.1))
    (hm : ∀ xz : Σ x, N x, mass (q.val xz) = ((s.val xz.1).nu - ε xz.1)⁺) :
    w.Shadow i j c q (seamCut i j s) ε where
  incidence := by
    intro xz a D
    rw [evalDrop_seam]
    exact (S.guards _ _).anchor ij (hs _) (hc xz) _
  le xz := by
    rw [hm]
    have nn := Twist.width_nonneg (seamCut (P := w.poles) i j s).2 j xz.1
    exact sup_le ((sub_le_self _ (hε _)).trans (by simp [ij,Seam.mass_rev])) nn
  ge xz := by simp [hm, ij, Seam.mass_rev, le_posPart]

variable [∀ x, Fintype (N x)]
variable (d : D.Green)

variable {p : Cut w.poles} {c q q' : Cut (w.fan N).poles}

lemma Grid.endos (grid : w.Grid c p) (l : mass p.val ≤ D.width i) :
    ∃ h : w.Endos N (w.green.sec d), ∀ x a,
      CellMasks (V := S.view (w.k x) a) (d := d.eval x) i (evalCut p x)
        (fun z => evalCut c ⟨x,z⟩) (w.read h x a) := by
  let p' : Cut (w.fan N).poles := reindexCut p _ (w.lift_lin Sigma.fst)
  have l' : mass p'.val ≤ (w.wt N D).width i := fun xz => (w.wt_apply xz i).symm ▸ l xz.1
  have le : c ≤ p' := fun ⟨x,z⟩ => (grid.cells x).le z
  obtain ⟨r,k⟩ := Completes.exists_of_le l'
  have o : apart c.val (Cut.diff le).val :=
    fun ⟨x,z⟩ => (grid.cells x).apart_diff z
  have t : Completes c (Cut.diff le + r) ((w.wt N D).width i) := by
    refine ⟨apart_add o (apart_le k.apart le), ?_⟩
    rw [Nonneg.coe_add, map_add, ← add_assoc, ← map_add, ← Nonneg.coe_add, Cut.add_diff, k.total]
  obtain ⟨h,hh⟩ := w.joint d _ _ t.symm
  refine ⟨h, fun x a => ⟨grid.cells x, by simpa using l x, fun z => ?_⟩⟩
  obtain ⟨k,f⟩ := hh x a z
  refine ⟨_,k,f,fun y e => ((grid.cells x).le_diff e).trans ?_⟩
  exact le_add_of_nonneg_right (evalCut r ⟨x,z⟩).property

lemma wing_endos (o : apart q.val q'.val) (l : mass (q + q').val ≤ (w.wt N D).width j) :
    ∃ f : w.Endos N (w.green.sec d), ∀ x a,
      Wing (V := S.view (w.k x) a) (d := d.eval x) j (w.read f x a)
        (fun z => evalCut q ⟨x,z⟩) (fun z => evalCut q' ⟨x,z⟩) := by
  obtain ⟨r,k⟩ := Completes.exists_of_le l
  have t : Completes q (q'+r) ((w.wt N D).width j) := by
    refine ⟨apart_add o (apart_le k.apart (show q ≤ q+q' from le_add_of_nonneg_right q'.2)), ?_⟩
    rw [Nonneg.coe_add, map_add, ← add_assoc, ← map_add, ← Nonneg.coe_add, k.total]
  obtain ⟨f,h⟩ := w.joint d _ _ t
  refine ⟨f, fun x a z => ?_⟩
  obtain ⟨k,h⟩ := h x a z
  exact ⟨_,k,h,le_add_of_nonneg_right (evalCut r ⟨x,z⟩).property⟩

theorem Grid.twin {s t : Cut w.twists} {ε : ι → ℝ}
    (grid : w.Grid c p) (card : Bound.ExpLin w.u (fun x => Fintype.card (N x)))
    (ij : i ≠ j) (hq : w.Shadow i j c q s ε) (hq' : w.Shadow i j c q' t ε)
    (o : apart q.val q'.val) :
    w.HasTwin i j s t ε p := by
  intro D X l
  obtain ⟨h,hm⟩ := grid.endos X.d X.mass_le
  have le : mass (q + q').val ≤ (w.wt N D).width j := by
    rw [Nonneg.coe_add,map_add]
    rw [Nonneg.coe_add,Twist.width_add] at l
    intro xz
    rw [wt_apply]
    exact (add_le_add (hq.le xz) (hq'.le xz)).trans (l xz.1)
  obtain ⟨v,hv⟩ := wing_endos X.d o le
  obtain ⟨v',hv'⟩ := wing_endos X.d (Apart.symm o) (by rwa [add_comm])
  obtain ⟨f,hf⟩ := w.cross_sum card v h
  obtain ⟨g,hg⟩ := w.cross_sum card v' h
  refine ⟨section_ X.π ≫ f ≫ X.π, section_ X.π ≫ g ≫ X.π, fun x a => ?_⟩
  simp only [Functor.map_comp, hf, hg]
  refine twin_estimate (w.senseSlice x a X) (S.measured ..) ij _ _
    (hm x a) (hv x a) (hv' x a)
    (fun z => hq.incidence ⟨x,z⟩ a _) (fun z => hq'.incidence ⟨x,z⟩ a _)
    ?_ ?_ _ ?_
  · intro n; simpa using hq.ge ⟨x,n⟩
  · intro n; simpa using hq'.ge ⟨x,n⟩
  · exact ((w.sense x a).map_comp _ _).symm.trans
      ((congrArg (w.sense x a).map (IsSplitEpi.id X.π)).trans ((w.sense x a).map_id _))

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {ε : ι → ℝ} (ij : i ≠ j) (he : ∀ x, 0 < ε x)
  (hε : ExpLin w.u (fun x => (ε x)⁻¹))
  {y : Ctrl w.u ℝ} (hy : 0 ≤ y)
include ij he hε hy

private theorem supply {K : Type} [Finite K] (s : K → Cut w.seams)
    (hs : ∀ k, (s k).val ∈ nulls w.seams) (z : Cut w.poles) :
    ∃ (n : ι → ℕ), ExpLin w.u (fun x => Fintype.card (Fin (n x))) ∧
      ∃ (p : Cut w.poles) (c : Cut (w.fan (fun x => Fin (n x))).poles)
        (q : K → Cut (w.fan (fun x => Fin (n x))).poles),
        mass p.val = y ∧ w.Grid c p ∧
        (∀ k, w.Shadow i j c (q k) (seamCut i j (s k)) ε) ∧
        (∀ k k', apart (s k).val (s k').val → apart (q k).val (q k').val) ∧
        (∀ k, apart (q k).val (reindexCut z _ (w.lift_lin Sigma.fst)).val) := by
  obtain ⟨T,hT⟩ := RefinesPole.after z.val
  obtain ⟨g,hg⟩ := exists_shadowRuns_controlled
    (p := fun x k => rev ((s k).val x)) (M := fun x (_ : Unit) => y x)
    (fun x k => map_nonneg _ ((s k).2 x)) (fun k => (rev (s k).val).controlled)
    he hε T.expLin (fun _ => y.expLin)
  let r x := (g x).run ()
  let N x := Fin (r x).n
  have hr : TickRun.WithControl w.u r := hg.run _
  let p : Cut w.poles :=
    ⟨⟨_, RefinesPole.controlled hr.pole⟩, fun x => map_nonneg _ ((r x).nonneg)⟩
  let c : Cut (w.fan N).poles :=
    ⟨⟨_, RefinesPole.controlled
      ((hr.comp (Sigma.fst (β := N))).tick (fun xz => xz.2))⟩,
      fun xz => map_nonneg _ (Tick.nonneg _)⟩
  let q (k : K) : Cut (w.fan N).poles :=
    ⟨⟨_, RefinesPole.controlled
      ((hg.comp (Sigma.fst (β := N))).shadow (fun _ => ()) (fun xz => xz.2) (fun _ => k))⟩,
      fun xz => map_nonneg _ ((g _).nonneg _ _ _)⟩
  refine ⟨fun x => (r x).n, by simpa using hr.card,p,c,q,?_,⟨?_⟩,?_,?_,?_⟩
  · ext x
    change mass (ordinary P ((g x).run ()).pole) = y x
    simp only [RefinesPole.mass_ordinary,(g x).width,posPart_of_nonneg (hy x)]
  · intro x
    constructor
    · apply Subtype.ext
      rw [coe_cut_sum]
      exact (map_sum (ordinary P) (fun z => ((r x).tick z).pole) _).symm
    · intro n m h
      exact RefinesPole.apart_ordinary ((r x).tick_forall_apart h)
  · intro k
    apply shadow_seam ij (hs k) (fun x => (he x).le)
    · rintro ⟨x,t⟩
      refine ⟨_, _, rfl, rfl, Tick.nonneg _, (g x).nonneg _ _ _, ?_⟩
      simpa using ((g x).covers () t k).transpose
    · rintro ⟨x,t⟩
      change mass (ordinary P ((g x).shadow () t k)) = _
      rw [RefinesPole.mass_ordinary, (g x).shadow_width]
      simp
  · rintro k k' e ⟨x,t⟩
    exact RefinesPole.apart_ordinary
      ((g x).apart_shadow_same (k := k) (k' := k') (Seam.apart_rev (e x)) () t)
  · rintro k ⟨x,t⟩
    exact Apart.symm (hT x _ ((g x).shadow_after () t k))

theorem exists_twin {s t : Cut w.twists} (sl : w.Slant i j s t) :
    ∃ p : Cut w.poles, mass p.val = y ∧ w.HasTwin i j s t ε p := by
  cases sl with
  | @seam s hs z =>
    obtain ⟨N,card,p,c,q,e,grid,h,h',o⟩ :=
      supply ij he hε hy (fun _ : Unit => s) (fun _ => hs) z
    exact ⟨p,e,grid.twin card ij (h ()) (shadow_unary _ _ (fun x => (he x).le) c z) (o ())⟩
  | @disjoint s t hs ht a =>
    obtain ⟨N,card,p,c,q,e,grid,h,o,_⟩ :=
      supply ij he hε hy (Bool.rec s t) (Bool.rec hs ht) 0
    exact ⟨p,e,grid.twin card ij (h false) (h true) (o false true a)⟩

end Port
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
