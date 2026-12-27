module
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

@[expose] public section
noncomputable section

/-!
# Slice: Split unary slots of a green diagram

Complements, invariance off-support and CRT squares.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

open Rect Twist

section
variable {I P S T : Type*} [Finite I]
variable [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P T]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Nulls S] [Mass S T]
variable {D E : Twist I P S} {i j : I} {p q : Cut P}

-- uniform hypotheses on the geometry

structure Completes (p q : Cut P) (x : T) : Prop where
  apart : apart p.val q.val
  total : mass p.val + mass q.val = x

end

namespace Completes
variable {I P S T : Type*}

lemma symm [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P T] {p q : Cut P} {x : T}
    (h : Completes p q x) : Completes q p x :=
  ⟨Apart.symm h.apart, (add_comm ..).trans h.total⟩

lemma le [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P T] {p q : Cut P} {x : T}
    (h : Completes p q x) : mass p.val ≤ x := by
  rw [← h.total]; exact le_add_of_nonneg_right (map_nonneg _ q.2)

lemma congr [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P T] {p q : Cut P} {x y : T}
    (h : Completes p q x) (e : x = y) : Completes p q y := e ▸ h

lemma green [Finite I] [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T] [AddCommGroup P]
    [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P T] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S] [Mass S T] {D : Twist I P S} {i : I}
    {p q : Cut P} (h : Completes p q (D.width i)) (d : D.Green) :
    (D - unary i p.val).Green := d.sub_unary _ _ h.le

lemma plus [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P T] {p q : Cut P} {x y : T}
    [LatticeApart P] (h : Completes p q x) {r : Cut P}
    (hr : Apart.apart p.val r.val) (he : x + mass r.val = y) :
    Completes p (q+r) y := by
  refine ⟨(LatticeApart.iff_inf p.2 (q+r).2).mpr (Off.add_right
    ((LatticeApart.iff_inf p.2 q.2).mp h.apart)
    ((LatticeApart.iff_inf p.2 r.2).mp hr)), ?_⟩
  rw [Nonneg.coe_add, map_add, ← add_assoc, h.total, he]

lemma exists_of_le [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T] [AddCommGroup P]
    [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P T] {p : Cut P} {x : T}
    [PoleSite P] (h : mass p.val ≤ x) :
    ∃ q, Completes p q x := by
  obtain ⟨q,k,e,m⟩ := PoleSite.fresh p.2 (sub_nonneg.mpr h)
  exact ⟨⟨q,k⟩,e,by dsimp; rw [m, add_sub_cancel]⟩

end Completes

variable {I P S T : Type*} [Finite I]
variable [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P T]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Nulls S] [Mass S T]
variable {D E : Twist I P S} {i j : I} {p q : Cut P}

namespace GreenDiagram

variable {C : Type*} [Category* C] [Preadditive C]

section
variable (V : GreenDiagram I P S C)

/-- Inclusion for a unary decrease. -/
abbrev inU (d : D.Green) (i : I) (p : Cut P) (dp : (D - unary i p.val).Green) :=
  V.inc dp d (sub_le_self _ (unary_nonneg _ p.2))

/-- A choice of horizontal quotient. -/
structure Slice (i : I) (p : Cut P) (D : Twist I P S) where
  d : D.Green
  dp : (D - unary i p.val).Green
  ob : C
  π : V.sec d ⟶ ob
  ses : Ses (V.inU d i p dp) π

def Split : Prop :=
  ∀ {D E : Twist I P S} d e (h : D ≤ E), IsSplitMono (V.inc d e h)

abbrev post {C' : Type*} [Category* C'] (F : C ⥤ C') :
    GreenDiagram I P S C' := V ⋙ F
end

variable {V : GreenDiagram I P S C}

lemma Binary.post {I P S T : Type*} [Finite I] [AddCommGroup T] [Lattice T]
    [IsOrderedAddMonoid T] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P]
    [Mass P T] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
    [Mass S T] {C : Type*} [Category* C] [Preadditive C] {V : GreenDiagram I P S C}
    (b : V.Binary) {C' : Type*} [Category* C'] [Preadditive C']
    (F : C ⥤ C') [F.Additive] : (V.post F).Binary :=
  fun d i p q e m dp dq => (b d i p q e m dp dq).map F

lemma Split.post {I P S T : Type*} [Finite I] [AddCommGroup T] [Lattice T]
    [IsOrderedAddMonoid T] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P]
    [Mass P T] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
    [Mass S T] {C : Type*} [Category* C] [Preadditive C] {V : GreenDiagram I P S C}
    (s : V.Split) {C' : Type*} [Category* C'] [Preadditive C']
    (F : C ⥤ C') : (V.post F).Split := by
  intro D E d e h
  change IsSplitMono (F.map (V.inc d e h))
  have := s d e h
  infer_instance

lemma Binary.duo (b : V.Binary) (d : D.Green) (c : Completes p q (D.width i)) :
    Duo (V.inU d i p (c.green d)) (V.inU d i q (c.symm.green d)) :=
  b d i p q c.apart c.total _ _

@[instance_reducible]
def Binary.cover (b : V.Binary) (d : D.Green)
    (c : Completes p q (D.width i)) : V.Slice i p D :=
  ⟨d,_,_,_,(b.duo d c).ses⟩

def Binary.slice [PoleSite P] (b : V.Binary) (d : D.Green) (i : I) (p : Cut P)
    (h : mass p.val ≤ D.width i) : V.Slice i p D :=
  b.cover d (Completes.exists_of_le h).choose_spec

namespace Slice
variable {K : Twist I P S}
variable (X : V.Slice i p D) (Y : V.Slice i p E) (Z : V.Slice i p K)

lemma mass_le {I P S T : Type*} [Finite I] [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P T] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S] [Mass S T] {D : Twist I P S}
    {i : I} {p : Cut P} {C : Type*} [Category* C] [Preadditive C] {V : GreenDiagram I P S C}
    (X : V.Slice i p D) : mass p.val ≤ D.width i := by
  simpa using X.dp.nn i

instance : IsSplitEpi X.π := X.ses.splitEpi

@[reassoc (attr := simp)]
lemma zero {I P S T : Type*} [Finite I] [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P T] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S] [Mass S T] {D : Twist I P S}
    {i : I} {p : Cut P} {C : Type*} [Category* C] [Preadditive C] {V : GreenDiagram I P S C}
    (X : V.Slice i p D) : V.inU X.d i p X.dp ≫ X.π = 0 := X.ses.zero

lemma exists_up (h : D ≤ E) :
    ∃ f, X.π ≫ f = V.inc X.d Y.d h ≫ Y.π := by
  refine X.ses.desc _ ?_
  unfold inU
  rw [inc_inc_assoc, V.via Y.dp (sub_le_sub_right h _) (sub_le_self _ (unary_nonneg _ p.2)), assoc]
  rw [show V.inc Y.dp Y.d _ ≫ Y.π = 0 from Y.zero, comp_zero]

def up (h : D ≤ E) : X.ob ⟶ Y.ob := (X.exists_up Y h).choose

@[reassoc (attr := simp)]
lemma π_up (h : D ≤ E) : X.π ≫ X.up Y h = V.inc X.d Y.d h ≫ Y.π :=
  (X.exists_up Y h).choose_spec

@[reassoc (attr := simp)]
lemma up_up (h : D ≤ E) (k : E ≤ K) : X.up Y h ≫ Y.up Z k = X.up Z (h.trans k) := by
  rw [← cancel_epi X.π]; simp

@[simp]
lemma up_self : X.up X le_rfl = 𝟙 _ := by rw [← cancel_epi X.π]; simp

instance (Y : V.Slice i p D) : IsIso (X.up Y le_rfl) :=
  ⟨Y.up X le_rfl, (X.up_up Y X ..).trans X.up_self, (Y.up_up X Y ..).trans Y.up_self⟩

section
variable {C' : Type*} [Category* C'] [Preadditive C']

@[instance_reducible]
def post (F : C ⥤ C') [F.Additive] : (V.post F).Slice i p D :=
  ⟨X.d, X.dp, _, _, X.ses.map F⟩

lemma up_post (F : C ⥤ C') [F.Additive] (h : D ≤ E) :
    (X.post F).up (Y.post F) h = F.map (X.up Y h) := by
  rw [← cancel_epi (X.post F).π, π_up]
  simpa only [Functor.map_comp] using! congrArg F.map (X.π_up Y h).symm

end

lemma cover_iso (b : V.Binary) (c : Completes p q (D.width i)) :
    IsIso (V.inU X.d i q (c.symm.green X.d) ≫ X.π) :=
  (b.duo X.d c).iso_of_ses X.ses

@[reassoc]
lemma cover_sq {r : Cut P}
    (c : Completes p q (D.width i)) (c' : Completes p r (E.width i))
    (h : D ≤ E) (k : D - unary i q.val ≤ E - unary i r.val) :
    (V.inU X.d i q (c.symm.green X.d) ≫ X.π) ≫ X.up Y h =
      V.inc (c.symm.green X.d) (c'.symm.green Y.d) k ≫
      V.inU Y.d i r (c'.symm.green Y.d) ≫ Y.π := by
  simp [inU]

variable [PoleSite P]

lemma split_same (b : V.Binary) (s : V.Split) (h : D ≤ E)
    (w : D.width i = E.width i) : IsSplitMono (X.up Y h) := by
  obtain ⟨q,c⟩ := Completes.exists_of_le X.mass_le
  let c' := c.congr w
  have := X.cover_iso b c
  have := Y.cover_iso b c'
  have k := sub_le_sub_right h (unary i q.val)
  have := s (c.symm.green X.d) (c'.symm.green Y.d) k
  rw [← IsIso.inv_hom_id_assoc (V.inU X.d i q (c.symm.green X.d) ≫ X.π)
    (X.up Y h), X.cover_sq Y c c' h k]
  infer_instance

lemma iso_off [LatticeApart P] (b : V.Binary) (h : D ≤ E) (r : Cut P)
    (o : apart p.val r.val) (e : E = D + unary i r.val) : IsIso (X.up Y h) := by
  obtain ⟨q,c⟩ := Completes.exists_of_le X.mass_le
  have c' := c.plus o (y := E.width i) (by simp [e])
  have k : D - unary i q.val = E - unary i (q+r).val := by
    rw [e, Nonneg.coe_add, unary_add]
    abel
  apply iso_right (X.cover_iso b c)
  rw [X.cover_sq Y c c' h k.le, V.inc_eq _ _ k]
  exact iso_comp (by infer_instance) (Y.cover_iso b c')

end Slice

section
variable {A B A' B' U U' : C}
variable {l : A ⟶ B} {m : A ⟶ A'} {n : B ⟶ B'} {r : A' ⟶ B'}
variable {π : B ⟶ U} {π' : B' ⟶ U'} {f : U ⟶ U'}

lemma ses_pull (w : l ≫ n = m ≫ r) (s : Ses l π) (t : Ses r π')
    (e : π ≫ f = n ≫ π') (hf : Mono f) :
    IsPullback l m n r := by
  have := s.mono; have := t.mono
  refine IsPullback.mk' w (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T a b h
  obtain ⟨x,hx⟩ := s.lift a (by rw [← cancel_mono f, assoc, e, ← assoc, h, assoc,
    t.zero, comp_zero, zero_comp])
  exact ⟨x,hx,by rw [← cancel_mono r, assoc, ← w, ← assoc, hx, h]⟩

lemma ses_push (w : l ≫ n = m ≫ r) (s : Ses l π) (t : Ses r π')
    (e : π ≫ f = n ≫ π') (hf : IsIso f) :
    IsPushout l m n r := by
  obtain ⟨j,_,d⟩ := s
  have d' := t.duo (j ≫ n) (by rw [assoc, ← e, d.rr_assoc]; exact hf)
  refine IsPushout.mk' w (fun _ _ _ h k => d'.desc_ext k (by rw [assoc, assoc, h])) ?_
  intro T a b h
  exact ⟨d'.desc b (j ≫ a), d.desc_ext (by rw [← assoc, w, assoc, d'.left_desc, h])
    (by rw [← assoc, d'.right_desc]), d'.left_desc ..⟩

end

namespace Slice
variable (X : V.Slice i p D) (Y : V.Slice i p E)

lemma pull (h : D ≤ E) (m : Mono (X.up Y h)) :
    IsPullback (V.inU X.d i p X.dp) (V.inc X.dp Y.dp (sub_le_sub_right h _))
      (V.inc X.d Y.d h) (V.inU Y.d i p Y.dp) :=
  ses_pull (by simp [inU]) X.ses Y.ses (X.π_up Y h) m

lemma push (h : D ≤ E) (m : IsIso (X.up Y h)) :
    IsPushout (V.inU X.d i p X.dp) (V.inc X.dp Y.dp (sub_le_sub_right h _))
      (V.inc X.d Y.d h) (V.inU Y.d i p Y.dp) :=
  ses_push (by simp [inU]) X.ses Y.ses (X.π_up Y h) m

end Slice

section Masks

/-- Endomorphism preserving one binary input and killing the other. -/
structure FilterMask (d : D.Green) (c : Completes p q (D.width i))
    (f : V.sec d ⟶ V.sec d) : Prop where
  fix : V.inU d i p (c.green d) ≫ f = V.inU d i p (c.green d)
  kill : V.inU d i q (c.symm.green d) ≫ f = 0

/-- Mask with image the first decrease. -/
def Binary.mask (b : V.Binary) (d : D.Green) (c : Completes p q (D.width i)) :
    V.sec d ⟶ V.sec d :=
  (b.duo d c).fst ≫ V.inU d i p (c.green d)

lemma Binary.filterMask (b : V.Binary) (d : D.Green) (c : Completes p q (D.width i)) :
    FilterMask d c (b.mask d c) := by
  constructor <;> simp [Binary.mask]

namespace FilterMask

attribute [reassoc] fix kill

variable {d : D.Green} {c : Completes p q (D.width i)}
variable {f : V.sec d ⟶ V.sec d} (h : FilterMask d c f)
include h

lemma eq (b : V.Binary) : f = b.mask d c :=
  (b.duo d c).desc_ext (h.fix.trans (b.filterMask d c).fix.symm)
    (h.kill.trans (b.filterMask d c).kill.symm)

lemma range (b : V.Binary) : ∃ k, f = k ≫ V.inU d i p (c.green d) :=
  ⟨_,h.eq b⟩

lemma symm : FilterMask d c.symm (𝟙 _ - f) :=
  ⟨by simp [h.kill],by simp [h.fix]⟩

@[reassoc]
lemma natural (b : V.Binary) {e : E.Green} {k : Completes p q (E.width i)}
    {g : V.sec e ⟶ V.sec e} (h' : FilterMask e k g) (l : D ≤ E) :
    f ≫ V.inc d e l = V.inc d e l ≫ g := by
  apply (b.duo d c).desc_ext
  · rw [h.fix_assoc]
    simp only [inU, inc_inc_assoc, inc_inc]
    rw [V.via (k.green e) (sub_le_sub_right l _) (sub_le_self _ (unary_nonneg _ p.2)), assoc]
    exact congrArg (_ ≫ ·) h'.fix.symm
  · rw [h.kill_assoc]
    simp only [inU, inc_inc_assoc]
    rw [V.via (k.symm.green e) (sub_le_sub_right l _) (sub_le_self _ (unary_nonneg _ q.2)), assoc]
    rw [show V.inc _ _ _ ≫ g = 0 from h'.kill, comp_zero, zero_comp]

end FilterMask

end Masks

end GreenDiagram
end BSD.P2

/-!
# Measure: Volume and filtrations
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

-- uniform hypotheses in each section

namespace WidthVol

variable {I : Type*} (b : ℝ)

/-- Product length. -/
def vol (w : I → ℝ) : ℝ :=
  ∏ᶠ i, w i / b

open Classical in
def jac (w : I → ℝ) (i : I) : ℝ :=
  vol b (Function.update w i 1)

open Classical in
def spect (w : I → ℝ) (i j : I) : ℝ :=
  jac b (Function.update w j 1) i

variable [Finite I]

omit [Finite I] in
lemma jac_congr [Finite I] {i : I} {w w' : I → ℝ} (e : ∀ k, k ≠ i → w k = w' k) :
    jac b w i = jac b w' i := by
  classical
  unfold jac
  congr 1
  ext k
  by_cases h : k = i
  · simp [h]
  · simp [h, e k h]

lemma spect_congr {i j : I} {w w' : I → ℝ}
    (e : ∀ k, k ≠ i → k ≠ j → w k = w' k) :
    spect b w i j = spect b w' i j := by
  classical
  apply jac_congr
  intro k h
  by_cases g : k = j
  · simp [g]
  · simp [g, e k h g]

omit [Finite I] in
lemma spect_comm [Finite I] (w : I → ℝ) (i j : I) : spect b w i j = spect b w j i := by
  classical
  by_cases h : i = j
  · rw [h]
  unfold spect jac
  rw [Function.update_comm (Ne.symm h)]

lemma one_axis (w : I → ℝ) (i : I) : vol b w = w i * jac b w i := by
  classical
  cases nonempty_fintype I
  unfold jac vol
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase _ (fun k => w k / b) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => Function.update w i 1 k / b) (Finset.mem_univ i),
    Function.update_self, ← mul_assoc, ← mul_div_assoc, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]

lemma two_axis {i j : I} (h : i ≠ j) (w : I → ℝ) :
    jac b w i = w j * spect b w i j := by
  classical
  rw [spect_comm, jac, one_axis b _ j, Function.update_of_ne h.symm]
  rfl

variable {b} {w : I → ℝ}

omit [Finite I] in
lemma vol_nonneg [Finite I] {w : I → ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) : 0 ≤ vol b w :=
  finprod_nonneg (fun i => div_nonneg (hw i) hb)

lemma jac_nonneg (hb : 0 ≤ b) (hw : 0 ≤ w) (i : I) : 0 ≤ jac b w i := by
  classical
  apply vol_nonneg hb
  intro k
  simp only [Pi.zero_apply, Function.update_apply]
  split
  · positivity
  · exact hw k

lemma spect_nonneg (hb : 0 ≤ b) (hw : 0 ≤ w) (i j : I) : 0 ≤ spect b w i j := by
  classical
  apply jac_nonneg hb
  intro k
  simp only [Pi.zero_apply, Function.update_apply]
  split
  · positivity
  · exact hw k

end WidthVol

namespace GreenDiagram
open Twist WidthVol

variable {I P S : Type*} [Finite I]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Nulls S] [Mass S ℝ]
variable {D E : Twist I P S} {i j : I} {p q : Cut P}

variable {b : ℝ} {C : Type*} [Category* C] [Abelian C] [Length C]

lemma jac_sub_unary {I P S : Type*} [Finite I] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S] [Mass S ℝ]
    (b : ℝ) (D : Twist I P S) (i : I) (p : P) :
    jac b (D - unary i p).width i = jac b D.width i :=
  jac_congr b (fun k h => by simp [h])

lemma vol_sub_unary (b : ℝ) (D : Twist I P S) (i : I) (p : P) :
    vol b (D - unary i p).width = (D.width i - mass p) * jac b D.width i := by
  rw [one_axis _ _ i, jac_sub_unary]
  simp

variable (V : GreenDiagram I P S C)

open Classical in
/-- Section filtration in a common cap. Only used at green twists
below it. -/
def fil (d : D.Green) (E : Twist I P S) : Subobject (V.sec d) :=
  if h : E.Green ∧ E ≤ D then imageSubobject (V.inc h.1 d h.2) else ⊥

lemma fil_eq {I P S : Type*} [Finite I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Nulls S] [Mass S ℝ] {D E : Twist I P S} {C : Type*} [Category* C] [Abelian C] [Length C]
    (V : GreenDiagram I P S C) (d : D.Green) (e : E.Green) (l : E ≤ D) :
    V.fil d E = imageSubobject (V.inc e d l) :=
  _root_.dite_eq_left ⟨e,l⟩

@[simp]
lemma fil_self (d : D.Green) : V.fil d D = ⊤ := by
  rw [V.fil_eq d d le_rfl, inc_self]
  exact Subobject.image_eq_top_iff.mpr inferInstance

variable {U : Twist I P S}

lemma fil_push (u : U.Green) (d : D.Green) (e : E.Green) (l : E ≤ D) (m : D ≤ U) :
    (V.fil d E).push (V.inc d u m) = V.fil u E := by
  rw [V.fil_eq d e l, V.fil_eq u e (l.trans m), ← Subobject.image_comp, inc_inc]

lemma fil_le (u : U.Green) (d : D.Green) (l : E ≤ D) (m : D ≤ U) :
    V.fil u E ≤ V.fil u D := by
  by_cases e : E.Green
  · rw [← V.fil_push u d e l m, ← V.fil_push u d d le_rfl m, fil_self]
    exact Subobject.push_mono _ le_top
  · rw [fil, _root_.dite_eq_right (fun h => e h.1)]; exact bot_le

structure Measured (b : ℝ) : Prop where
  binary : V.Binary
  split : V.Split
  pos : 0 < b
  volume : V.Volume b

namespace Measured
lemma length {I P S : Type*} [Finite I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Nulls S] [Mass S ℝ] {D : Twist I P S} {b : ℝ} {C : Type*} [Category* C] [Abelian C]
    [Length C] {V : GreenDiagram I P S C} (m : V.Measured b)
    (d : D.Green) : len (V.sec d) = vol b D.width := m.volume d

variable {V} (m : V.Measured b)
include m

lemma size_fil (d : D.Green) (e : E.Green) (l : E ≤ D) :
    size (V.fil d E) = vol b E.width := by
  have := m.split e d l
  rw [V.fil_eq d e l]
  exact (rk_of_mono ..).trans (m.length e)

lemma gap_u (u : U.Green) (d : D.Green) (h : D ≤ U)
    (i : I) (p : Cut P) (hp : mass p.val ≤ D.width i) :
    dirDist (V.fil u D) (V.fil u (D - unary i p.val)) = mass p.val * jac b D.width i := by
  have l : D - unary i p.val ≤ D := sub_le_self _ (unary_nonneg _ p.2)
  rw [dirDist, inf_eq_right.mpr (V.fil_le u d l h), m.size_fil u d h,
    m.size_fil u (d.sub_unary _ _ hp) (l.trans h), vol_sub_unary, one_axis _ _ i]
  ring

lemma slice_len [PoleSite P] (X : V.Slice i p D) :
    len X.ob = mass p.val * jac b D.width i := by
  obtain ⟨q,c⟩ := Completes.exists_of_le X.mass_le
  rw [← len_iso (@asIso _ _ _ _ _ (X.cover_iso m.binary c)), m.length, vol_sub_unary,
    ← c.total, add_sub_cancel_right]

lemma meet (u : U.Green) (X : V.Slice i p E) (Y : V.Slice i p D)
    (h : D ≤ U) (l : E ≤ D) (iso : Mono (X.up Y l)) :
    V.fil u E ⊓ V.fil u (D - unary i p.val) = V.fil u (E - unary i p.val) := by
  have := m.split Y.d u h
  have lx := sub_le_self E (unary_nonneg i p.property)
  have ly := sub_le_self D (unary_nonneg i p.property)
  rw [← V.fil_push u Y.d X.d l h, ← V.fil_push u Y.d Y.dp ly h,
    ← V.fil_push u Y.d X.dp (lx.trans l) h, ← Subobject.push_inf,
    V.fil_eq Y.d X.d l, V.fil_eq Y.d Y.dp ly, V.fil_eq Y.d X.dp (lx.trans l)]
  congr 1
  rw [← Subobject.push_pull]
  have e := Subobject.push_pull_of_isPullback (X.pull Y l iso).flip ⊤
  rw [Subobject.pull_top, Subobject.push_top, Subobject.push_top] at e
  unfold inU at e
  rw [← e, ← Subobject.image_comp, inc_inc]

variable [PoleSite P]

lemma meet_same (u : U.Green) (d : D.Green) (e : E.Green) (h : D ≤ U) (l : E ≤ D)
    (w : E.width i = D.width i) (hp : mass p.val ≤ D.width i) :
    V.fil u E ⊓ V.fil u (D - unary i p.val) = V.fil u (E - unary i p.val) := by
  let X := Binary.slice m.binary e i p (w.symm ▸ hp)
  let Y := Binary.slice m.binary d i p hp
  have := X.split_same Y m.binary m.split l w
  exact m.meet u X Y h l inferInstance

lemma cross_gap (u : U.Green) (d : D.Green) (e : E.Green) (h : D ≤ U) (l : E ≤ D)
    (w : E.width i = D.width i) (p : Cut P) (hp : mass p.val ≤ D.width i) :
    dirDist (V.fil u E) (V.fil u (D - unary i p.val)) = mass p.val * jac b E.width i := by
  rw [← dirDist_inf_of_le _ (le_refl (V.fil u E)), m.meet_same u d e h l w hp,
    m.gap_u u e (l.trans h) _ _ (w.symm ▸ hp)]

variable [LatticeApart P]

lemma crt (u : U.Green) (d : D.Green) (h : D ≤ U) (o : apart p.val q.val)
    (hw : mass (p+q).val ≤ D.width i) :
    V.fil u (D - unary i p.val) ⊓ V.fil u (D - unary i q.val) =
      V.fil u (D - unary i (p+q).val) ∧
    V.fil u (D - unary i p.val) ⊔ V.fil u (D - unary i q.val) =
      V.fil u D := by
  have hp : mass p.val ≤ D.width i := (mass.monotone' (le_add_of_nonneg_right q.property)).trans hw
  have hq : mass q.val ≤ D.width i := (mass.monotone' (le_add_of_nonneg_left p.property)).trans hw
  have hqp : mass q.val ≤ (D - unary i p.val).width i := by
    simpa [le_sub_iff_add_le', ← map_add] using hw
  have d₁ := d.sub_unary _ _ hp
  let X := Binary.slice m.binary d₁ i q hqp
  let Y := Binary.slice m.binary d i q hq
  have lp := sub_le_self D (unary_nonneg i p.property)
  have lq := sub_le_self D (unary_nonneg i q.property)
  have := X.iso_off Y m.binary lp p (Apart.symm o) (by simp)
  have k := m.meet u X Y h lp inferInstance
  refine ⟨by simpa only [Nonneg.coe_add, unary_add, sub_add_eq_sub_sub] using k,
    eq_of_le_of_size_eq (sup_le (V.fil_le u d lp h) (V.fil_le u d lq h)) ?_⟩
  rw [← size_add_dirDist, ← dirDist_inf_of_le _ (le_refl (V.fil u _)), k,
    m.gap_u u d₁ (lp.trans h) _ _ hqp,
    jac_sub_unary, m.size_fil u (d.sub_unary _ _ hq) (lq.trans h), m.size_fil u d h,
    vol_sub_unary, one_axis _ _ i]
  ring

end Measured
end GreenDiagram

section
variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Apart P] [LatticeApart P]
variable {p q r : Cut P}

lemma apart_add (h : apart p.val q.val) (k : apart p.val r.val) :
    apart p.val (q+r).val :=
  (LatticeApart.iff_inf p.2 (q+r).2).mpr (Rect.Off.add_right
    ((LatticeApart.iff_inf p.2 q.2).mp h) ((LatticeApart.iff_inf p.2 r.2).mp k))

lemma apart_le {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P]
    [LatticeApart P] {p q r : Cut P} (h : apart p.val q.val) (l : r ≤ p) : apart r.val q.val :=
  (LatticeApart.iff_inf r.2 q.2).mpr
    (Rect.Off.mono_left ((LatticeApart.iff_inf p.2 q.2).mp h) r.2 l)

variable {N : Type*} [Fintype N]

lemma coe_cut_sum {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P]
    [LatticeApart P] {N : Type*} [Fintype N] (c : N → Cut P) : (∑ n, c n).val = ∑ n, (c n).val :=
  map_sum (⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩ : Cut P →+ P) c _

/-- A disjoint subdivision. -/
structure Cells (c : N → Cut P) (p : Cut P) : Prop where
  sum : ∑ n, c n = p
  disj : Pairwise fun n m => apart (c n).val (c m).val

namespace Cells
open scoped Cut
lemma le {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P]
    [LatticeApart P] {p : Cut P} {N : Type*} [Fintype N] {c : N → Cut P} (h : Cells c p)
    (n : N) : c n ≤ p := by
  rw [← h.sum]
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ n)

variable {c : N → Cut P} (h : Cells c p)
include h

lemma apart_free (n : N) (s : Finset N) (hn : n ∉ s) :
    apart (c n).val (∑ m ∈ s, c m).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rw [Finset.mem_insert, not_or] at hn
    exact apart_add (h.disj hn.1) (ih hn.2)

open Classical in
lemma diff (n : N) : Cut.diff (h.le n) = ∑ m ∈ Finset.univ.erase n, c m := by
  apply add_left_cancel (a := c n)
  rw [Cut.add_diff, Finset.add_sum_erase _ _ (Finset.mem_univ _), h.sum]

lemma apart_diff (n : N) : apart (c n).val (Cut.diff (h.le n)).val := by
  classical
  rw [h.diff]
  exact h.apart_free _ _ (Finset.notMem_erase _ _)

lemma le_diff {n m : N} (e : m ≠ n) : c m ≤ Cut.diff (h.le n) := by
  classical
  rw [h.diff]
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)

lemma fold {Q : Cut P → Prop}
    (step : ∀ a b : Cut P, a+b ≤ p → apart a.val b.val → Q a → Q b → Q (a+b))
    (base : Q 0) (each : ∀ n, Q (c n)) : Q p := by
  classical
  suffices f : ∀ s : Finset N, Q (∑ n ∈ s, c n) by simpa only [h.sum] using f Finset.univ
  intro s
  have hs : ∀ s : Finset N, ∑ n ∈ s, c n ≤ p := fun s => by
    rw [← h.sum]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact step _ _ (by rw [← Finset.sum_insert ha]; apply hs)
      (h.apart_free a s ha) (each _) ih

variable [Mass P ℝ]
lemma mass_sum : ∑ n, mass (c n).val = mass p.val := by
  rw [← h.sum, coe_cut_sum, map_sum]

end Cells
end

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
