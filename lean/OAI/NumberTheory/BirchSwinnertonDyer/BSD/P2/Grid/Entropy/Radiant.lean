module

public import Mathlib.Algebra.Order.Positive.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RoofEquiv
public import OAI.NumberTheory.BirchSwinnertonDyer.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal
namespace BSD.P2.Grid.Entropy
open Probe RAb SharedCat

abbrev Rate := {x : ℚ // 0 < x}

namespace Rate

def r (a : Rate) : ℝ := a.val

variable {a b : Rate}

lemma pos (a : Rate) : 0 < a.r := by unfold r; exact_mod_cast a.prop
@[simp] lemma le : a.r ≤ b.r ↔ a ≤ b := by simp [r]
@[simp] lemma lt : a.r < b.r ↔ a < b := by simp [r]
@[simp] lemma inj : a.r = b.r ↔ a = b := by simp [r,Subtype.val_inj]

@[simp] lemma one : (1 : Rate).r = 1 := by simp [r]

scoped instance : OfNat Rate 2 := ⟨1+1⟩

@[simp] lemma add (a b : Rate) : (a+b).r = a.r + b.r := by simp [r]
@[simp] lemma two : (2 : Rate).r = 2 := by
  change ((1:Rate)+1).r = _
  norm_num
@[simp] lemma mul (a b : Rate) : (a*b).r = a.r * b.r := by simp [r]
@[simp] lemma inv (a : Rate) : a⁻¹.r = a.r⁻¹ := by simp [r]
@[simp] lemma div (a b : Rate) : (a/b).r = a.r / b.r := by simp [div_eq_mul_inv]

end Rate

open scoped Rate

@[ext] structure Span where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  valid : lo ≤ hi

namespace Span

lemma hip (I : Span) : 0 < I.hi := I.pos.trans_le I.valid

instance : LE Span := ⟨fun I J ↦ J.lo ≤ I.lo ∧ I.hi ≤ J.hi⟩
instance : Preorder Span where
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,h.2.trans k.2⟩

instance : Add Span := ⟨fun I J ↦
  ⟨I.lo + J.lo, I.hi + J.hi, add_pos I.pos J.pos, add_le_add I.valid J.valid⟩⟩

@[simp] lemma lo_add (I J : Span) : (I+J).lo = I.lo + J.lo := rfl
@[simp] lemma hi_add (I J : Span) : (I+J).hi = I.hi + J.hi := rfl

def resize (I : Span) {x : ℝ} (hx : 0 < x) : Span :=
  ⟨x*I.lo,x*I.hi,mul_pos hx I.pos,mul_le_mul_of_nonneg_left I.valid hx.le⟩

instance : SMul Rate Span := ⟨fun q I ↦ I.resize q.pos⟩
@[simp] lemma lo_smul (q : Rate) (I : Span) : (q • I).lo = q.r*I.lo := rfl
@[simp] lemma hi_smul (q : Rate) (I : Span) : (q • I).hi = q.r*I.hi := rfl

instance : MulAction Rate Span where
  one_smul _ := by ext1 <;> simp
  mul_smul _ _ _ := by ext1 <;> simp [mul_assoc]

lemma smul_add (q r : Rate) (I : Span) : q • I + r • I = (q+r) • I := by ext1 <;> simp [add_mul]

structure Split (I L R : Span) : Prop where
  left : L.lo = I.lo
  mid : L.hi = R.lo
  right : R.hi = I.hi

variable {I L R : Span}

lemma Split.inl (h : Split I L R) : L ≤ I :=
  ⟨h.left.ge,h.mid.trans_le (R.valid.trans h.right.le)⟩

lemma Split.inr (h : Split I L R) : R ≤ I :=
  ⟨h.left.ge.trans (L.valid.trans h.mid.le),h.right.le⟩

lemma Split.scale (h : Split I L R) (q : Rate) :
    Split (q • I) (q • L) (q • R) :=
  ⟨by simp [h.left],by simp [h.mid],by simp [h.right]⟩

instance : IsDirectedOrder Span where
  directed I J := by
    exact ⟨⟨min I.lo J.lo,max I.hi J.hi,lt_min I.pos J.pos,
        (min_le_left ..).trans (I.valid.trans (le_max_left ..))⟩,
      ⟨min_le_left ..,le_max_left ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩

end Span

def octave : Span := ⟨1,2,zero_lt_one,by norm_num⟩

@[simp] lemma octave_lo : octave.lo = 1 := rfl
@[simp] lemma octave_hi : octave.hi = 2 := rfl

instance : Inhabited Span := ⟨octave⟩

structure Radiant (Q : Probe.{0}) where
  X : Q.RAb
  [mul : ∀ U, Mul (X U)]
  comm {U} (x y : X U) : x*y = y*x
  assoc {U} (x y z : X U) : x*y*z = x*(y*z)
  distrib {U} (x y z : X U) : (x+y)*z = x*z+y*z
  square {U} {x : X U} : x*x = 0 → x = 0
  res_mul {U V} (f : V ⟶ U) (x y : X U) : X.res f (x*y) = X.res f x * X.res f y
  low : ℝ → (X ⟶ X)
  tandem {U} (a b) (x : X U) : low a (low b x) = low (min a b) x
  below_mul {U a b} {x y : X U} : low a x = x → low b y = y → low (a+b) (x*y) = x*y
  above_mul {U a b} {x y : X U} : low a x = 0 → low b y = 0 → low (a+b) (x*y) = 0
  ideal {U a} {x : X U} : low a x = 0 → ∀ y, low a (x*y) = 0

variable {Q : Probe.{0}}

lemma push_mem_iff {X Y : Q.RAb} {A : Subobject X} {B : Subobject Y} {f : X ⟶ Y} :
    push f A ≤ B ↔ ∀ ⦃U⦄ ⦃x : X U⦄, A.part x → B.part (f x) := by
  rw [push_le_iff_le_pull,← part_le_iff,part_pull]
  rfl

scoped instance : SubobjectUpper Q.RAb where
  pull_sSup f s hs hd := by
    have := hs.coe_sort
    have hd' : Directed (· ≤ ·) (fun i : s ↦ pull f i.val) := by
      intro i j
      obtain ⟨k,h,g⟩ := hd.directed_val i j
      exact ⟨k,pull_mono _ h,pull_mono _ g⟩
    rw [sSup_image,sSup_eq_iSup,iSup_subtype',iSup_subtype']
    apply part_injective
    rw [part_pull,part_iSup _ hd.directed_val,part_iSup _ hd', Part.preimage_iSup]
    simp_rw [part_pull]

namespace Radiant

variable (s : Radiant Q) {U : Q.C}

section
attribute [local instance] mul

instance : NonUnitalCommRing (s.X U) where
  mul_assoc := s.assoc
  mul_comm := s.comm
  right_distrib := s.distrib
  left_distrib x y z := by rw [s.comm,s.distrib,s.comm y,s.comm z]
  zero_mul x := by simpa using s.distrib 0 0 x
  mul_zero x := by rw [s.comm]; simpa using s.distrib 0 0 x

end

lemma commute (a b) (x : s.X U) :
    s.low a (s.low b x) = s.low b (s.low a x) := by
  rw [s.tandem,s.tandem,min_comm]

def cut (I : Span) : s.X ⟶ s.X := s.low I.hi - s.low I.lo

lemma cut_apply (I : Span) (x : s.X U) :
    s.cut I x = s.low I.hi x - s.low I.lo x := rfl

lemma low_cut (I : Span) (x : s.X U) :
    s.low I.lo (s.cut I x) = 0 := by
  simp [cut_apply,s.tandem,I.valid]

def Below (a : ℝ) (x : s.X U) := s.low a x = x
def Above (a : ℝ) (x : s.X U) := s.low a x = 0

lemma below_low (a) (x : s.X U) : s.Below a (s.low a x) := by simp [Below,s.tandem]
lemma above_high (a) (x : s.X U) : s.Above a (x - s.low a x) := by simp [Above,s.tandem]

structure Here (I : Span) (x : s.X U) : Prop where
  above : s.Above I.lo x
  below : s.Below I.hi x

lemma here_cut (I) (x : s.X U) : s.Here I (s.cut I x) :=
  ⟨s.low_cut _ _,by simp [Below,cut_apply,s.tandem,I.valid]⟩

def region (I : Span) : Subobject s.X := pull (s.cut I - 𝟙 s.X) ⊥

variable {s} {x y : s.X U} {a b : ℝ} {I J K : Span}

lemma Below.eq (h : s.Below a x) : s.low a x = x := h
lemma Above.eq (h : s.Above a x) : s.low a x = 0 := h

lemma Below.mono (h : s.Below a x) (hab : a ≤ b) : s.Below b x := by
  rw [← h.eq]
  simp [Below,s.tandem,hab]

lemma Above.mono (h : s.Above b x) (hab : a ≤ b) : s.Above a x := by
  rw [Above,← min_eq_left hab,← s.tandem,h.eq]
  simp

lemma Above.zero (h : s.Above a x) (g : s.Below a x) : x = 0 :=
  g.eq.symm.trans h.eq

lemma Here.eq (h : s.Here I x) : s.cut I x = x := by
  rw [cut_apply,h.above.eq,h.below.eq,sub_zero]

lemma Here.mono (h : s.Here I x) (ij : I ≤ J) : s.Here J x :=
  ⟨h.above.mono ij.1,h.below.mono ij.2⟩

lemma Here.zero (h : s.Here I x) (g : s.Here J x) (e : I.hi ≤ J.lo) : x = 0 :=
  g.above.zero (h.below.mono e)

lemma Here.mul (h : s.Here I x) (g : s.Here J y) : s.Here (I+J) (x*y) :=
  ⟨s.above_mul h.above g.above,s.below_mul h.below g.below⟩

lemma region_mem : (s.region I).part x ↔ s.Here I x := by
  rw [region,part_pull,part_bot,Part.preimage_apply]
  simp only [Part.bot_apply,sub_apply,id_apply,sub_eq_zero]
  exact ⟨fun h ↦ h ▸ s.here_cut I x, Here.eq⟩

variable (s) in
lemma region_mono : Monotone s.region :=
  fun _ _ h ↦ part_le_iff.mp fun _ _ hx ↦ region_mem.mpr ((region_mem.mp hx).mono h)

def Radial (s : Radiant Q) (A : Subobject s.X) : Prop :=
  ∀ a, push (s.low a) A ≤ A

def piece (s : Radiant Q) (I : Span) (A : Subobject s.X) := s.region I ⊓ A

variable {A B : Subobject s.X}

lemma Radial.low (h : s.Radial A) (a) (hx : A.part x) : A.part (s.low a x) :=
  push_mem_iff.mp (h a) hx

lemma Radial.cut (h : s.Radial A) (J) (hx : A.part x) : A.part (s.cut J x) :=
  A.isGroup_part.sub (h.low _ hx) (h.low _ hx)

lemma Radial.inf (h : s.Radial A) (g : s.Radial B) : s.Radial (A ⊓ B) :=
  fun _ ↦ le_inf ((push_mono _ inf_le_left).trans (h _))
    ((push_mono _ inf_le_right).trans (g _))

lemma Radial.iInf {ι : Sort*} {A : ι → Subobject s.X} (h : ∀ i, s.Radial (A i)) :
    s.Radial (⨅ i, A i) :=
  fun _ ↦ le_iInf fun i ↦ (push_mono _ (iInf_le _ i)).trans (h i _)

lemma Radial.iSup {ι : Sort*} {A : ι → Subobject s.X} (h : ∀ i, s.Radial (A i)) :
    s.Radial (⨆ i, A i) := by
  intro a
  rw [push_iSup]
  exact iSup_mono fun i ↦ h i a

lemma piece_mem : (s.piece I A).part x ↔ s.Here I x ∧ A.part x := by
  rw [piece,part_inf,Part.inf_apply,region_mem]

lemma piece_below : s.piece I A ≤ A := inf_le_right

variable (s)

lemma piece_mono (I) : Monotone (s.piece I) := fun _ _ ↦ inf_le_inf_left _

lemma radial_region (I) : s.Radial (s.region I) := by
  intro a
  simp only [push_mem_iff,region_mem]
  intro U x hx
  exact ⟨by rw [Above,s.commute,hx.above.eq]; simp, by rw [Below,s.commute,hx.below.eq]⟩

variable {s}
lemma Radial.piece (h : s.Radial A) (I) : s.Radial (s.piece I A) :=
  (s.radial_region _).inf h

lemma Radial.piece_eq (h : s.Radial A) (I) :
    s.piece I A = push (s.cut I) A := by
  refine le_antisymm (part_le_iff.mp ?_) (push_mem_iff.mpr fun _ _ hx ↦
    piece_mem.mpr ⟨s.here_cut ..,h.cut _ hx⟩)
  intro U x hx
  obtain ⟨hl,hr⟩ := piece_mem.mp hx
  rw [← hl.eq,part_push]
  exact Part.mem_image _ hr

lemma piece_iSup {ι : Sort*} {A : ι → Subobject s.X} (h : ∀ i, s.Radial (A i)) (I) :
    s.piece I (⨆ i, A i) = ⨆ i, s.piece I (A i) := by
  rw [(Radial.iSup h).piece_eq,push_iSup]
  simp_rw [fun i ↦ (h i).piece_eq I]

lemma separate (ha : A ≤ s.region I) (hb : B ≤ s.region J)
    (e : I.hi ≤ J.lo) : A ⊓ B = ⊥ := by
  apply bot_unique
  rw [← part_le_iff,part_inf,part_bot]
  intro U x hx
  exact (region_mem.mp (part_mono ha hx.1)).zero (region_mem.mp (part_mono hb hx.2)) e

lemma Radial.split (h : s.Radial A) (hs : I.Split J K) :
    s.piece I A = s.piece J A ⊔ s.piece K A := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ (s.region_mono hs.inl))
    (inf_le_inf_right _ (s.region_mono hs.inr)))
  rw [h.piece_eq,h.piece_eq,h.piece_eq]
  have e : s.cut I = s.cut J + s.cut K := by simp only [Radiant.cut,hs.left,hs.mid,hs.right]; abel
  rw [e]
  exact push_add_le ..

lemma Radial.size_split (h : s.Radial A) (hs : I.Split J K)
    (hf : esize (s.piece I A) ≠ ∞) :
    rsize (s.piece I A) = rsize (s.piece J A) + rsize (s.piece K A) := by
  rw [h.split hs] at hf ⊢
  rw [← rsize_modular (roof_down le_sup_left hf) (roof_down le_sup_right hf),
    separate (A := s.piece J A) (B := s.piece K A) inf_le_left inf_le_left hs.mid.le, rsize_bot,zero_add]

/-- A finite-mass assignment of cuts on bands. -/
structure Flows (s : Radiant Q) (F : Span → Subobject s.X) : Prop where
  radial (I : Span) : s.Radial (F I)
  finite (I : Span) : esize (F I) ≠ ∞
  restrict {I J : Span} : I ≤ J → s.piece I (F J) = F I

namespace Flows

variable {F G : Span → Subobject s.X}

lemma support (h : s.Flows F) (I) : F I ≤ s.region I := by
  rw [← h.restrict (le_refl I)]
  exact inf_le_left

lemma mono (h : s.Flows F) : Monotone F :=
  fun _ _ e ↦ (h.restrict e).ge.trans piece_below

lemma size_split (h : s.Flows F) (hs : I.Split J K) :
    rsize (F I) = rsize (F J) + rsize (F K) := by
  simpa only [h.restrict le_rfl,h.restrict hs.inl,h.restrict hs.inr] using
    (h.radial I).size_split hs (roof_down piece_below (h.finite I))

lemma inf (h : s.Flows F) (g : s.Flows G) :
    s.Flows (fun I ↦ F I ⊓ G I) where
  radial _ := (h.radial _).inf (g.radial _)
  finite _ := roof_down inf_le_left (h.finite _)
  restrict ij := by
    rw [← h.restrict ij,← g.restrict ij]
    simp only [piece]
    ac_rfl

lemma patch (h : s.Flows F) (I) :
    s.piece I (⨆ J, F J) = F I := by
  rw [piece_iSup h.radial]
  refine le_antisymm (iSup_le fun J => ?_)
    (le_iSup_of_le I (h.restrict le_rfl).ge)
  obtain ⟨K,i,j⟩ := exists_ge_ge I J
  exact (s.piece_mono _ (h.mono j)).trans (h.restrict i).le

lemma play (h : s.Flows F) (I J) : push (s.cut I) (F J) ≤ F I := by
  rw [← h.patch I, (Radial.iSup h.radial).piece_eq]
  exact push_mono _ (le_iSup F J)

lemma of_split
    (fin : ∀ I, esize (F I) ≠ ∞)
    (supp : ∀ I, F I ≤ s.region I)
    (mon : Monotone F)
    (split : ∀ ⦃I J K : Span⦄, I.Split J K → F I = F J ⊔ F K) :
    s.Flows F := by
  have rad I : s.Radial (F I) := by
    intro a
    have left {J : Span} (k : J.hi ≤ a) (j : J ≤ I) :
        push (s.low a) (F J) ≤ F I := by
      refine push_mem_iff.mpr fun _ x hx => ?_
      rw [((region_mem.mp (part_mono (supp _) hx)).below.mono k).eq]
      exact part_mono (mon j) hx
    have right {J : Span} (k : a ≤ J.lo) : push (s.low a) (F J) ≤ F I := by
      refine push_mem_iff.mpr fun _ x hx => ?_
      rw [((region_mem.mp (part_mono (supp _) hx)).above.mono k).eq]
      simp
    rcases le_total I.hi a with h|h
    · exact left h le_rfl
    rcases le_total a I.lo with k|k
    · exact right k
    have e : I.Split ⟨_,_,I.pos,k⟩ ⟨_,_,I.pos.trans_le k,h⟩ := ⟨rfl,rfl,rfl⟩
    conv_lhs => rw [split e,push_sup]
    exact sup_le (left le_rfl e.inl) (right le_rfl)
  refine ⟨rad,fin,?_⟩
  intro I J ij
  refine le_antisymm ?_ (le_inf (supp _) (mon ij))
  let X : Span := ⟨_,_,J.pos,ij.1⟩
  let Y : Span := ⟨_,_,I.hip,ij.2⟩
  let M : Span := ⟨_,_,J.pos,ij.1.trans I.valid⟩
  have e : J.Split M Y := ⟨rfl,rfl,rfl⟩
  have f : M.Split X I := ⟨rfl,rfl,rfl⟩
  rw [(rad _).piece_eq,split e,split f,push_sup,push_sup]
  simp only [← (rad _).piece_eq]
  refine sup_le (sup_le ?_ piece_below) ?_
  · rw [piece,inf_comm,separate (supp _) le_rfl (show X.hi ≤ I.lo from le_rfl)]
    exact bot_le
  · rw [piece,separate le_rfl (supp _) (show I.hi ≤ Y.lo from le_rfl)]
    exact bot_le

end Flows

/-- Bilinear inclusion. -/
def Product (s : Radiant Q) (A B C : Subobject s.X) : Prop :=
  ∀ ⦃U⦄ ⦃x y : s.X U⦄, A.part x → B.part y → C.part (x*y)

namespace Product
variable {C A' B' C' : Subobject s.X}

lemma symm (p : s.Product A B C) : s.Product B A C :=
  fun _ x y hx hy ↦ mul_comm y x ▸ p hy hx

lemma mono (p : s.Product A B C) (a : A' ≤ A) (b : B' ≤ B) (c : C ≤ C') :
    s.Product A' B' C' :=
  fun _ _ _ hx hy ↦ part_mono c (p (part_mono a hx) (part_mono b hy))

lemma up (p : s.Product A B C) (c : C ≤ C') : s.Product A B C' := p.mono le_rfl le_rfl c

lemma adjoint (B C : Subobject s.X) :
    ∃ D : Subobject s.X, ∀ A, s.Product A B C ↔ A ≤ D := by
  let d : s.X.Part := {
    has := fun {U} x ↦ ∀ ⦃V⦄ (f : V ⟶ U) ⦃y⦄, B.part y → C.part (s.X.res f x * y)
    zero := by intros; simp
    res := fun f hx _ g y hy ↦ by simpa using hx (g ≫ f) hy
    of_loc := by
      intro U x hx V f y hy
      refine C.part.of_loc ((hx.res f).mono ?_)
      intro W g hg
      rw [s.res_mul]
      simpa using hg (𝟙 W) (B.part.res g hy)
  }
  have hd : d.IsGroup := {
    add := fun _ _ _ hx hz _ f y hy ↦ by
      rw [s.X.res_add,add_mul]; exact C.isGroup_part.add (hx f hy) (hz f hy)
    neg := fun _ _ hx _ f y hy ↦ by
      rw [s.X.res_neg,neg_mul]; exact C.isGroup_part.neg (hx f hy)
  }
  refine ⟨hd.subobject, fun A ↦ ?_⟩
  rw [← part_le_iff,hd.part_subobject]
  exact ⟨fun h _ _ hx _ f _ hy ↦ h (A.part.res f hx) hy,
    fun h _ _ _ hx hy ↦ by simpa using h hx (𝟙 _) hy⟩

lemma iSup {ι : Sort*} {A : ι → Subobject s.X} (p : ∀ i, s.Product (A i) B C) :
    s.Product (⨆ i, A i) B C := by
  obtain ⟨D,h⟩ := adjoint B C
  exact (h _).mpr (iSup_le fun i ↦ (h _).mp (p i))

lemma push (p : s.Product A B C) (f : s.X ⟶ s.X)
    (hf : ∀ ⦃V⦄ (x y : s.X V), f (x*y) = f x * y) :
    s.Product (push f A) B (push f C) := by
  intro U x y hx hy
  rw [part_push,Part.image_apply] at hx ⊢
  apply hx.mono
  rintro V g ⟨z,hz,e⟩
  exact ⟨_,p hz (B.part.res g hy), by rw [hf,e,s.res_mul]⟩

end Product

end Radiant

/-! ## Joint intersections -/

def joint {S : Type*} {X : Q.RAb} (A : Subobject X) (B : S → Subobject X)
    (D : Finset S) : Subobject X := A ⊓ ⨅ i ∈ D, B i

variable {S : Type*} {X : Q.RAb} {A A' : Subobject X} {B B' : S → Subobject X} {D : Finset S}

lemma joint_base : joint A B D ≤ A := inf_le_left

lemma joint_ret {i} (hi : i ∈ D) : joint A B D ≤ B i :=
  inf_le_right.trans (iInf₂_le i hi)

lemma le_joint {C} (a : C ≤ A) (b : ∀ i ∈ D, C ≤ B i) : C ≤ joint A B D :=
  le_inf a (le_iInf₂ b)

lemma joint_mono (a : A ≤ A') (b : ∀ i ∈ D, B i ≤ B' i) : joint A B D ≤ joint A' B' D :=
  le_joint (joint_base.trans a) (fun i hi ↦ (joint_ret hi).trans (b i hi))

lemma joint_empty : joint A B ∅ = A := by simp [joint]

lemma joint_single {i} : joint A B {i} = A ⊓ B i := by simp [joint]

lemma joint_insert [DecidableEq S] {i} :
    joint A B (insert i D) = joint A B D ⊓ B i := by
  simp [joint,iInf_or,iInf_inf_eq]
  ac_rfl

lemma joint_mem {U} {x : X U} :
    (joint A B D).part x ↔ A.part x ∧ ∀ i ∈ D, (B i).part x := by
  simp [joint,part_inf,part_iInf]

lemma joint_limit {ι : Type*} {a : ι → Subobject X}
    {b : ι → S → Subobject X} :
    joint (⨅ t, a t) (fun i ↦ ⨅ t, b t i) D = ⨅ t, joint (a t) (b t) D := by
  refine le_antisymm (le_iInf fun _ ↦ joint_mono (iInf_le ..) (fun _ _ ↦ iInf_le ..)) ?_
  exact le_joint (iInf_mono fun _ ↦ joint_base) (fun _ hi ↦ iInf_mono fun _ ↦ joint_ret hi)

namespace Radiant
variable {s : Radiant Q} {a : Subobject s.X} {b : S → Subobject s.X}

lemma Radial.joint (ha : s.Radial a) (hb : ∀ i ∈ D, s.Radial (b i)) :
    s.Radial (Entropy.joint a b D) :=
  ha.inf (Radial.iInf fun i ↦ Radial.iInf (hb i))

lemma piece_limit {ι : Type*} [Nonempty ι] {a : ι → Subobject s.X} (I) :
    s.piece I (⨅ t, a t) = ⨅ t, s.piece I (a t) := by
  simp [piece,iInf_inf_eq]

lemma piece_joint (I) :
    s.piece I (joint a b D) = joint (s.piece I a) (fun i ↦ s.piece I (b i)) D := by
  refine le_antisymm (le_joint (s.piece_mono _ joint_base)
    (fun _ h ↦ s.piece_mono _ (joint_ret h))) ?_
  exact le_inf (joint_base.trans inf_le_left) (joint_mono piece_below (fun _ _ ↦ piece_below))

lemma Flows.joint {a : Span → Subobject s.X} {b : S → Span → Subobject s.X}
    (ha : s.Flows a) (hb : ∀ i, s.Flows (b i)) :
    s.Flows (fun I ↦ Entropy.joint (a I) (fun i ↦ b i I) D) where
  radial _ := (ha.radial _).joint (fun _ _ ↦ (hb _).radial _)
  finite _ := roof_down joint_base (ha.finite _)
  restrict h := by simp_rw [piece_joint,ha.restrict h,fun i ↦ (hb i).restrict h]

end Radiant

open Filter Topology
variable [Length.Complete (LengthInf.Fin Q.RAb)] {ι : Type*} [Nonempty ι]

lemma rsize_iInf {f : ι → Subobject X} (hd : Directed (· ≥ ·) f)
    (b : ∀ i, f i ≤ A) (fin : esize A ≠ ∞) :
    rsize (⨅ i, f i) = ⨅ i, rsize (f i) := by
  let F (i) : UnderRoof (⟨A,fin⟩ : Roof X) := ⟨f i,b i⟩
  simpa only [UnderRoof.size_eq,UnderRoof.cut_iInf] using! size_iInf (f := F) hd

lemma rsize_left {f : ℝ → Subobject X} (anti : Antitone f)
    (b : ∀ t, f t ≤ A) (fin : esize A ≠ ∞)
    {t} (left : f t = ⨅ u : Set.Iio t, f u)
    {κ : Type*} {l : Filter κ} {g : κ → ℝ}
    (hg : Tendsto g l (𝓝 t)) (he : ∀ᶠ i in l, g i ≤ t) :
    Tendsto (fun i ↦ rsize (f (g i))) l (𝓝 (rsize (f t))) := by
  have a : Antitone (fun u : Set.Iio t ↦ f u) := fun _ _ h ↦ anti h
  apply tendsto_order.2
  constructor
  · exact fun x h ↦ he.mono fun _ e ↦ h.trans_le
      (rsize_mono (anti e) (roof_down (b _) fin))
  · intro x h
    rw [left,rsize_iInf a.directed_ge (fun _ ↦ b _) fin] at h
    obtain ⟨u,hu⟩ := exists_lt_of_ciInf_lt h
    exact (hg.eventually (lt_mem_nhds u.2)).mono fun _ e ↦
      (rsize_mono (anti e.le) (roof_down (b _) fin)).trans_lt hu

end BSD.P2.Grid.Entropy

end OAI.NumberTheory.BirchSwinnertonDyer
