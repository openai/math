module
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DropFace.DropFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBigCube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialCell
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pocket: the cell-row lemma

Block version on the ordinary simplex of any subset of vertices.
Show the bill for a filtration (on the face diagram) covers its
cohomology on any large enough block. Using `Slice`:
if a piece has two free vertices there, it is acyclic, by reducing
to squares; otherwise it's supported at the top two degrees,
with at most a single face per degree (in facing a nonzero
cohomology here).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Solver

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Ordinary cochain grading, starting in degree zero. -/
abbrev shape (V : Finset ℝ) := (simplex V).offset (-1)

variable {C : Type*} [Category* C] [Abelian C] {V : Finset ℝ}

/-- Subblock. -/
abbrev Block (V : Finset ℝ) := {B : Finset ℝ // B ⊆ V}

def full (V : Finset ℝ) : Block V := ⟨V,Finset.Subset.rfl⟩

/-- The block cochain functor. -/
def block (B : Block V) : (Faces V ⥤ C) ⥤ CochainComplex C ℤ :=
  (Functor.whiskeringLeft ..).obj (simplexFaceMap B.prop).functor ⋙ (shape B.val).cochainFunctor

instance (B : Block V) : PreservesFiniteLimits (block (C := C) B) :=
  comp_preservesFiniteLimits _ _
instance (B : Block V) : PreservesFiniteColimits (block (C := C) B) :=
  comp_preservesFiniteColimits _ _

abbrev into (B : Block V) : Faces B.val ⥤ Faces V :=
  (simplexFaceMap B.prop).functor

def Block.erase (B : Block V) (z : ℝ) : Block V :=
  ⟨_,(Finset.erase_subset z _).trans B.prop⟩

section Block

variable (B : Block V) {z : ℝ} (hz : z ∈ B.val) {F : Faces V ⥤ C}

lemma block_zero (h : ∀ s : Faces V, s.val ⊆ B.val → IsZero (F.obj s)) :
    IsZero ((block B).obj F) :=
  (shape B.val).cochainFunctor.map_isZero
    ((into B ⋙ F).isZero_iff.mpr fun s => h _ s.prop.1)

namespace Slice

open DropFace

private abbrev highBlock (B : Block V) (z) (F : Faces V ⥤ C) :=
  (high (-1) B.val z).cochainPart.obj (into B ⋙ F)

include hz

private lemma splitSES (F : Faces V ⥤ C) :
    ∃ (i : highBlock B z F ⟶ (block B).obj F)
      (p : (block B).obj F ⟶ (block (B.erase z)).obj F), IsSES i p :=
  ⟨_,_,(decomp (.erase hz) (-1)).ses (into B ⋙ F)⟩

private lemma supported (off : ∀ s : Faces V, z ∉ s.val → IsZero (F.obj s)) :
    Nonempty ((block B).obj F ≅ highBlock B z F) := by
  obtain ⟨i,p,e⟩ := splitSES B hz F
  have := e.isIso_f_iff.mpr (block_zero (B.erase z) fun s h => off s fun hs =>
    Finset.notMem_erase _ _ (h hs))
  exact ⟨(asIso i).symm⟩

/-- Delete one vertex. `F` gives the marked upper complex. -/
lemma marked {G : Faces V ⥤ C} (off : ∀ s : Faces V, z ∉ s.val → IsZero (F.obj s))
    (f : F ⟶ G) (hf : ∀ s : Faces V, z ∈ s.val → IsIso (f.app s)) :
    ∃ (i : (block B).obj F ⟶ (block B).obj G)
      (p : (block B).obj G ⟶ (block (B.erase z)).obj G), IsSES i p := by
  obtain ⟨e⟩ := supported B hz off
  let g := (high (-1) B.val z).pullMap (Functor.whiskerLeft (into B) f)
  have : IsIso g := (NatTrans.isIso_iff_isIso_app _).mpr fun s => hf _ s.prop
  let u : (block B).obj F ≅ highBlock B z G :=
    e ≪≫ (cell (-1) B.val z).cochainFunctor.mapIso (asIso g)
  obtain ⟨i,p,h⟩ := splitSES B hz G
  exact ⟨u.hom ≫ i,p,h.of_iso u.symm (.refl _) (.refl _) (by simp) (by simp)⟩

/-- When supported on faces through `z`, compute via a cube. -/
lemma anchored (off : ∀ s : Faces V, z ∉ s.val → IsZero (F.obj s)) :
    ∃ u : Subsets (B.val.erase z) ⥤ Faces V,
      (∀ t, (u.obj t).val = insert z t.val) ∧
      Nonempty ((block B).obj F ≅ (cubeFr (B.val.erase z)).cochain (u ⋙ F)) := by
  obtain ⟨e⟩ := supported B hz off
  let r := relabel (.erase hz) (-1)
  let g := high (-1) B.val z
  refine ⟨r.functor ⋙ g.functor ⋙ into B, fun _ => rfl,⟨?_⟩⟩
  exact e ≪≫ (shiftFunctorZero _ ℤ).symm.app _ ≪≫
    (r.cochainIso (g.pull (into B ⋙ F))).symm

end Slice
end Block

section Pair

variable {i j : ℝ}

private lemma relabel (h : i < j) :
    ∃ r : Cell.FaceMap (cube Bool) (cubeFr {i,j}), Function.Bijective r ∧
      (r ∅).val = ∅ ∧ (r {false}).val = {i} ∧
      (r {true}).val = {j} ∧ (r Finset.univ).val = {i,j} := by
  let e : Bool ↪o ℝ := OrderEmbedding.ofStrictMono (fun b => if b then j else i) (by
    rintro (_|_) (_|_) hl <;> first | exact h | revert hl; exact fun hl => absurd hl (by decide))
  have top : Finset.univ.map e.toEmbedding = {i,j} := by
    rw [show Finset.univ = ({false,true} : Finset Bool) by decide,Finset.map_insert,Finset.map_singleton]
    rfl
  let f (t : Finset Bool) : Subsets ({i,j} : Finset ℝ) :=
    ⟨t.map _, (Finset.map_subset_map.mpr (Finset.subset_univ t)).trans top.le⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => Finset.map_injective _ (congrArg Subtype.val h),fun s => ?_⟩
    obtain ⟨t,-,eq⟩ := Finset.subset_map_iff.mp (s.prop.trans top.ge)
    exact ⟨t,Subtype.ext eq.symm⟩
  let iso : _ ≃o _ := { Equiv.ofBijective f bij with map_rel_iff' := Finset.map_subset_map }
  refine ⟨.ofOrderIso iso ?_ (fun s t => (FaceBig.inc_map e s t).symm),bij,Finset.map_empty _,
    Finset.map_singleton e.toEmbedding _,Finset.map_singleton e.toEmbedding _,top⟩
  exact fun s => (congrArg _ (Finset.card_map ..)).symm

variable {r : Finset ℝ} {F : Faces V ⥤ C}
  (off : ∀ s : Faces V, ¬r ⊆ s.val → IsZero (F.obj s))
  (sq : TwoFree r F.obj F.map)
  (h : i < j) (hi : i ∉ r) (hj : j ∉ r)

include off sq h hi hj

private lemma pair (b : Finset ℝ) (bi : i ∉ b) (bj : j ∉ b)
    (u : Subsets ({i,j} : Finset ℝ) ⥤ Faces V)
    (hu : ∀ t, (u.obj t).val = t.val ∪ b) :
    ((cubeFr {i,j}).cochain (u ⋙ F)).Acyclic := by
  by_cases live : r ⊆ b
  case neg =>
    have zero : IsZero (u ⋙ F) := (Functor.isZero_iff _).mpr fun t =>
      off _ (fun sub => live fun x hx => by
        rw [hu] at sub
        refine (Finset.mem_union.mp (sub hx)).resolve_left fun hx' => ?_
        rcases Finset.mem_insert.mp (t.prop hx') with rfl|e
        · exact hi hx
        · exact hj ((Finset.mem_singleton.mp e) ▸ hx))
    exact HomologicalComplex.acyclic_of_isZero _ ((cubeFr _).cochainFunctor.map_isZero zero)
  obtain ⟨k,bij,l,m,n,p⟩ := relabel h
  have := k.isIso_res bij (u ⋙ F)
  rw [(QRel.iso (asIso (k.res _))).acyclic, P2.Square.acyclic_iff]
  let d s := u.obj (k s)
  have base : (d ∅).val = b := by rw [hu,l,Finset.empty_union]
  let v := k.functor ⋙ u
  have good := sq i j h.ne (d ∅) (d {false}) (d {true}) (d Finset.univ)
    (by rwa [base]) (by rwa [base]) (by rwa [base])
    (by rw [base,hu,m,Finset.singleton_union])
    (by rw [base,hu,n,Finset.singleton_union])
    (by rw [hu,hu,p,n,Finset.insert_union])
    (v.map (P2.Square.fst false)) (v.map (P2.Square.fst true))
    (v.map (P2.Square.snd false)) (v.map (P2.Square.snd true))
  exact ⟨good.toIsPullback,good.toIsPushout⟩

private lemma by_slices {B : Finset ℝ} (sub : {i,j} ⊆ B)
    (b : Finset ℝ) (bi : i ∉ b) (bj : j ∉ b)
    (u : Subsets B ⥤ Faces V)
    (hu : ∀ t, (u.obj t).val = t.val ∪ b) :
    ((cubeFr B).cochain (u ⋙ F)).Acyclic := by
  induction sub using DropFace.induction generalizing b with
  | base => exact pair off sq h hi hj b bi bj u hu
  | step B L z s sub ih =>
    have ne : z ∉ ({i,j} : Finset ℝ) := fun hz => s.notMem (sub hz)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    refine (s.direction.cochainLES (u ⋙ F)).acyclic₁ ?_ ?_
    · refine ih (insert z b) (by simp [Ne.symm ne.1,bi]) (by simp [Ne.symm ne.2,bj])
        (s.top.monotone.functor ⋙ u) ?_
      intro t
      change (u.obj (s.top t)).val = _
      rw [hu,s.top_val,Finset.insert_union,Finset.union_insert]
    · exact ih b bi bj (s.bottom.monotone.functor ⋙ u) (fun t => hu _)

omit h hi hj

/-- Cancellation with two free vertices, on a piece. -/
theorem cancel (mandatory : r.Nonempty) (B : Block V)
    (free : 1 < (B.val \ r).card) : ((block B).obj F).Acyclic := by
  obtain ⟨z,hz⟩ := mandatory
  have offz (s : Faces V) (hs : z ∉ s.val) := off s fun rs => hs (rs hz)
  by_cases zb : z ∈ B.val
  case neg =>
    exact HomologicalComplex.acyclic_of_isZero _
      (block_zero B fun s sub => offz s fun hs => zb (sub hs))
  obtain ⟨u,hu,⟨e⟩⟩ := Slice.anchored B zb offz
  rw [(QRel.iso e).acyclic]
  obtain ⟨i,hi,j,hj,h⟩ : ∃ i ∈ B.val \ r, ∃ j ∈ B.val \ r, i < j := by
    obtain ⟨i,hi,j,hj,n⟩ := Finset.one_lt_card.mp free
    exact n.lt_or_gt.elim (fun l => ⟨_,hi,_,hj,l⟩) (fun l => ⟨_,hj,_,hi,l⟩)
  rw [Finset.mem_sdiff] at hi hj
  have ni : i ≠ z := by rintro rfl; exact hi.2 hz
  have nj : j ≠ z := by rintro rfl; exact hj.2 hz
  exact by_slices off sq h hi.2 hj.2
    (by simp [Finset.insert_subset_iff,ni,nj,hi,hj])
    {z} (by simpa) (by simpa) u fun t => by rw [hu,Finset.union_singleton]

end Pair

variable (B : Block V)

/-- Cohomology functor on a block. -/
abbrev co (i : ℤ) : (Faces V ⥤ C) ⥤ C :=
  block B ⋙ HomologicalComplex.homologyFunctor _ _ i

lemma gap {i} (F : Faces V ⥤ C)
    (off : ∀ s : Faces V, s.val ⊆ B.val → (s.val.card : ℤ) - 1 = i → IsZero (F.obj s)) :
    IsZero (((block B).obj F).X i) :=
  (IsZero.iff_id_eq_zero _).mpr ((shape B.val).π_ext (into B ⋙ F)
    (fun s hs => (off _ s.prop.1 (by rw [sub_eq_add_neg]; exact hs)).eq_of_tgt ..))

lemma gap_co {i} (F : Faces V ⥤ C)
    (h : IsZero (((block B).obj F).X i)) :
    IsZero ((co B i).obj F) :=
  (HomologicalComplex.ExactAt.of_isZero h).isZero_homology

lemma high {i} (F : Faces V ⥤ C) (hi : B.val.card ≤ (i : ℤ)) : IsZero ((co B i).obj F) :=
  gap_co B F (gap B F (fun _ hs eq => by have := Finset.card_le_card hs; omega))

variable [PartialLength C]

/-- Face finiteness. -/
def Cheap (F : Faces V ⥤ C) : Prop := ∀ s, FinLen (F.obj s)

/-- Cohomology on every block is concentrated at the top two.
At paid stages terms are finite and cohomology is small near full size. -/
structure Charge (paid : Prop) (F : Faces V ⥤ C) (x : ℝ) : Prop where
  low (B : Block V) (i) : i < (B.val.card : ℤ) - 2 → IsZero ((co B i).obj F)
  cheap : paid → Cheap F
  fee : paid → ∀ B : Block V, V.card ≤ B.val.card + 5 → ∀ i, flen ((co B i).obj F) ≤ x

variable {P Q : Prop} {x y : ℝ}
  {A F G : Faces V ⥤ C} {f : A ⟶ F} {g : F ⟶ G}

lemma Cheap.term (h : Cheap F) (i) : FinLen (((block B).obj F).X i) :=
  .cell (shape _) (into B ⋙ F) (fun _ => h _) i

lemma Cheap.fin (h : Cheap F) (i) : FinLen ((co B i).obj F) :=
  .homology ((block B).obj F) (h.term B) i

lemma triangle {U X Y : C} {a : U ⟶ X} {b : X ⟶ Y}
    (e : ExactPair a b) (u : FinLen U) (x : FinLen X) (y : FinLen Y) :
    flen X ≤ flen U + flen Y :=
  (flen_exact e.exact u x y).le.trans (add_le_add
    (flen_le_of_epi (factorThruImage a) u (u.image a x))
    (flen_le_of_mono (image.ι b) (x.image b y) y))

namespace Charge

lemma zero (h : IsZero F) : Charge P F 0 where
  low B i _ := (co B i).map_isZero h
  cheap _ s := .of_isZero (F.isZero_iff.mp h s)
  fee _ B _ i := (flen_of_isZero ((co B i).map_isZero h)).le

lemma mono (h : Charge P F x) (le : P → x ≤ y) : Charge P F y :=
  ⟨h.low,h.cheap,fun p B hb i => (h.fee p B hb i).trans (le p)⟩

lemma paid (h : Charge P F x) (w : Q → P) : Charge Q F x :=
  ⟨h.low,h.cheap ∘ w,h.fee ∘ w⟩

lemma extension (e : IsSES f g) (a : Charge P A x) (b : Charge P G y) :
    Charge P F (x+y) := by
  have hc p : Cheap F := fun s =>
    .X₂ (e.app s).shortExact (a.cheap p s) (b.cheap p s)
  exact {
    low B i l := (e.map (block B)).les.isZero₂ i (a.low B i l) (b.low B i l)
    cheap := hc
    fee p B hb i := (triangle ((e.map (block B)).les.exact₂ i)
      ((a.cheap p).fin B i) ((hc p).fin B i) ((b.cheap p).fin B i)).trans
        (add_le_add (a.fee p B hb i) (b.fee p B hb i))
  }

lemma sub (e : IsSES f g) (a : Charge P G x) (b : Charge P F y) :
    Charge P A (x+y) := by
  have hc p : Cheap A := fun s =>
    .X₁ (e.app s).shortExact (b.cheap p s) (a.cheap p s)
  exact {
    low B i l := (e.map (block B)).les.isZero₁ i (a.low B (i-1) (by omega)) (b.low B i l)
    cheap := hc
    fee p B hb i := (triangle ((e.map (block B)).les.exact₁' (i-1) i (by omega))
      ((a.cheap p).fin B _) ((hc p).fin B i) ((b.cheap p).fin B i)).trans
        (add_le_add (a.fee p B hb _) (b.fee p B hb i))
  }

lemma of_kernel [Epi g] (ek : Nonempty (A ≅ kernel g)) (a : Charge P G x) (b : Charge P F y) :
    Charge P A (x+y) := by
  obtain ⟨ek⟩ := ek
  apply sub (f := ek.hom ≫ kernel.ι g) (g := g) _ a b
  exact (IsSES.kernel g).of_iso ek.symm (.refl _) (.refl _) (by simp) (by simp)

lemma total (h : Charge P F x) (p : P) (hb : V.card ≤ B.val.card + 5) (I : Finset ℕ) :
    ∑ i ∈ I, flen ((co B i).obj F) ≤ 2*x := by
  -- Count only the two top degrees, even on small blocks.
  let lo := B.val.card - 2
  let hi := lo + 1
  let top := ({lo,hi} : Finset ℕ)
  calc
    _ ≤ ∑ i ∈ I ∪ top, flen ((co B i).obj F) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => flen_nonneg _)
    _ = ∑ i ∈ top, flen ((co B i).obj F) := by
      refine (Finset.sum_subset Finset.subset_union_right (fun i _ o => flen_of_isZero ?_)).symm
      simp only [top,Finset.mem_insert,Finset.mem_singleton] at o
      by_cases l : (i : ℤ) < B.val.card - 2
      · exact h.low B _ l
      exact high B F (by omega)
    _ ≤ _ := by
      rw [Finset.sum_pair (by omega : lo ≠ hi),two_mul]
      exact add_le_add (h.fee p B hb _) (h.fee p B hb _)

end Charge

section Piece

variable {r : Finset ℝ}
  (off : ∀ s : Faces V, ¬r ⊆ s.val → IsZero (F.obj s))
  (sq : TwoFree r F.obj F.map) (ne : r.Nonempty)

omit [PartialLength C] in
include off sq ne in
private lemma witness (i : ℤ) (nz : ¬IsZero ((co B i).obj F)) :
    B.val.card ≤ r.card + 1 ∧
    ∃ s : Faces B.val, r ⊆ s.val ∧ (s.val.card : ℤ) - 1 = i := by
  have few : (B.val \ r).card ≤ 1 :=
    le_of_not_gt fun free => nz ((cancel off sq ne B free) i).isZero_homology
  constructor
  · have := Finset.card_le_card_sdiff_add_card (s := B.val) (t := r)
    omega
  · by_contra none
    exact nz (gap_co B F (gap B F (fun s hs e =>
      off s (fun rs => none ⟨⟨_,hs,s.prop.2⟩,rs,e⟩))))

private lemma eq_face (few : B.val.card ≤ r.card + 1)
    {s t : Faces B.val} (rs : r ⊆ s.val) (rt : r ⊆ t.val)
    (eq : s.val.card = t.val.card) : s = t := by
  apply Subtype.ext
  by_cases small : s.val.card ≤ r.card
  · rw [← Finset.eq_of_subset_of_card_le rs small,
      ← Finset.eq_of_subset_of_card_le rt (by omega)]
  · rw [Finset.eq_of_subset_of_card_le s.prop.1 (by omega),
      Finset.eq_of_subset_of_card_le t.prop.1 (by omega)]

end Piece

/-- The cell-row estimate before summing over states. -/
theorem charge (bill : Bill P F x) : Charge P F x := by
  induction bill with
  | zero h => exact .zero h
  | mono _ w ih => exact ih.mono w
  | extension e _ _ a b => exact .extension e a b
  | piece F r x ne off sq cheap nn le =>
    change P → Cheap F at cheap
    refine ⟨?_,cheap,?_⟩
    · intro B i hi
      by_contra nz
      obtain ⟨few,s,rs,deg⟩ := witness B off sq ne i nz
      have := Finset.card_le_card rs
      omega
    · intro p B hb i
      by_cases z : IsZero ((co B i).obj F)
      · rw [flen_of_isZero z]
        exact nn p
      obtain ⟨few,s,rs,deg⟩ := witness B off sq ne i z
      let f : ((block B).obj F).X i ⟶ F.obj ((into B).obj s) :=
        (shape B.val).π (into B ⋙ F) i s
      have : Mono f := by
        refine ⟨fun _ _ eq => (shape B.val).π_ext (into B ⋙ F) (fun t ht => ?_)⟩
        change (t.val.card : ℤ) + -1 = i at ht
        by_cases rt : r ⊆ t.val
        · obtain rfl := eq_face B few rs rt (by omega)
          exact eq
        · exact (off _ rt).eq_of_tgt ..
      refine le_trans ?_ ((flen_le_of_mono f ((cheap p).term B i) (cheap p _)).trans
        (le p (by omega) _))
      rw [flen_term _ ((cheap p).term B)]
      exact (le_add_of_nonneg_right (flen_nonneg _)).trans (le_add_of_nonneg_right (flen_nonneg _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Solver
