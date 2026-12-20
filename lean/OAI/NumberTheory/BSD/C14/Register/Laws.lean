module

public import OAI.NumberTheory.BSD.C03.Nary
public import OAI.NumberTheory.BSD.C14.Register.Operator
public import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Frame calculus

Frame laws (including associativity, braiding etc.) as equalities
of frames, thus applicable on arbitrary mixed cuts and flags.
Oriented so the left side has *no* support cast (unless a law for
casts). For example, on lifted flags:
`rw [Generic.tens_assoc ..., Generic.cast_lift, Generic.pre_lift]`.
-/

public section
namespace OAI.NumberTheory.BSD.C14.Frames
open ShaFiniteness Stage Obj
open scoped Across

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {S T U S' T' : Sites A}

namespace Generic
variable {X Y Z X' Y' : A.G.Obj} (f : F.Generic X S)

/-! ### Precomposition -/

theorem pre_refl : f.pre (.refl _) = f := by
  apply Generic.ext
  rw [coord_pre, Iso.refl_trans]

theorem pre_pre (e : Y ≅ₒ X) (i : Z ≅ₒ Y) :
    (f.pre e).pre i = f.pre (i.trans e) := by
  apply Generic.ext
  rw [coord_pre, coord_pre, coord_pre, Iso.trans_assoc]

theorem rename_pre (e : Y ≅ₒ X) (r) :
    (f.pre e).rename r = (f.rename r).pre e := by
  apply Generic.ext
  rw [coord_rename, coord_pre, coord_pre, coord_rename, Iso.trans_assoc]

theorem cast_pre (e : Y ≅ₒ X) (h : S = T) :
    (f.pre e).cast h = (f.cast h).pre e := by
  subst T; rw [cast_self, cast_self]

theorem tens_pre (g : F.Generic Y T) (e : X' ≅ₒ X) (i : Y' ≅ₒ Y) (d) :
    (f.pre e).tens (g.pre i) d = (f.tens g d).pre (e.tens i) := by
  apply Generic.ext
  simp only [coord_tens, coord_pre, Word.pair]
  rw [Iso.trans_tens, Iso.trans_assoc]

theorem tens_pre_left (g : F.Generic Y T) (e : X' ≅ₒ X) (d) :
    (f.pre e).tens g d = (f.tens g d).pre (e.tens (.refl _)) := by
  rw [← tens_pre, pre_refl]

theorem tens_pre_right (g : F.Generic Y T) (i : Y' ≅ₒ Y) (d) :
    f.tens (g.pre i) d = (f.tens g d).pre ((Iso.refl _).tens i) := by
  rw [← tens_pre, pre_refl]

theorem pre_eq_iff {g : F.Generic Y S} (e : Y ≅ₒ X) :
    f.pre e = g ↔ e = g.iso f := by
  constructor
  · rintro rfl
    rw [iso, coord_pre, Iso.trans_assoc, Iso.trans_symm, Iso.trans_refl]
  · rintro rfl; exact g.pre_iso f

theorem pre_eq_iff_eq_pre_symm {g : F.Generic Y S} (e : Y ≅ₒ X) :
    f.pre e = g ↔ f = g.pre e.symm := by
  constructor
  · rintro rfl; rw [pre_pre, Iso.symm_trans_self, pre_refl]
  · rintro rfl; rw [pre_pre, Iso.trans_symm, pre_refl]

/-! ### Casts -/

theorem cast_cast (h : S = T) (k : T = U) :
    (f.cast h).cast k = f.cast (h.trans k) := by subst T; rw [cast_self]

theorem cast_eq_iff_eq_cast {g : F.Generic X T} (h : S = T) :
    f.cast h = g ↔ f = g.cast h.symm := by subst T; rw [cast_self, cast_self]

theorem rename_cast (h : S = T) (r) :
    (f.cast h).rename r = (f.rename r).cast (congrArg _ h) := by
  subst T; rw [cast_self, cast_self]

theorem tens_cast (g : F.Generic Y T) (h : S = S') (k : T = T') (d) :
    (f.cast h).tens (g.cast k) d =
      (f.tens g (by rwa [h, k])).cast (congrArg₂ (· ∪ ·) h k) := by
  subst S'; subst T'; rw [cast_self, cast_self, cast_self]

theorem tens_cast_left (g : F.Generic Y T) (h : S = S') (d) :
    (f.cast h).tens g d = (f.tens g (by rwa [h])).cast (congrArg (· ∪ T) h) := by
  subst S'; rw [cast_self, cast_self]

theorem tens_cast_right (g : F.Generic Y T) (h : T = T') (d) :
    f.tens (g.cast h) d = (f.tens g (by rwa [h])).cast (congrArg (S ∪ ·) h) := by
  subst T'; rw [cast_self, cast_self]

theorem coord_cast_tens (g : F.Generic Y T) (d) (h : S ∪ T = U) :
    ((f.tens g d).cast h).coord = f.coord ⊗ᵢ g.coord ≪≫ₒ w.merge d h := by
  subst U; rw [cast_self, coord_tens, Word.pair]

theorem coord_cast_rename (r) (h : r.map S = T) :
    ((f.rename r).cast h).coord = f.coord ≪≫ₒ w.reindex r h := by
  subst T; rw [cast_self, coord_rename]

variable [w.Coherent]
open Word.Coherent

/-! ### Rename laws -/

theorem rename_one :
    f.rename 1 = f.cast (Rename.one_map S).symm := by
  rw [← cast_eq_iff_eq_cast _ (Rename.one_map S)]
  apply Generic.ext
  rw [coord_cast_rename, reindex_one, Iso.trans_refl]

theorem rename_rename (r q) :
    (f.rename q).rename r = (f.rename (r*q)).cast (Rename.mul_map r q S) := by
  apply Generic.ext
  rw [coord_rename, coord_rename, coord_cast_rename, reindex_mul r q rfl rfl, Iso.trans_assoc]

theorem rename_congr {r q : Rename (Register A)} (h : Set.EqOn r q S) :
    f.rename r = (f.rename q).cast (Rename.map_congr h).symm := by
  apply Generic.ext
  rw [coord_rename, coord_cast_rename,
    reindex_congr r q rfl (Rename.map_congr h).symm h]

theorem rename_self {r : Rename (Register A)} (h : Set.EqOn r id S) :
    f.rename r = f.cast (Rename.map_eq_self h).symm := by
  rw [rename_congr f (q := 1) h, rename_one, cast_cast]

theorem rename_tens (g : F.Generic Y T) (d) (r) :
    (f.tens g d).rename r =
      ((f.rename r).tens (g.rename r) (Rename.map_disjoint.mpr d)).cast
        (r.map_union S T).symm := by
  apply Generic.ext
  rw [coord_rename, coord_tens, Word.pair, coord_cast_tens, coord_rename, coord_rename]
  rw [Iso.trans_assoc, merge_reindex r rfl rfl rfl d rfl
    (Rename.map_disjoint.mpr d) (r.map_union S T).symm, Iso.trans_tens, Iso.trans_assoc]

/-! ### Tensor coherence -/

theorem tens_braid (g : F.Generic Y T) (d) :
    f.tens g d =
      ((g.tens f d.symm).pre (braid X Y)).cast (Finset.union_comm T S) := by
  apply Generic.ext
  rw [coord_tens, Word.pair, cast_pre, coord_pre, coord_cast_tens,
    merge_braid d rfl (Finset.union_comm T S), ← Iso.trans_assoc, Across.braid_nat,
    Iso.trans_assoc]

theorem tens_assoc (g : F.Generic Y T) (i : F.Generic Z U) (d e) :
    (f.tens g d).tens i e =
      ((f.tens (g.tens i (e.mono_left Finset.subset_union_right))
          (Finset.disjoint_union_right.mpr ⟨d, e.mono_left Finset.subset_union_left⟩)).pre
        (assoc X Y Z)).cast (Finset.union_assoc S T U).symm := by
  have p := Iso.trans_tens (f.coord ⊗ᵢ g.coord) (w.merge d rfl)
    i.coord (.refl _)
  rw [Iso.trans_refl] at p
  have d' := e.mono_left Finset.subset_union_right
  have e' := Finset.disjoint_union_right.mpr ⟨d, e.mono_left Finset.subset_union_left⟩
  have q := Iso.trans_tens f.coord (.refl _) (g.coord ⊗ᵢ i.coord) (w.merge d' rfl)
  rw [Iso.trans_refl] at q
  apply Generic.ext
  rw [coord_tens, coord_tens, Word.pair, Word.pair, cast_pre, coord_pre, coord_cast_tens,
    coord_tens, Word.pair, p, q, Iso.trans_assoc,
    merge_assoc d rfl d' rfl e rfl e' (Finset.union_assoc S T U).symm,
    ← Iso.trans_assoc, Across.assoc_nat]
  simp only [Iso.trans_assoc]

theorem tens_empty_left :
    F.empty.toGeneric.tens f (Finset.disjoint_empty_left S) =
      (f.pre (unitLeft X)).cast (Finset.empty_union S).symm := by
  rw [← cast_eq_iff_eq_cast _ (Finset.empty_union S)]
  have p := Iso.trans_tens (.refl _) w.empty f.coord (.refl _)
  rw [Iso.refl_trans, Iso.trans_refl] at p
  apply Generic.ext
  rw [coord_cast_tens, coord_empty, coord_pre, p, Iso.trans_assoc,
    merge_empty_left, Across.unitLeft_nat]

theorem tens_empty_right :
    f.tens F.empty.toGeneric (Finset.disjoint_empty_right S) =
      (f.pre (unitRight X)).cast (Finset.union_empty S).symm := by
  rw [← cast_eq_iff_eq_cast _ (Finset.union_empty S)]
  have p := Iso.trans_tens f.coord (.refl _) (.refl _) w.empty
  rw [Iso.refl_trans, Iso.trans_refl] at p
  apply Generic.ext
  rw [coord_cast_tens, coord_empty, coord_pre, p, Iso.trans_assoc,
    merge_empty_right, Across.unitRight_nat]

theorem tens_assoc_symm (g : F.Generic Y T) (i : F.Generic Z U) (d e) :
    f.tens (g.tens i d) e =
      (((f.tens g (e.mono_right Finset.subset_union_left)).tens i
          (Finset.disjoint_union_left.mpr ⟨e.mono_right Finset.subset_union_right, d⟩)).pre
        (assoc X Y Z).symm).cast (Finset.union_assoc S T U) := by
  rw [cast_pre, ← pre_eq_iff_eq_pre_symm, ← cast_eq_iff_eq_cast _ (Finset.union_assoc S T U).symm]
  exact (tens_assoc ..).symm

end Generic

namespace Frame
variable {X Y Z X' Y' : A.Bundle} (f : F.Frame X S)

theorem toGeneric_inj {f g : F.Frame X S} : f.toGeneric = g.toGeneric ↔ f = g :=
  ⟨fun h => Frame.ext (congrArg Generic.coord h), congrArg _⟩

/-! ### Precomposition -/

theorem pre_refl : f.pre (.refl _) = f := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, AC.Bundle.Iso.refl_fiber]
  exact Generic.pre_refl ..

theorem pre_pre (e : Y ≅ᵦ X) (i : Z ≅ᵦ Y) :
    (f.pre e).pre i = f.pre (i.trans e) := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, AC.Bundle.Iso.trans_fiber]
  exact Generic.pre_pre ..

theorem rename_pre (e : Y ≅ᵦ X) (r) :
    (f.pre e).rename r = (f.rename r).pre e := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, toGeneric_rename]
  exact Generic.rename_pre ..

theorem cast_pre (e : Y ≅ᵦ X) (h : S = T) :
    (f.pre e).cast h = (f.cast h).pre e := by
  subst T; rw [cast_self, cast_self]

theorem tens_pre (g : F.Frame Y T) (e : X' ≅ᵦ X) (i : Y' ≅ᵦ Y) (d) :
    (f.pre e).tens (g.pre i) d = (f.tens g d).pre (e.tens i) := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, toGeneric_tens, AC.Bundle.Iso.tens_fiber]
  exact Generic.tens_pre ..

theorem tens_pre_left (g : F.Frame Y T) (e : X' ≅ᵦ X) (d) :
    (f.pre e).tens g d = (f.tens g d).pre (e.tens (.refl _)) := by
  rw [← tens_pre, pre_refl]

theorem tens_pre_right (g : F.Frame Y T) (i : Y' ≅ᵦ Y) (d) :
    f.tens (g.pre i) d = (f.tens g d).pre ((AC.Bundle.Iso.refl _).tens i) := by
  rw [← tens_pre, pre_refl]

theorem pre_eq_iff {g : F.Frame Y S} (e : Y ≅ᵦ X) :
    f.pre e = g ↔ e = g.iso f := by
  rw [← toGeneric_inj, ← AC.Bundle.Iso.fiber_inj]
  simp only [toGeneric_pre, iso_fiber]
  exact Generic.pre_eq_iff ..

theorem pre_eq_iff_eq_pre_symm {g : F.Frame Y S} (e : Y ≅ᵦ X) :
    f.pre e = g ↔ f = g.pre e.symm := by
  rw [← toGeneric_inj, ← toGeneric_inj]
  simp only [toGeneric_pre, AC.Bundle.Iso.symm_fiber]
  exact Generic.pre_eq_iff_eq_pre_symm ..

/-! ### Casts -/

theorem cast_cast (h : S = T) (k : T = U) :
    (f.cast h).cast k = f.cast (h.trans k) := by subst T; rw [cast_self]

theorem cast_eq_iff_eq_cast {g : F.Frame X T} (h : S = T) :
    f.cast h = g ↔ f = g.cast h.symm := by subst T; rw [cast_self, cast_self]

theorem rename_cast (h : S = T) (r) :
    (f.cast h).rename r = (f.rename r).cast (congrArg _ h) := by
  subst T; rw [cast_self, cast_self]

theorem tens_cast (g : F.Frame Y T) (h : S = S') (k : T = T') (d) :
    (f.cast h).tens (g.cast k) d =
      (f.tens g (by rwa [h, k])).cast (congrArg₂ (· ∪ ·) h k) := by
  subst S'; subst T'; rw [cast_self, cast_self, cast_self]

theorem tens_cast_left (g : F.Frame Y T) (h : S = S') (d) :
    (f.cast h).tens g d = (f.tens g (by rwa [h])).cast (congrArg (· ∪ T) h) := by
  subst S'; rw [cast_self, cast_self]

theorem tens_cast_right (g : F.Frame Y T) (h : T = T') (d) :
    f.tens (g.cast h) d = (f.tens g (by rwa [h])).cast (congrArg (S ∪ ·) h) := by
  subst T'; rw [cast_self, cast_self]

variable [w.Coherent]
open Word.Coherent

/-! ### Rename laws -/

theorem rename_one :
    f.rename 1 = f.cast (Rename.one_map S).symm := by
  rw [← toGeneric_inj]
  simp only [toGeneric_cast, toGeneric_rename]
  exact Generic.rename_one ..

theorem rename_rename (r q) :
    (f.rename q).rename r = (f.rename (r*q)).cast (Rename.mul_map r q S) := by
  rw [← toGeneric_inj]
  simp only [toGeneric_cast, toGeneric_rename]
  exact Generic.rename_rename ..

theorem rename_congr {r q : Rename (Register A)} (h : Set.EqOn r q S) :
    f.rename r = (f.rename q).cast (Rename.map_congr h).symm := by
  rw [← toGeneric_inj]
  simp only [toGeneric_cast, toGeneric_rename]
  exact Generic.rename_congr _ h

theorem rename_self {r : Rename (Register A)} (h : Set.EqOn r id S) :
    f.rename r = f.cast (Rename.map_eq_self h).symm := by
  rw [rename_congr f (q := 1) h, rename_one, cast_cast]

theorem rename_tens (g : F.Frame Y T) (d) (r) :
    (f.tens g d).rename r =
      ((f.rename r).tens (g.rename r) (Rename.map_disjoint.mpr d)).cast
        (r.map_union S T).symm := by
  rw [← toGeneric_inj]
  simp only [toGeneric_tens, toGeneric_cast, toGeneric_rename]
  exact Generic.rename_tens ..

/-! ### Tensor coherence -/

theorem tens_braid (g : F.Frame Y T) (d) :
    f.tens g d =
      ((g.tens f d.symm).pre (AC.Bundle.braid X Y)).cast (Finset.union_comm T S) := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, toGeneric_tens, toGeneric_cast, AC.Bundle.braid_fiber]
  exact Generic.tens_braid ..

theorem tens_assoc (g : F.Frame Y T) (i : F.Frame Z U) (d e) :
    (f.tens g d).tens i e =
      ((f.tens (g.tens i (e.mono_left Finset.subset_union_right))
          (Finset.disjoint_union_right.mpr ⟨d, e.mono_left Finset.subset_union_left⟩)).pre
        (AC.Bundle.assoc X Y Z)).cast (Finset.union_assoc S T U).symm := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, toGeneric_tens, toGeneric_cast, AC.Bundle.assoc_fiber]
  exact Generic.tens_assoc ..

theorem tens_empty_left :
    F.empty.tens f (Finset.disjoint_empty_left S) =
      (f.pre (AC.Bundle.unitLeft X)).cast (Finset.empty_union S).symm := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, toGeneric_tens, toGeneric_cast, AC.Bundle.unitLeft_fiber]
  exact Generic.tens_empty_left ..

theorem tens_empty_right :
    f.tens F.empty (Finset.disjoint_empty_right S) =
      (f.pre (AC.Bundle.unitRight X)).cast (Finset.union_empty S).symm := by
  rw [← toGeneric_inj]
  simp only [toGeneric_pre, toGeneric_tens, toGeneric_cast, AC.Bundle.unitRight_fiber]
  exact Generic.tens_empty_right ..

theorem tens_assoc_symm (g : F.Frame Y T) (i : F.Frame Z U) (d e) :
    f.tens (g.tens i d) e =
      (((f.tens g (e.mono_right Finset.subset_union_left)).tens i
          (Finset.disjoint_union_left.mpr ⟨e.mono_right Finset.subset_union_right, d⟩)).pre
        (AC.Bundle.assoc X Y Z).symm).cast (Finset.union_assoc S T U) := by
  rw [cast_pre, ← pre_eq_iff_eq_pre_symm, ← cast_eq_iff_eq_cast _ (Finset.union_assoc S T U).symm]
  exact (tens_assoc ..).symm

end Frame

/-! ## Distinguished frames -/

variable (F) [w.Coherent]
open Word.Coherent

private theorem rename_cell (a) (r : Rename (Register A)) :
    (F.cell a).rename r = (F.cell (r a)).cast (r.map_singleton a).symm := by
  erw [← Frame.cast_eq_iff_eq_cast _ (r.map_singleton a)]
  apply Frame.ext
  erw [Frame.toGeneric_cast, Frame.toGeneric_rename, Generic.coord_cast_rename, coord_cell,
    coord_cell]
  exact one_reindex a r

theorem rename_bit (i : ℕ) (r : Rename (Register A)) :
    (F.bit i).rename r = (F.bit (r.bit i)).cast (by rw [r.map_singleton, r.apply_bit]) :=
  F.rename_cell (.bit i) r

theorem rename_slot (R : Register A) (i : ℕ) (r : Rename (Register A)) :
    (F.slot R i).rename r =
      (F.slot R (r.atColor (some R) i)).cast (by rw [r.map_singleton, r.apply_slot]) :=
  F.rename_cell (.slot R i) r

theorem rename_empty (r : Rename (Register A)) :
    F.empty.rename r = F.empty.cast r.map_empty.symm :=
  F.empty.rename_self (by simp)

theorem tens_page {s t u : Finset ℕ} (d : Disjoint s t) (h : s ∪ t = u) :
    (F.page s).tens (F.page t) (disjoint_bits.mpr d) =
      ((F.page u).pre (AC.Bundle.tensorUnion (fun _ => w.bit) d h)).cast
        (by rw [← h, bits_union]) := by
  have k : (bits s : Sites A) ∪ bits t = bits u := by rw [← bits_union, h]
  rw [← Frame.cast_eq_iff_eq_cast _ k]
  apply Frame.ext
  rw [Frame.toGeneric_cast, Frame.toGeneric_tens, Frame.toGeneric_pre,
    Generic.coord_cast_tens, Generic.coord_pre, coord_page, coord_page, coord_page,
    AC.Bundle.tensorUnion_fiber]
  exact pageIso_merge d h k

variable {F} in
private theorem coord_cast_one {X : A.G.Obj} (f : F.Generic X S) (h : S = T) :
    (f.cast h).coord = f.coord ≪≫ₒ w.reindex 1 ((Rename.one_map S).trans h) := by
  subst T
  rw [Generic.cast_self, reindex_one, Iso.trans_refl]

theorem page_singleton (i : ℕ) :
    F.page {i} =
      ((F.bit i).pre (AC.Bundle.tensorOne (fun _ : ({i} : Finset ℕ) => w.bit))).cast
        (bits_singleton i).symm := by
  rw [← Frame.cast_eq_iff_eq_cast _ (bits_singleton i)]
  apply Frame.ext
  rw [Frame.toGeneric_cast, Frame.toGeneric_pre, coord_cast_one,
    Generic.coord_pre, coord_page, coord_bit, AC.Bundle.tensorOne_fiber]
  exact pageIso_singleton i _

theorem page_empty :
    F.page ∅ = (F.empty.pre
      (AC.Bundle.tensorEmpty (fun _ : (∅ : Finset ℕ) => w.bit))).cast bits_empty.symm := by
  rw [← Frame.cast_eq_iff_eq_cast _ bits_empty]
  apply Frame.ext
  rw [Frame.toGeneric_cast, Frame.toGeneric_pre, coord_cast_one,
    Generic.coord_pre, coord_page, coord_empty, AC.Bundle.tensorEmpty_fiber]
  exact pageIso_empty _

theorem _root_.OAI.NumberTheory.BSD.C14.Rename.map_bits_of_equiv {σ : Type*} {s t : Finset ℕ}
    (r : Rename σ) (e : s ≃ t) (he : ∀ i : s, r.bit i = (e i : ℕ)) :
    r.map (bits s) = bits t := by
  rw [Rename.map_bits]
  congr 1
  ext j
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact show r.bit (⟨i, hi⟩ : s) ∈ t from (he _).symm ▸ (e ⟨i, hi⟩).property
  · intro hj
    obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    exact ⟨i, i.property, (he i).trans (congrArg Subtype.val hi)⟩

theorem rename_page {s t : Finset ℕ} (r : Rename (Register A)) (e : s ≃ t)
    (he : ∀ i : s, r.bit i = (e i : ℕ)) :
    (F.page s).rename r =
      ((F.page t).pre (AC.Bundle.tensorEquiv e fun _ => w.bit)).cast
        (r.map_bits_of_equiv e he).symm := by
  rw [← Frame.cast_eq_iff_eq_cast _ (r.map_bits_of_equiv e he)]
  apply Frame.ext
  rw [Frame.toGeneric_cast, Frame.toGeneric_rename, Frame.toGeneric_pre,
    Generic.coord_cast_rename, Generic.coord_pre, coord_page, coord_page,
    AC.Bundle.tensorEquiv_fiber]
  exact pageIso_reindex r e he _

theorem send_tensorUnion {s t u : Finset ℕ} (d : Disjoint s t) (h : s ∪ t = u)
    (X : (w.page s).DCut) (Y : (w.page t).DCut) :
    (F.page u).send ((tensorUnion (fun _ => w.bit.fiber) d h).hom.dcomap (X ⊗ᵈ Y)) =
      (F.page s).send X ⊓ (F.page t).send Y := by
  rw [← Frame.tens_send _ _ (disjoint_bits.mpr d), F.tens_page d h,
    Frame.cast_send, Frame.pre_send, AC.Bundle.tensorUnion_fiber]

end OAI.NumberTheory.BSD.C14.Frames
