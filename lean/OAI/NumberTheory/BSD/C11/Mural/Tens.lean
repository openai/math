module
public import OAI.NumberTheory.BSD.C11.Mural.Map
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.BSD.Cat.TensPi

/-! # Binary tensor product of framed gradings -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} [C.Tensor] [C.TensorFlat] {X Y X' Y' : C.Obj}
variable (m : Mural ι X Y) (n : Mural κ X' Y')

omit [C.TensorFlat] in
theorem Diag.tensFinite {I J : Type*} [Finite I] [Finite J]
    {p : I → X ⟶ₒ X} {q : J → Y ⟶ₒ Y}
    (hp : Diag p) (hq : Diag q) :
    Diag (fun ij : I × J => p ij.1 ⊗ₕ q ij.2) := by
  have mul (i k) (j l) :
      (p i ⊗ₕ q j) * (p k ⊗ₕ q l) = (p i * p k) ⊗ₕ (q j * q l) :=
    (Hom.tens_comp ..).symm
  constructor
  · intro ij; rw [mul, hp.idem, hq.idem]
  · intro ij kl h
    rw [mul]
    by_cases hi : ij.1 = kl.1
    · rw [hq.orth (fun e => h (Prod.ext hi e)), Hom.tens_zero]
    rw [hp.orth hi, Hom.zero_tens]
  · let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    simp only [← Hom.tens_sum, hq.sum_univ, ← Hom.sum_tens, hp.sum_univ]
    exact id_tens_id ..

namespace Mural

theorem plan_tens :
    Plan (m.net.tens n.net)
      (fun ij => (m.net.hi ij.1).incl ⊗ₕ (n.net.hi ij.2).incl)
      (fun ij => m.paint ij.1 ⊗ₕ n.paint ij.2)
      (fun ij => m.pin ij.1 ⊗ₕ n.pin ij.2) := by
  have dom (ij : ι × κ) :
      ((m.net.hi ij.1).incl ⊗ₕ (n.net.hi ij.2).incl).range = (m.net.tens n.net).hi ij := by
    rw [Hom.range_tens, Cut.range_incl, Cut.range_incl, Net.tens_hi]
  refine ⟨dom, fun ij => ?_, m.diag.tensFinite n.diag, fun ij => ?_⟩
  · have hlo : (m.net.tens n.net).lo ij = (m.net.tens n.net).hi ij ⊓
          (m.net.lo ij.1).cross (n.net.lo ij.2) := by
      rw [Net.tens_hi, Cut.tens_inf_cross, Net.tens_lo,
          inf_eq_right.mpr (m.net.lo_le_hi _), inf_eq_right.mpr (n.net.lo_le_hi _)]
    rw [Hom.ker_tens, (m.presents _).marks.ker, (n.presents _).marks.ker,
        ← Hom.comap_cross, hlo, Hom.comap_inf]
    exact (inf_eq_right.mpr ((Hom.gc _ _ _).mp
      ((Hom.map_le_range ..).trans_eq (dom ij)))).symm
  · rw [Hom.range_tens, Hom.range_tens, range_pin, range_pin, range_paint, range_paint]

/-- Product framing: cells are products; pins and presentations tensor. -/
def tens : Mural (ι × κ) (X ⊗ₒ X') (Y ⊗ₒ Y') :=
  (m.plan_tens n).build

@[simp] theorem net_tens : (m.tens n).net = m.net.tens n.net := rfl

@[simp] theorem pin_tens (ij) :
    (m.tens n).pin ij = m.pin ij.1 ⊗ₕ n.pin ij.2 :=
  congrFun (m.plan_tens n).pin_build ij

@[simp] theorem piece_tens (ij) :
    (m.tens n).piece ij = m.piece ij.1 ⊗ₛ n.piece ij.2 := by
  rw [← range_pin, pin_tens, Hom.range_tens, range_pin, range_pin]

theorem presents_tens (ij) :
    (m.tens n).Presents ij
      ((m.net.hi ij.1).incl ⊗ₕ (n.net.hi ij.2).incl)
      (m.paint ij.1 ⊗ₕ n.paint ij.2) :=
  (m.plan_tens n).presents ij

theorem ink_tens (ij) (x y) :
    (m.tens n).Ink ij x y ↔
      ∃ t, ((m.net.hi ij.1).incl ⊗ₕ (n.net.hi ij.2).incl) t = x ∧
        (m.paint ij.1 ⊗ₕ n.paint ij.2) t = y :=
  (m.presents_tens n ij).ink_iff

section

variable {m n} {S S' : C.Obj} {i j}
  {a : S ⟶ₒ X} {b : S ⟶ₒ Y} {a' : S' ⟶ₒ X'} {b' : S' ⟶ₒ Y'}

theorem Marks.tens (h : m.Marks i a b) (k : n.Marks j a' b') :
    (m.tens n).Marks (i,j) (a ⊗ₕ a') (b ⊗ₕ b') := by
  simpa only [← Hom.tens_comp, incl_lift, paint_lift] using
    (m.presents_tens n (i,j)).marks.comp (h.lift ⊗ₕ k.lift)

theorem Presents.tens (h : m.Presents i a b) (k : n.Presents j a' b') :
    (m.tens n).Presents (i,j) (a ⊗ₕ a') (b ⊗ₕ b') :=
  ⟨h.marks.tens k.marks, by rw [Hom.range_tens, h.dom, k.dom, net_tens, Net.tens_hi]⟩

end

theorem apply_tens (ij) (U V) :
    (m.tens n).apply ij (U ⊗ₛ V) = m.apply ij.1 U ⊗ₛ n.apply ij.2 V := by
  rw [(m.presents_tens n ij).apply_eq,
      Hom.comap_tens_of_injective (Cut.incl_injective _) (Cut.incl_injective _), Hom.map_tens]
  rfl

theorem apply_cross (ij) (U V) :
    (m.tens n).apply ij (Cut.cross U V) =
      (m.tens n).piece ij ⊓ (m.apply ij.1 U).cross (n.apply ij.2 V) := by
  rw [(m.presents_tens n ij).apply_eq, Hom.comap_cross, Hom.map_cross,
      range_paint, range_paint, piece_tens]
  rfl

theorem back_tens (ij) (U V) :
    (m.tens n).back ij (U ⊗ₛ V) =
      (m.tens n).net.lo ij ⊔ m.back ij.1 U ⊗ₛ n.back ij.2 V := by
  rw [(m.presents_tens n ij).back_eq, Hom.comap_tens, Hom.map_sup, Hom.map_tens,
      ← Hom.ker_tens, ← Hom.comap_bot, ← (m.presents_tens n ij).back_eq, back_bot]
  rfl

theorem back_cross (ij) (U V) :
    (m.tens n).back ij (Cut.cross U V) =
      (m.tens n).net.hi ij ⊓ (m.back ij.1 U).cross (n.back ij.2 V) := by
  rw [(m.presents_tens n ij).back_eq, Hom.comap_cross, Hom.map_cross,
      Cut.range_incl, Cut.range_incl, net_tens, Net.tens_hi]
  rfl

section

variable {m n}

theorem Split.tens {U V} (h : m.Split U) (k : n.Split V) :
    (m.tens n).Split (U ⊗ₛ V) := fun ij => by
  rw [pin_tens]; exact Hom.map_tens_le_tens (h _) (k _)

theorem Split.cross {U V} (h : m.Split U) (k : n.Split V) :
    (m.tens n).Split (U.cross V) := by
  exact (h.tens n.split_top).sup (m.split_top.tens k)

variable {ι' κ' : Type} [PartialOrder ι'] [PartialOrder κ'] [Finite ι'] [Finite κ']
variable {A B A' B' : C.Obj} {p : Mural ι' A B} {q : Mural κ' A' B'}

theorem Tracks.tens {e f g e' f' g'} (h : m.Tracks p e f g) (k : n.Tracks q e' f' g') :
    (m.tens n).Tracks (p.tens q) (Prod.map e e') (f ⊗ₕ f') (g ⊗ₕ g') := by
  intro ij x y
  apply (m.presents_tens n ij).tracks_cell
  rw [← Hom.tens_comp, ← Hom.tens_comp]
  exact (h.marks (m.presents _).marks).tens (k.marks (n.presents _).marks)

theorem Tracks.tens_id {p : Mural ι A B} {q : Mural κ A' B'} {f g f' g'}
    (h : m.Tracks p _root_.id f g) (k : n.Tracks q _root_.id f' g') :
    (m.tens n).Tracks (p.tens q) _root_.id (f ⊗ₕ f') (g ⊗ₕ g') := by
  have hh := h.tens k
  exact hh

def cellProd (e : ι ≃o ι') (e' : κ ≃o κ') : ι × κ ≃o ι' × κ' where
  toEquiv := Equiv.prodCongr e.toEquiv e'.toEquiv
  map_rel_iff' := and_congr e.le_iff_le e'.le_iff_le

theorem Matches.tens {e f g e' f' g'} (h : m.Matches p e f g) (k : n.Matches q e' f' g') :
    (m.tens n).Matches (p.tens q) (cellProd e e') (f.tens f') (g.tens g') :=
  .of_tracks (h.tracks.tens k.tracks)

variable (m n)

theorem linearize_tens (e : ι ≃ ι') (e' : κ ≃ κ') (he : Monotone e) (he' : Monotone e') :
    (m.tens n).linearize (e.prodCongr e') (by intro _ _ h; exact ⟨he h.1, he' h.2⟩) =
      (m.linearize e he).tens (n.linearize e' he') := by
  apply linearize_eq
  rw [← id_tens_id, ← id_tens_id]
  exact (m.tracks_linearize e he).tens (n.tracks_linearize e' he')

end

theorem matches_assoc {φ : Type} [PartialOrder φ] [Finite φ]
    {A B : C.Obj} (z : Mural φ A B) :
    ((m.tens n).tens z).Matches (m.tens (n.tens z)) (OrderIso.prodAssoc ι κ φ)
      (assoc X X' A) (assoc Y Y' B) := by
  apply Matches.of_tracks
  rintro ⟨⟨i,j⟩,k⟩ x y
  apply ((m.presents_tens n (i,j)).tens (z.presents k)).tracks_cell
  rw [assoc_nat, assoc_nat]
  exact ((m.presents i).tens (n.presents_tens z (j,k))).marks.comp _

theorem matches_braid :
    (m.tens n).Matches (n.tens m) OrderIso.prodComm (braid X X') (braid Y Y') := by
  apply Matches.of_tracks
  rintro ⟨i,j⟩ x y
  apply (m.presents_tens n (i,j)).tracks_cell
  rw [braid_nat, braid_nat]
  exact (n.presents_tens m (j,i)).marks.comp _

section

variable {D : Stage} [D.Tensor] [D.TensorFlat]
  {F : AddFun C D} [F.LExact] [F.RExact] [F.Monoidal] {x y x' y' : D.Obj}

theorem map_tens (l : F.Link X x) (r : F.Link Y y)
    (l' : F.Link X' x') (r' : F.Link Y' y') :
    (m.tens n).map (l.tens l') (r.tens r') =
      (m.map l r).tens (n.map l' r') := by
  apply eq_of_presents
  rintro ⟨i,j⟩
  refine ⟨_,_,_,?_,(m.presents_map l r i).tens (n.presents_map l' r' j)⟩
  rw [← AddFun.Link.map_tens, ← AddFun.Link.map_tens]
  exact (m.presents_tens n (i,j)).map _ _ _

end

theorem change_tens {A B A' B' : C.Obj}
    (f : X ≅ₒ A) (g : Y ≅ₒ B) (f' : X' ≅ₒ A') (g' : Y' ≅ₒ B') :
    (m.tens n).change (f.tens f') (g.tens g') =
      (m.change f g).tens (n.change f' g') := by
  symm
  apply Matches.eq_change
  exact (m.matches_change f g).tens (n.matches_change f' g')

/-! ## Distribution over products -/

section

variable {J : Type} [Finite J] {A B : J → C.Obj}

omit [C.Tensor] [C.TensorFlat] in
theorem Matches.of_tracks_eval {m : Mural ι X Y} {p : ∀ j, Mural κ (A j) (B j)}
    {e : ι ≃o κ} {f : X ≅ₒ C.pi A} {g : Y ≅ₒ C.pi B}
    (h : ∀ j, m.Tracks (p j) e (eval A j ∘ₒ f.hom) (eval B j ∘ₒ g.hom)) :
    m.Matches (pi p) e f g :=
  .of_tracks fun _ _ _ t => (ink_pi ..).mpr fun j => h j t

theorem matches_tensPi (p : ∀ j, Mural κ (A j) (B j)) :
    (m.tens (pi p)).Matches (pi fun j => m.tens (p j)) (.refl _)
      (tensPi X A) (tensPi Y B) := by
  apply Matches.of_tracks_eval
  intro j
  rw [eval_tensPi, eval_tensPi]
  exact (Tracks.refl m).tens_id (tracks_eval p j)

theorem matches_piTens (p : ∀ j, Mural ι (A j) (B j)) :
    ((pi p).tens n).Matches (pi fun j => (p j).tens n) (.refl _)
      (piTens A X') (piTens B Y') := by
  apply Matches.of_tracks_eval
  intro j
  rw [eval_piTens, eval_piTens]
  exact (tracks_eval p j).tens_id (Tracks.refl n)

end

section

variable {A B : C.Obj}

omit [C.Tensor] [C.TensorFlat] in
theorem Matches.of_tracks_prod {m : Mural ι X Y} {n : Mural κ X' Y'} {p : Mural κ A B}
    {e : ι ≃o κ} {f : X ≅ₒ X' ×ₒ A} {g : Y ≅ₒ Y' ×ₒ B}
    (hl : m.Tracks n e (fst _ _ ∘ₒ f.hom) (fst _ _ ∘ₒ g.hom))
    (hr : m.Tracks p e (snd _ _ ∘ₒ f.hom) (snd _ _ ∘ₒ g.hom)) :
    m.Matches (n.prod p) e f g :=
  .of_tracks fun _ _ _ t => (ink_prod ..).mpr ⟨hl t,hr t⟩

theorem matches_tensProd (p : Mural κ A B) :
    (m.tens (n.prod p)).Matches ((m.tens n).prod (m.tens p)) (.refl _)
      (tensProd X X' A) (tensProd Y Y' B) := by
  apply Matches.of_tracks_prod
  · rw [fst_tensProd, fst_tensProd]; exact (Tracks.refl m).tens_id (n.tracks_fst p)
  · rw [snd_tensProd, snd_tensProd]; exact (Tracks.refl m).tens_id (n.tracks_snd p)

theorem matches_prodTens (p : Mural ι A B) :
    ((m.prod p).tens n).Matches ((m.tens n).prod (p.tens n)) (.refl _)
      (prodTens X A X') (prodTens Y B Y') := by
  apply Matches.of_tracks_prod
  · rw [fst_prodTens, fst_prodTens]; exact (m.tracks_fst p).tens_id (Tracks.refl n)
  · rw [snd_prodTens, snd_prodTens]; exact (m.tracks_snd p).tens_id (Tracks.refl n)

end

/-! ## One-cell grading -/

section

omit [C.Tensor] [C.TensorFlat]

variable (I : Type) [PartialOrder I] [Unique I] (X : C.Obj)

theorem plan_blank :
    Plan (Net.single (default : I)) (fun _ => X.id) (fun _ => X.id) (fun _ => X.id) where
  dom i := by simp [Unique.eq_default i, Net.hi, Net.single_apply]
  ker i := by simp [Unique.eq_default i, Net.lo, Net.single_apply]
  diag := {
    idem _ := one_mul _
    orth := fun _ _ h => (h (Subsingleton.elim ..)).elim
    sum := by simp [finsum_eq_sum_of_fintype]; rfl
  }
  range _ := rfl

/-- The identity framed grading on a singleton order. -/
def blank : Mural I X X := (plan_blank I X).build

@[simp] theorem net_blank : (blank I X).net = Net.single default := rfl

theorem presents_blank (i) : (blank I X).Presents i X.id X.id :=
  (plan_blank I X).presents i

@[simp] theorem ink_blank (i x y) : (blank I X).Ink i x y ↔ x = y := by
  rw [(presents_blank I X i).ink_iff]
  simp

@[simp] theorem pin_blank (i) : (blank I X).pin i = X.id :=
  congrFun (plan_blank I X).pin_build i

variable (ι)

def cellLeft : I × ι ≃o ι where
  toEquiv := Equiv.uniqueProd ι I
  map_rel_iff' := (and_iff_right (Subsingleton.elim ..).le).symm

def cellRight : ι × I ≃o ι where
  toEquiv := Equiv.prodUnique ι I
  map_rel_iff' := (and_iff_left (Subsingleton.elim ..).le).symm

end

section

variable (I : Type) [PartialOrder I] [Unique I]

theorem matches_unitLeft :
    ((blank I C.unit).tens m).Matches m (cellLeft ι I) (unitLeft X) (unitLeft Y) := by
  apply Matches.of_tracks
  rintro ⟨i,j⟩ x y
  apply ((presents_blank I C.unit i).tens (m.presents j)).tracks_cell
  rw [unitLeft_nat, unitLeft_nat]
  exact (m.presents j).marks.comp _

theorem matches_unitRight :
    (m.tens (blank I C.unit)).Matches m (cellRight ι I) (unitRight X) (unitRight Y) := by
  apply Matches.of_tracks
  rintro ⟨i,j⟩ x y
  apply ((m.presents i).tens (presents_blank I C.unit j)).tracks_cell
  rw [unitRight_nat, unitRight_nat]
  exact (m.presents i).marks.comp _

end

end Mural
end OAI.NumberTheory.BSD
