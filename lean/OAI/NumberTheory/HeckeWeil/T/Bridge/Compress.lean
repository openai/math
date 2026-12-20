module
public import OAI.NumberTheory.HeckeWeil.T.Bridge.Rectangle

/-!
# Compressing a tile-frequency sector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

open Mosaic Gen Gen.Ctx
open Shuttle (front sep_front)

namespace Bottleneck

variable {X I R K : Type} [Field K]
variable {n : ℕ} {r : ℝ} {s : Finset Plane}

/-- Tile-frequency sector index. -/
abbrev Pattern (b : X → I) (n : ℕ) := Marginal (View.copy (0 : Plane) b) n

variable {b : X → I} {V : View Plane X}
variable (m : Pattern b n)

/-- Column alphabet in the sector. -/
abbrev Col := (m.cell : Type)

instance : Nonempty (Col m) := ⟨⟨_, m.rep_margin⟩⟩

/-- Original unsorted sequence of tile labels. -/
def label (x : Col m) : Fin n → I := b ∘ x.val

lemma same_label (x : Col m) {y : Fin n → X} (h : b ∘ y = label m x) :
    y ∈ m.cell :=
  (Marginal.eq_iff.mpr (fun _ => ⟨Equiv.refl _, fun i _ => congrFun h i⟩)
    : marginal (View.copy (0 : Plane) b) y = marginal _ x.val).trans x.property

/-- Permutation sorting the tile sequence into representative order. -/
def perm (t : Fin n → I) : Equiv.Perm (Fin n) :=
  if h : ∃ σ : Equiv.Perm (Fin n), ∀ i, t (σ i) = b (m.rep i) then h.choose else 1

/-- Reordered column. -/
def ordered (x : Col m) : Fin n → X := x.val ∘ perm m (label m x)

lemma order (x : Col m) (i) : b (ordered m x i) = b (m.rep i) := by
  obtain ⟨σ, p⟩ := (Marginal.same x.property).symm 0
  have h : ∃ σ : Equiv.Perm (Fin n), ∀ i, label m x (σ i) = b (m.rep i) :=
    ⟨σ, fun i => (p i rfl).symm⟩
  rw [ordered, perm, dite_eq_left h]; exact h.choose_spec i

/-- Restricted product view. -/
def raw (V : View Plane X) : View Plane (Col m) :=
  (V.pow n).comap Subtype.val

/-- Compressed view: copies ordered according to the representative tile word,
plus tile labels (in original order) at 0. -/
def compact (V : View Plane X) : View Plane (Col m) :=
  (V.pow n).comap (ordered m) ⊔ View.copy 0 (label m)

lemma sep_raw (hv : V.Separates) : (raw m V).Separates :=
  fun _ _ h => Subtype.ext (hv.pow n h)

lemma compact_iff {x y : Col m} (h : label m x = label m y) (a) :
    (compact m V).rel a x y ↔ (raw m V).rel a x y := by
  change ((∀ i, V.rel _ (x.val (perm m _ i)) (y.val (perm m _ i))) ∧
    (a = 0 → label m x = label m y)) ↔ _
  rw [and_iff_left (fun _ => h), h]
  exact ((perm m (label m y)).surjective.forall (p := fun i => V.rel a (x.val i) (y.val i))).symm

lemma sep_compact (hv : V.Separates) : (compact m V).Separates :=
  fun _ _ h => sep_raw m hv (fun a => (compact_iff m ((h 0).2 rfl) a).mp (h a))

lemma assemble (x : Col m) (y : Fin n → X) (h : ∀ i, b (y i) = b (m.rep i)) :
    ∃ z, ordered m z = y ∧ label m z = label m x := by
  let p := perm m (label m x)
  have e : b ∘ y ∘ p.symm = label m x :=
    funext fun i => (h (p.symm i)).trans ((order m x (p.symm i)).symm.trans
      (congrArg (label m x) (p.apply_symm_apply i)))
  let z : Col m := ⟨_, same_label m x e⟩
  have ez : label m z = label m x := e
  refine ⟨z, ?_, ez⟩
  rw [ordered, ez]
  exact funext fun i => congrArg y (p.symm_apply_apply i)

lemma rect (hv : V.Separates) (ht : Tiles V b) : Rect (compact m V) where
  sep := sep_compact m hv
  mix x := by
    choose y e mix using fun i => ht _ (fun a => ordered m (x a) i) (fun a => order m (x a) i)
    obtain ⟨z, p, q⟩ := assemble m (x 0) y e
    subst y
    exact ⟨z, fun a => ⟨fun i => mix i a, by rintro rfl; exact q⟩⟩

/-- Add hub at height `J`. -/
def bookcase (r : ℝ) (R : Type) (J : ℝ) (W : View Plane X) :=
  front R (hub J) (W.map (cloud r))

lemma sep_bookcase (r : ℝ) (R : Type) (J : ℝ) (hv : V.Separates) :
    (bookcase r R J V).Separates :=
  (View.separates_atom ..).prod (hv.map _)

lemma copies_eq (hv : V.supp ⊆ insert 0 (s : Set Plane)) (R : Type) (r J : ℝ) :
    bookcase r R J (compact m V) ⊔ View.copies (zone r s) (label m ∘ Prod.snd) =
    bookcase r R J (raw m V) ⊔ View.copies (zone r s) (label m ∘ Prod.snd) := by
  ext z x y
  have e (h : z ∈ zone r s → label m x.2 = label m y.2) (a : Plane) (ha : cloud r a = z) :
      (compact m V).rel a x.2 y.2 ↔ (raw m V).rel a x.2 y.2 := by
    by_cases u : a ∈ insert 0 (s : Set Plane)
    · exact compact_iff m (h (Finset.mem_image.mpr ⟨a, by simpa using u, ha⟩)) a
    · have n : a ∉ V.supp := mt (@hv a) u
      exact iff_of_true ⟨fun _ => V.rel_of_notMem n .., fun eq => (u (by simp [eq])).elim⟩
        (fun _ => V.rel_of_notMem n ..)
  exact ⟨fun p => ⟨⟨p.1.1, fun _ ha => (e p.2 _ ha).mp (p.1.2 _ ha)⟩, p.2⟩,
    fun p => ⟨⟨p.1.1, fun _ ha => (e p.2 _ ha).mpr (p.1.2 _ ha)⟩, p.2⟩⟩

variable {C : Tariff K} {t : ℝ}
variable [Finite X] [Finite I] [Finite R]

lemma scrub (L : Law Site C) (hc : C.c ≤ t) {A B : View Site X} (ha : A.Separates)
    (hb : B.Separates) (tag : A.Has (cloud r 0) b)
    (eq : A ⊔ View.copies (zone r s) b = B ⊔ View.copies (zone r s) b)
    {T : X → K} (hT : T ≠ 0) :
    L.cash B T ≤ L.cash A T + tariffUnit r t s * capacity I := by
  let := Fintype.ofFinite I
  refine L.cash_mono hb ha hT hT (fun P _ => ?_)
  have mem : cloud r 0 ∈ zone r s := Finset.mem_image.mpr ⟨0, by simp, rfl⟩
  have p := P.broadcast ha (.const 0) mem (T := T) (f := b) (fun _ _ _ _ e => tag e)
  rw [Price.sc_const, Price.sc_const, WithBot.coe_zero, add_zero, add_zero, eq] at p
  have g := ((P.flux_drop_many b (zone r s)).sup_left B).bound T
  rw [sup_bot_eq] at g
  refine g.trans ((add_le_add p le_rfl).trans ?_)
  rw [add_assoc, ← WithBot.coe_add, ← add_mul]
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))
  have cnt : (zone r s).card ≤ (insert 0 s).card := Finset.card_image_le
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt) C.c_nonneg)).trans
    ((zone_bill ..).trans ?_)
  unfold Tariff.unit tariffUnit; gcongr

lemma gap (L : Law Site C) (hc : C.c ≤ t)
    (hv : V.Separates) (hs : V.supp ⊆ insert 0 (s : Set Plane)) (tag : V.Has 0 b)
    (r J : ℝ) {T : R × Col m → K} (hT : T ≠ 0) :
    |L.cash (bookcase r R J (compact m V)) T - L.cash (bookcase r R J (raw m V)) T| ≤
      n * (tariffUnit r t s * capacity I) := by
  rw [mul_left_comm, ← cap_pow, abs_sub_le_iff]
  have a := sep_bookcase r R J (sep_raw m hv)
  have z := sep_bookcase r R J (sep_compact m hv)
  have eq := copies_eq m hs R r J
  constructor
  · rw [sub_le_iff_le_add']
    refine scrub L hc a z ?_ eq.symm hT
    intro x y h
    exact funext fun i => tag (h.2 0 rfl i)
  · rw [sub_le_iff_le_add']
    exact scrub L hc z a (fun _ _ h => (h.2 0 rfl).2 rfl) eq hT

end Bottleneck

end OAI.NumberTheory.HeckeWeil.T
