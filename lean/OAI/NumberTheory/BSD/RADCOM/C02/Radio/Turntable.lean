module
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Light
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Deck
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Center
import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Closure of light blends

These are scored rational matrices whose entries and inverse entries
are from a finite set. We prove closure under the operations needed
for cues, and implement these operations on decks by column reindexing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT.Spin

open OAI.NumberTheory.HeckeWeil T G Stamp Print
open scoped Classical

variable {A B : frame}


def scalar (A : frame) (s : ℝ) : Blend A :=
  {trivial A ℚ with score := fun _ _ => s}

lemma light_scalar (A : frame) (s : ℝ) : (scalar A s).Light :=
  let h := light_trivial A ℚ
  ⟨⟨h.mi, h.im, |s|, fun _ _ => le_rfl⟩, h.entries⟩


def perm (x : Blend A) (g : A ⟶ᵍ B) : Blend B where
  mat y := (x.mat y).submatrix (g y).symm (g y).symm
  inv y := (x.inv y).submatrix (g y).symm (g y).symm
  score y := x.score y ∘ (g y).symm

lemma Light.perm {x : Blend A} (hx : x.Light) (g : A ⟶ᵍ B) : (x.perm g).Light := by
  obtain ⟨s, hs⟩ := hx.entries
  obtain ⟨b, hb⟩ := hx.bound
  refine ⟨.mk_mi _ (fun y => ?_) ⟨b, fun y i => hb y _⟩, s, fun y i j => hs y _ _⟩
  dsimp [Spin.perm]
  rw [Matrix.submatrix_mul_equiv, hx.mi, Matrix.submatrix_one_equiv]


def layers {R : Type} (P : Slots) (X : P → Matrix R R ℚ) : Matrix (P × R) (P × R) ℚ :=
  Matrix.of fun a b => if a.1 = b.1 then X b.1 a.2 b.2 else 0

def stack (P : Slots) (x : P → Blend A) : Blend (frame.copy P ▣ A) where
  mat y := layers P fun i => (x i).mat y
  inv y := layers P fun i => (x i).inv y
  score y := fun j => (x j.1).score y j.2


lemma layers_inv {R : Type} [Fintype R] [DecidableEq R] (P : Slots)
    (X Y : P → Matrix R R ℚ) (h : ∀ i, X i * Y i = 1) :
    layers P X * layers P Y = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · by_cases hij : i = j
    · simpa [layers, hij, Matrix.mul_apply, Matrix.one_apply]
        using congrArg (fun m => m a b) (h j)
    · simp [layers, hij]
  · intro k hk
    simp [layers, hk]

lemma Light.stack (P : Slots) {x : P → Blend A} (hx : ∀ i, (x i).Light) :
    (stack P x).Light := by
  choose b hb using fun i => (hx i).bound
  choose s hs using fun i => (hx i).entries
  let : ∀ y, DecidableEq ((frame.copy P ▣ A) y) :=
    fun y => inferInstanceAs (DecidableEq (P × A y))
  refine ⟨.mk_mi _ (fun y => layers_inv _ _ _ fun i => (hx i).mi y)
    ⟨Finset.univ.sup' Finset.univ_nonempty b, fun y i =>
      (hb i.1 y i.2).trans (Finset.le_sup' b (Finset.mem_univ _))⟩,
    insert 0 (Finset.univ.biUnion s), ?_⟩
  rintro y ⟨i, r⟩ ⟨j, r'⟩
  simp only [Spin.stack, layers, Matrix.of_apply]
  have sub := Finset.Subset.trans
    (Finset.subset_biUnion_of_mem s (Finset.mem_univ j)) (Finset.subset_insert 0 _)
  split
  · exact ⟨sub (hs j y r r').1, sub (hs j y r r').2⟩
  · simp


def mix (P : Slots) (g : P.GLQ) (x : Blend (frame.copy P ▣ A)) :
    Blend (frame.copy P ▣ A) where
  mat y := mixMat ℚ P A.rows g y * x.mat y
  inv y := x.inv y * mixMat ℚ P A.rows g.symm y
  score := x.score

lemma Light.mix (P : Slots) (g : P.GLQ) {x : Blend (frame.copy P ▣ A)} (hx : x.Light) :
    (mix P g x).Light := by
  obtain ⟨s, hs⟩ := hx.entries
  let left : P × (P → s) → ℚ := fun (j, v) => ∑ k, entry P g j k * (v k).val
  let right : P × (P → s) → ℚ := fun (j, v) => ∑ k, (v k).val * entry P g.symm k j
  let : ∀ y, DecidableEq ((frame.copy P ▣ A) y) :=
    fun y => inferInstanceAs (DecidableEq (P × A y))
  refine ⟨.mk_mi _ ?_ hx.bound,
    Finset.univ.image left ∪ Finset.univ.image right, ?_⟩
  · intro y
    dsimp only [Spin.mix]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (x.mat y), hx.mi, one_mul]
    exact mixMat_inv ℚ P A.rows g.symm y
  · intro y i j
    dsimp only [Spin.mix]
    constructor
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨i.1, fun k => ⟨_, (hs y (k, i.2) j).1⟩⟩, Finset.mem_univ _, ?_⟩)
      rw [mixMat_mul]
      simp [left]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨j.1, fun k => ⟨_, (hs y i (k, j.2)).2⟩⟩, Finset.mem_univ _, ?_⟩)
      rw [Matrix.mul_apply]
      change _ = ∑ k : P × A y, x.inv y i k * mixMat ℚ P A.rows g.symm y k j
      rw [Fintype.sum_prod_type]
      simp [mixMat, RowsMat.prod,
        Matrix.one_apply, glBlock, right]

section Deck

/-- The deck for a blend. -/
abbrev tracks {τ K : Type} [Field K] [CharZero K] {S : Setup K Coord}
    {D : Decor τ} (F : Printer S D) (x : Blend A) : F.X (input A) :=
  F.deck (input A) (x.lane (Rat.castHom K))

variable {τ K : Type} [Field K] [CharZero K] {S : Setup K Coord}
    {D : Decor τ} (F : Printer S D) [F.Ink]

lemma near_lane (x : Blend A) (u : Ultrafilter Coord) :
    Near u (x.lane (Rat.castHom K)) :=
  .centered (.of_forall fun _ => centered_lane ..)


lemma iso_of_centered {K' R : Type} {x y : Gen K' R} (e : x.X ≃ y.X)
    (hx : x.Centered) (hy : y.Centered)
    (s : ∀ i, x.s i = y.s (e i)) (t : ∀ a i, x.T a i = y.T a (e i)) :
    x.Iso y e := by
  refine ⟨fun p i j => ?_, s, t⟩
  rw [hx.view_eq, hy.view_eq]
  exact imp_congr_right fun _ => e.injective.eq_iff.symm

lemma tracks_perm (x : Blend A) (g : A ⟶ᵍ B) :
    tracks F (x.perm g) = F.perm (inputGate g) (tracks F x) := by
  rw [tracks, tracks, ← Printer.Ink.deck_perm _ (near_lane _ _)]
  exact F.deck_iso (near_lane _ _) (.of_forall fun i =>
    ⟨(inputGate g i).symm, iso_of_centered _ (centered_lane ..)
      (centered_lane x (Rat.castHom K) i) (fun _ => rfl) (fun _ _ => rfl)⟩)

lemma tracks_tensor (x : Blend A) (y : Blend B) :
    tracks F (x.tensor y) = F.prod (tracks F x) (tracks F y) := by
  rw [tracks, tracks, tracks, ← Printer.Ink.deck_prod (near_lane _ _) (near_lane _ _)]
  refine F.deck_iso (near_lane _ _) (.of_forall fun i =>
    ⟨.refl _, iso_of_centered _ (centered_lane ..)
      (Gen.In.prod (centered_lane ..) (centered_lane ..)) (fun _ => rfl) (fun a b => ?_)⟩)
  exact map_mul (Rat.castHom K) (x.mat _ a.1 b.1) (y.mat _ a.2 b.2)

lemma tracks_mix (P : Slots) (g : P.GLQ) (x : Blend (frame.copy P ▣ A)) :
    tracks F (mix P g x) = F.mix P (A := input A) g (tracks F x) := by
  refine Eq.trans ?_ (Printer.Ink.deck_mix (F := F) P (A := input A) g (near_lane x _))
  refine F.deck_iso (near_lane _ _) (.of_forall fun i =>
    ⟨.refl _, ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun a b => ?_⟩⟩)
  change (((mixMat ℚ P A.rows g i.toY * x.mat i.toY) a b : ℚ) : K) =
    ∑ k, (entry P g a.1 k : K) * (x.mat i.toY (k, a.2) b : K)
  rw [mixMat_mul]
  simp

lemma tracks_scalar (A : frame) (s : ℝ) :
    tracks F (scalar A s) = (F.X (input A)).lift (F.X (input A)).o s := by
  rw [← Printer.Ink.deck_wire, ← Printer.Ink.deck_shift .wire]
  refine F.deck_iso (near_lane _ _) (.of_forall fun i =>
    ⟨.refl _, ⟨fun _ _ _ => Iff.rfl, fun _ => (zero_add _).symm,
      fun a b => ?_⟩⟩)
  change ((1 : Matrix (A i.toY) (A i.toY) ℚ).map (Rat.castHom K)) a b = _
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rfl


lemma tracks_stack (P : Slots) (x : P → Blend A) :
    tracks F (stack P x) = F.stk P (fun j => tracks F (x j)) := by
  let f := Rat.castHom K
  refine Eq.trans ?_ (Printer.Ink.deck_stack (F := F) P (fun j => (x j).lane f)
    (fun j => near_lane _ _))
  refine F.deck_iso (near_lane _ _) (.of_forall fun i =>
    ⟨⟨fun a => ⟨a.1, a.2⟩, fun b => (b.1, b.2), fun _ => rfl, fun _ => rfl⟩,
      iso_of_centered _ (centered_lane ..) ?_ (fun _ => ?_) (fun a b => ?_)⟩)
  · exact Gen.in_concat (fun j => centered_lane (x j) f i) le_rfl
  · rfl
  · change f (layers P (fun j => (x j).mat i.toY) a b) =
      if a.1 = b.1 then f ((x b.1).mat i.toY a.2 b.2) else 0
    simp [layers, apply_ite f]

lemma dilate_perm (x : Blend A) (g : A ⟶ᵍ B) (s : ℝ) :
    (x.perm g).dilate s = (x.dilate s).perm g := rfl

lemma dilate_tensor (x : Blend A) (y : Blend B) (s : ℝ) :
    (x.tensor y).dilate s = (x.dilate s).tensor (y.dilate s) := by
  simp [tensor, dilate, mul_add]

lemma dilate_scalar (A : frame) (s t : ℝ) :
    (scalar A s).dilate t = scalar A (t * s) := rfl

lemma dilate_mix (P : Slots) (g : P.GLQ) (x : Blend (frame.copy P ▣ A)) (s : ℝ) :
    (mix P g x).dilate s = mix P g (x.dilate s) := rfl

lemma dilate_stack (P : Slots) (x : P → Blend A) (s : ℝ) :
    (stack P x).dilate s = stack P (fun i => (x i).dilate s) := rfl

end Deck
end OAI.NumberTheory.BSD.RADCOM.CT.Spin
