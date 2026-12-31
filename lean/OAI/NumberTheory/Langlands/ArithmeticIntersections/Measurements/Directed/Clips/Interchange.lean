module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Pile
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Interchange a small leg and a wire

Paper 1 `measurements:D:prices`(4), given a fitting direct sum of units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}

theorem Cipher.rewire {A B X : Ports C} {p : Price C H}
    {I : Type} [Finite I] {U : Format (H × ℝ) I} {t x y}
    (hp : p.Law good) (h : Cipher p good A X U t x y) {e} (k : Rewire A B e) :
    Cipher p good B X U t (fun i => e.inv ≫ₐ x i) (fun i => y i ≫ₐ e.hom) where
  read := by simpa using h.read.rewire k.symm (.refl _)
  write := by simpa using h.write.rewire (.refl _) k
  read_le := by simpa using (hp.rewire h.read k.symm (.refl _)).le.trans h.read_le
  write_le := by simpa using (hp.rewire h.write (.refl _) k).le.trans h.write_le
  total := by simpa using h.total

namespace Bus

variable {A B : Ports C} {I : Type} (P : BiproData (fun _ : I => tUnit C))

abbrev leaf (r : ℝ) := Ports.leaf P.obj r 1

def inc (x : C) (i : I) : Mor x (x ⊗ₒ P.obj) :=
  (tRUnit x).inv ≫ₐ x ◁ₐ P.incl i

def proj (x : C) (i : I) : Mor (x ⊗ₒ P.obj) x :=
  x ◁ₐ P.proj i ≫ₐ (tRUnit x).hom

variable [Finite I] {p : Price C H} (hp : p.Law good)
variable {t : I → ℝ} (h : Fits p good P t)

include hp h in
/-- The simultaneous cheaply tagged gates. -/
theorem cipher (ga : A.Good good) (r) :
    Cipher p good A (A ⊗ₚ leaf P r) (.single (0,r)) t
      (inc P A.obj) (proj P A.obj) := by
  have key : Signal p good 1 1 t P.incl P.proj := by
    refine ⟨hp.good_unit,h.obj,h.incl,h.proj,?_⟩
    let := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype]
    exact P.total
  have k := instant hp (r := r) .one (.leaf h.obj) .one .leaf key
  exact Cipher.rewire hp (Cipher.spectator hp ga k) (.runit A)

omit [Finite I] in
theorem diag (x) (i) : inc P x i ≫ₐ proj P x i = aid _ := by
  unfold inc proj
  rw [Mor.seq_assoc, ← Mor.seq_assoc (x ◁ₐ _), ← wl_seq, P.diag]
  simp

omit [Finite I] in
theorem off (x) {i j} (h : i ≠ j) : inc P x i ≫ₐ proj P x j = 0 := by
  unfold inc proj
  rw [Mor.seq_assoc, ← Mor.seq_assoc (x ◁ₐ _), ← wl_seq, P.off h]
  simp

variable {L : Type} [Finite L] {F : Format (H × ℝ) L} {s : L → ℝ} {r : ℝ}
include hp h

/-- Unpack an input wire into a small leg. -/
theorem input {f} (hf : Allowed good (A ⊗ₚ leaf P r) B F s f) :
    let G := (Format.single (0,r) (α := I)).prod F
    let u := fun i : I × L => t i.1 + s i.2
    let g := fun i : I × L => inc P A.obj i.1 ≫ₐ f i.2
    Allowed good A B G u g ∧
      p.val A B G u g = p.val (A ⊗ₚ leaf P r) B F s f := by
  have e := cipher P hp h hf.source.left r
  exact ⟨e.read.seq hf, Cipher.input hp e hf⟩

omit [Finite L] in
/-- Conversely, a small leg packs into an input wire. -/
theorem input_pack {g : I × L → Mor A.obj B.obj} (hs : F.LocalSum s)
    (hg : Allowed good A B ((Format.single (0,r)).prod F) (fun i => t i.1 + s i.2) g) :
    ∃! f, Allowed good (A ⊗ₚ leaf P r) B F s f ∧ ∀ i l, inc P A.obj i ≫ₐ f l = g (i,l) := by
  let := Fintype.ofFinite I
  have e := cipher P hp h hg.source r
  refine ⟨fun l => ∑ i, proj P A.obj i ≫ₐ g (i,l),
    ⟨⟨e.read.target, hg.target, hs, fun l =>
      Runs.sum _ fun i _ => (e.write.runs i).seq (hg.runs (i,l))⟩, ?_⟩, ?_⟩
  · intro i l
    rw [Mor.seq_sum, Finset.sum_eq_single i]
    · rw [← Mor.seq_assoc, diag, Mor.aid_seq]
    · exact fun j _ hj => by rw [← Mor.seq_assoc, off _ _ hj.symm, Mor.zero_seq]
    · simp
  · rintro f ⟨_,hf⟩
    funext l
    have et := e.total
    rw [finsum_eq_sum_of_fintype] at et
    simp_rw [← hf, ← Mor.seq_assoc]
    rw [← Mor.sum_seq, et, Mor.aid_seq]

/-- Unpack an output wire into a small leg. -/
theorem output {f} (hf : Allowed good A (B ⊗ₚ leaf P r) F s f) :
    let G := F.prod (Format.single (0,r) (α := I))
    let u := fun i : L × I => s i.1 + -t i.2
    let g := fun i : L × I => f i.1 ≫ₐ proj P B.obj i.2
    Allowed good A B G u g ∧
      p.val A B G u g = p.val A (B ⊗ₚ leaf P r) F s f := by
  have e := cipher P hp h hf.target.left r
  exact ⟨hf.seq e.write, Cipher.output hp e hf⟩

omit [Finite L] in
theorem output_pack {g : L × I → Mor A.obj B.obj} (hs : F.LocalSum s)
    (hg : Allowed good A B (F.prod (.single (0,r))) (fun i => s i.1 + -t i.2) g) :
    ∃! f, Allowed good A (B ⊗ₚ leaf P r) F s f ∧ ∀ i l, f l ≫ₐ proj P B.obj i = g (l,i) := by
  let := Fintype.ofFinite I
  have e := cipher P hp h hg.target r
  refine ⟨fun l => ∑ i, g (l,i) ≫ₐ inc P B.obj i,
    ⟨⟨hg.source, e.read.target, hs, fun l =>
      Runs.sum _ fun i _ => (hg.runs (l,i)).seq (e.read.runs i)⟩, ?_⟩, ?_⟩
  · intro i l
    rw [Mor.sum_seq, Finset.sum_eq_single i]
    · rw [Mor.seq_assoc, diag, Mor.seq_aid]
    · exact fun j _ hj => by rw [Mor.seq_assoc, off _ _ hj, Mor.seq_zero]
    · simp
  · rintro f ⟨_,hf⟩
    funext l
    have et := e.total
    rw [finsum_eq_sum_of_fintype] at et
    simp_rw [← hf, Mor.seq_assoc]
    rw [← Mor.seq_sum, et, Mor.seq_aid]

end Bus

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips
