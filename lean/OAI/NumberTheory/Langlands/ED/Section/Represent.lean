module

public import OAI.NumberTheory.Langlands.ED.Section.Cone
import OAI.NumberTheory.Langlands.ED.Section.Branch
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Representability of cones

Following left exactness, any bundle cone is representable thanks to
copresentations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}
  {J : Deck d C} {D : Set (Width d)} {A : Diagram d R}
  {X Y Z : C}

open Mor bip

namespace Deck

/-- Express a morphism by an arrow. -/
def unline (J : Deck d C) {W V} (f : Mor (J.line W) (J.line V)) : Arrow W V :=
  ((J.bijective W V).2 f).choose

lemma line_unline {W V} (f : Mor (J.line W) (J.line V)) :
    J.line.map (J.unline f) = f :=
  ((J.bijective W V).2 f).choose_spec

lemma unline_line (J : Deck d C) {W V} (f : Arrow W V) :
    J.unline (J.line.map f) = f :=
  (J.bijective W V).1 (J.line_unline _)

end Deck

namespace Cone

variable {S T : R}

structure Universal (x : Cone J D A X S) : Prop where
  lift {T : R} (t : Cone J D A X T) :
    ∃ m : Mor T S, ∀ ⦃W⦄ (hw : W ∈ D) f, m ≫ₐ x.val hw f = t.val hw f
  cancel {T : R} {m n : Mor T S}
    (h : ∀ ⦃W⦄ (hw : W ∈ D) f, m ≫ₐ x.val hw f = n ≫ₐ x.val hw f) : m = n

variable [Abel R]

/-- On a line. -/
def line (J : Deck d C) (ha : Pen D A) {W} (hw : W ∈ D) :
    Cone J D A (J.line W) (A W) where
  val _ f := A.map (J.unline f)
  add hv f g := by
    rw [← ha.add hw hv]
    congr 1
    apply (J.bijective _ _).1
    dsimp only
    rw [J.line_add, J.line_unline, J.line_unline, J.line_unline]
  natural hv hu f g := by
    rw [← ha.comp hw hv hu]
    congr 1
    apply (J.bijective _ _).1
    dsimp only
    rw [J.line_comp, J.line_unline, J.line_unline]

lemma line_id (ha : Pen D A) {W} (hw : W ∈ D) :
    (line J ha hw).val hw (aid _) = aid _ := by
  rw [← J.line_id]
  simp only [line, J.unline_line, ha.id hw]

lemma universal_line (ha : Pen D A) {W} (hw : W ∈ D) :
    (line J ha hw).Universal where
  lift t := by
    use t.val hw (aid _)
    intro V hv f
    dsimp only [line]
    rw [← t.natural hw hv, J.line_unline, aid_seq]
  cancel h := by simpa [line_id] using h hw (aid _)

variable (J D A) in
def Representable (X : C) : Prop := ∃ (S : R) (x : Cone J D A X S), x.Universal

omit [Abel R] in
lemma Representable.zero : Representable J D A 0 := by
  let x : Cone J D A 0 0 := {
    val := fun _ _ => 0
    add := by intros; simp
    natural := by intros; simp }
  refine ⟨_,x,?_,?_⟩
  · intro T t
    use 0
    intro W hw f
    have : f = 0 := by rw [← aid_seq f, aid_zero, zero_seq]
    rw [this, zero_seq, t.zero]
  · intro T m n _
    rw [← seq_aid m, ← seq_aid n, aid_zero, seq_zero, seq_zero]

omit [Abel R] in
lemma Representable.both (hx : Representable J D A X) (hy : Representable J D A Y) :
    Representable J D A (bip X Y) := by
  obtain ⟨S,x,hx⟩ := hx
  obtain ⟨T,y,hy⟩ := hy
  let b : Cone J D A (bip X Y) (bip S T) := {
    val hw f := desc (x.val hw (inl ≫ₐ f)) (y.val hw (inr ≫ₐ f))
    add hw f g := by apply ext_out <;> simp [seq_add, x.add, y.add]
    natural hw hv f a := by
      apply ext_out <;> simp
      · rw [← Mor.seq_assoc, x.natural hw]
      · rw [← Mor.seq_assoc, y.natural hw] }
  refine ⟨_,b,?_,?_⟩
  · intro U t
    obtain ⟨m,hm⟩ := hx.lift (t.along fst)
    obtain ⟨n,hn⟩ := hy.lift (t.along snd)
    dsimp only [along] at hm hn
    use lift m n
    intro W hw f
    simp [lift, b, add_seq, hm, hn]
    rw [← t.add, ← Mor.seq_assoc, ← Mor.seq_assoc, ← add_seq, total, aid_seq]
  · intro U m n h
    apply ext_in
    · apply hx.cancel
      intro W hw f
      simpa [b, y.zero, desc] using h hw (fst ≫ₐ f)
    · apply hy.cancel
      intro W hw f
      simpa [b, x.zero, desc] using h hw (snd ≫ₐ f)

theorem Representable.kernel (ha : Pen D A)
    {L M : C} {i : Mor X Y} {p : Mor Y Z} {j : Mor Z L} {q : Mor L M}
    (s : ShortExactA i p) (t : ShortExactA j q)
    (hz : J.vb Z) (hm : J.vb M)
    (hy : Representable J D A Y) (hl : Representable J D A L) : Representable J D A X := by
  obtain ⟨S,y,hy⟩ := hy
  obtain ⟨T,l,hl⟩ := hl
  obtain ⟨d,hd⟩ := hl.lift (y.along (p ≫ₐ j))
  dsimp only [along] at hd
  let k := d.ker.incl
  let w := y.pre k
  have hz' : ∀ ⦃W⦄ (hw : W ∈ D) g, w.val hw (p ≫ₐ g) = 0 := by
    intro W hw g
    have : (w.along p).val hw g = ((w.along p).pre 0).val hw g :=
      detect ha t hm (by
        intro V hv f
        simp only [along, pre, w]
        rw [← Mor.seq_assoc p, ← hd, ← Mor.seq_assoc, d.ker_incl_seq]
        simp) hw g
    simpa [along, pre] using this
  obtain ⟨x,hx⟩ := extend ha s hz w hz'
  dsimp only [w, pre] at hx
  refine ⟨_,x,?_,?_⟩
  · intro U u
    obtain ⟨m,hm'⟩ := hy.lift (u.along i)
    dsimp only [along] at hm'
    have e : m ≫ₐ d = 0 := by
      apply hl.cancel
      intro W hw f
      rw [Mor.seq_assoc, hd, hm', Mor.seq_assoc p, ← Mor.seq_assoc, s.exact.seq_eq_zero,
        zero_seq, u.zero, zero_seq]
    obtain ⟨n,hn⟩ : ∃ n, n ≫ₐ k = m :=
      ⟨_, d.exact_ker.lift_seq d.ker.incl_monic m e⟩
    use n
    intro W hw f
    change (x.pre n).val _ _ = _
    refine detect ha s hz ?_ hw f
    intro V hv g
    dsimp only [pre]
    rw [hx, ← Mor.seq_assoc, hn, hm']
  · intro U m n h
    apply (show k.Monic from d.ker.incl_monic).cancel.mp
    apply hy.cancel
    intro W hw f
    rw [Mor.seq_assoc, Mor.seq_assoc, ← hx, h]

theorem representable (ha : Pen D A) (hx : J.vb X) : Representable J D A X := by
  have copies_line {W} (hw : W ∈ D) (k : ℕ) :
      Representable J D A (copies (J.line W) k) := by
    induction k with
    | zero => exact Representable.zero
    | succ k ih => exact Representable.both ⟨_, _, universal_line ha hw⟩ ih
  obtain ⟨W, hw⟩ := ha.front.ne
  obtain ⟨_,_,_,_,_,hz,s⟩ := J.embed hx W
  obtain ⟨_,_,_,_,_,hm,t⟩ := J.embed hz W
  exact Representable.kernel ha s t hz hm
    (copies_line (ha.front.add hw (forward_ample.nsmul _)) _)
    (copies_line (ha.front.add hw (forward_ample.nsmul _)) _)

end Cone

end OAI.NumberTheory.Langlands.ED.Section
