module

public import OAI.NumberTheory.Langlands.ED.Section.Deck.Efface
public import OAI.NumberTheory.Langlands.ED.Section.Represent
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# The Kan extension

Universal cones define the additive Kan extension on bundles. This
extension is left exact and agrees up to isomorphism on lines, so by
effacement (`Good.short`) it is exact on positives.

Also we prove the mapping property from any additive functor on positives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}
  {J : Deck d C} {D : Set (Width d)}
  {X Y Z : C}

open Mor bip

/-- Restriction to lines. -/
@[instance_reducible] def Deck.restrict (J : Deck d C)
    {P : C → Prop} (F : Frag P R) : Diagram d R where
  obj W := F (J.line W)
  map f := F.map (J.line.map f)

structure Kan (J : Deck d C) (D : Set (Width d)) (A : Diagram d R) where
  F : Frag J.vb R
  cone (X : C) : Cone J D A X (F X)
  universal {X : C} (hx : J.vb X) : (cone X).Universal
  natural {X Y : C} (hx : J.vb X) (hy : J.vb Y) (f : Mor X Y)
    {W} (hw : W ∈ D) (g : Mor Y (J.line W)) :
    F.map f ≫ₐ (cone Y).val hw g = (cone X).val hw (f ≫ₐ g)

variable {A : Diagram d R}

namespace Kan

theorem exists_kan [Abel R] (J : Deck d C) (ha : Pen D A) : Nonempty (Kan J D A) := by
  have reps (X) : ∃ (B : R) (x : Cone J D A X B), J.vb X → x.Universal := by
    by_cases hx : J.vb X
    · obtain ⟨_,_,h⟩ := Cone.representable ha hx
      exact ⟨_,_,fun _ => h⟩
    · exact ⟨0, ⟨fun _ _ => 0, by intros; simp, by intros; simp⟩, fun h => (hx h).elim⟩
  choose b x u using reps
  have maps (X Y) (f : Mor X Y) : ∃ m : Mor (b X) (b Y), J.vb Y →
      ∀ ⦃W⦄ (hw : W ∈ D) g, m ≫ₐ (x Y).val hw g = (x X).val hw (f ≫ₐ g) := by
    by_cases hy : J.vb Y
    · obtain ⟨m,h⟩ := (u Y hy).lift ((x X).along f)
      exact ⟨m, fun _ => h⟩
    · exact ⟨0,fun k => (hy k).elim⟩
  choose m h using maps
  let F : Frag J.vb R := {
    obj := b
    map := m _ _
    id hx := (u _ hx).cancel (by intro; intros; rw [h _ _ _ hx, aid_seq, aid_seq])
    seq _ hy hz _ _ := (u _ hz).cancel (by
      intro W hw g
      rw [h _ _ _ hz, Mor.seq_assoc, Mor.seq_assoc, h _ _ _ hz, h _ _ _ hy])
    add _ hy _ _ := (u _ hy).cancel (by
      intro W hw g
      rw [h _ _ _ hy, add_seq, add_seq, h _ _ _ hy, h _ _ _ hy, Cone.add])
  }
  exact ⟨F,x,u _,fun _ hy f _ hw => h _ _ f hy hw⟩

variable (K : Kan J D A)

/-- Components of the counit, totalized. -/
def ε (W) : Mor (K.F (J.line W)) (A W) :=
  by classical exact if hw : W ∈ D then (K.cone _).val hw (aid _) else 0

lemma ε_val {W} (hw : W ∈ D) : K.ε W = (K.cone _).val hw (aid _) := by
  rw [ε, dite_eq_left hw]

lemma ε_natural : (J.restrict K.F).Natural A D K.ε := by
  intro W V hw hv f
  show K.F.map (J.line.map f) ≫ₐ _ = _
  rw [K.ε_val hv, K.ε_val hw, K.natural (J.vb_line W) (J.vb_line V),
    ← (K.cone _).natural hw hv, seq_aid, aid_seq]

@[instance_reducible] def pos : Frag (J.Pos D) R :=
  K.F.restrict fun _ => Deck.Pos.vb

lemma full (G : Frag (J.Pos D) R) {u : ∀ W, Mor (G (J.line W)) (A W)}
    (hu : (J.restrict G).Natural A D u) :
    ∃ f, G.Natural K.pos f ∧ ∀ W ∈ D, f (J.line W) ≫ₐ K.ε W = u W := by
  have lift (X) : ∃ m : Mor (G X) (K.F X), J.Pos D X →
      ∀ ⦃W⦄ (hw : W ∈ D) g, m ≫ₐ (K.cone X).val hw g = G.map g ≫ₐ u W := by
    by_cases hx : J.Pos D X
    · let x : Cone J D A X (G X) := {
        val _ f := G.map f ≫ₐ u _
        add hw _ _ := by rw [G.add hx (.line hw), add_seq]
        natural hw hv _ a := by
          rw [G.seq hx (.line hw) (.line hv), Mor.seq_assoc, Mor.seq_assoc, ← hu hw hv a]
          rfl }
      obtain ⟨m,h⟩ := (K.universal hx.vb).lift x
      exact ⟨m, fun _ => h⟩
    · exact ⟨0,fun k => (hx k).elim⟩
  choose f h using lift
  refine ⟨f, ?_, ?_⟩
  · intro X Y hx hy a
    change _ = _ ≫ₐ K.F.map a
    apply (K.universal hy.vb).cancel
    intro W hw g
    rw [Mor.seq_assoc, Mor.seq_assoc, h _ hy, K.natural hx.vb hy.vb,
      h _ hx, G.seq hx hy (.line hw), Mor.seq_assoc]
  · intro W hw
    rw [K.ε_val hw, h _ (.line hw), G.id (.line hw), aid_seq]

lemma faithful {G : Frag (J.Pos D) R} {f g} (hf : G.Natural K.pos f)
    (hg : G.Natural K.pos g)
    (h : ∀ W ∈ D, f (J.line W) = g (J.line W))
    (hx : J.Pos D X) : f X = g X := by
  apply (K.universal hx.vb).cancel
  intro W hw a
  have aux : K.pos.map a ≫ₐ K.ε W = (K.cone X).val hw a := by
    show K.F.map a ≫ₐ _ = _
    rw [K.ε_val hw, K.natural hx.vb (J.vb_line W), seq_aid]
  rw [← aux, ← Mor.seq_assoc, ← Mor.seq_assoc, ← hf hx (.line hw), ← hg hx (.line hw), h W hw]

variable [Abel R]

lemma ε_iso (ha : Pen D A) {W} (hw : W ∈ D) : IsIso (K.ε W) := by
  rw [K.ε_val hw]
  obtain ⟨m,h⟩ := (K.universal (J.vb_line W)).lift (Cone.line J ha hw)
  refine ⟨m, ?_, (h hw _).trans (Cone.line_id ha hw)⟩
  apply (K.universal (J.vb_line W)).cancel
  intro V hv f
  rw [Mor.seq_assoc, h, aid_seq]
  simp only [Cone.line]
  rw [← Cone.natural _ hw hv, J.line_unline, aid_seq]

lemma good (ha : Pen D A) : J.Good D K.F where
  left {X Y Z} hx hz {i p} hs := by
    have hy := J.closed.extension hx hz hs
    constructor
    · apply monic_of_cancel
      intro T m n h
      apply (K.universal hx).cancel
      intro W hw f
      change ((K.cone X).pre m).val _ _ = ((K.cone X).pre n).val _ _
      refine Cone.detect ha hs hz ?_ hw f
      intro V hv g
      dsimp only [Cone.pre]
      rw [← K.natural hx hy, ← Mor.seq_assoc, ← Mor.seq_assoc, h]
    · let k := (K.F.map p).ker.incl
      have key : ∃ a, a ≫ₐ K.F.map i = k := by
        let y := (K.cone Y).pre k
        obtain ⟨x,h⟩ := Cone.extend ha hs hz y (by
          intro W hw g
          dsimp only [y,Cone.pre]
          rw [← K.natural hy hz, ← Mor.seq_assoc, ker_incl_seq, zero_seq])
        obtain ⟨a,ha⟩ := (K.universal hx).lift x
        use a
        apply (K.universal hy).cancel
        intro W hw f
        rw [Mor.seq_assoc, K.natural hx hy, ha, h]; rfl
      intro b
      constructor
      · intro hb
        obtain ⟨x,rfl⟩ := (K.F.map p).exact_ker.exists_of_eq_zero hb
        obtain ⟨a,ha⟩ := key
        exact ⟨a x, by rw [← seq_apply, ha]⟩
      · rintro ⟨x,rfl⟩
        rw [← seq_apply, ← K.F.seq hx hy hz, hs.exact.seq_eq_zero, K.F.zero hx hz]
        simp
  axis {W} hw j := by
    let V := W + axis j
    let U := V + axis j
    have hv : V ∈ D := ha.front.step hw j
    have hu : U ∈ D := ha.front.step hv j
    have v := J.vb_line V
    have u := J.vb_line U
    rw [← K.F.bipIso_desc v v (J.closed.bip v v) u, K.F.neg v u]
    apply (IsoA.hom_epic _).seq
    let e := (K.ε_iso ha hv).iso
    let z := desc (-K.F.map (J.line.map (t V j))) (K.F.map (J.line.map (s V j)))
    have ep : (z ≫ₐ K.ε U).Epic := by
      have eq : z ≫ₐ K.ε U =
          (bip.iso e e).hom ≫ₐ desc (-A.map (t V j)) (A.map (s V j)) := by
        apply ext_out
        · simp only [z, bip.iso]
          simp
          exact K.ε_natural hv hu (t V j)
        · simp only [z, bip.iso]
          simp
          exact K.ε_natural hv hu (s V j)
      rw [eq]
      exact (IsoA.hom_epic _).seq (ha.short hw j).epic
    intro x
    obtain ⟨y,hy⟩ := ep (K.ε U x)
    rw [seq_apply] at hy
    exact ⟨y, (K.ε_iso ha hu).monic hy⟩

end Kan

end OAI.NumberTheory.Langlands.ED.Section
