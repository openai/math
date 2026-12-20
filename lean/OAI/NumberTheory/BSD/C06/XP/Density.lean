module

public import OAI.NumberTheory.BSD.C06.XP.Geometry
import OAI.NumberTheory.BSD.AG.VB.LineSection
import OAI.NumberTheory.BSD.AG.Nary.IsPerm
import OAI.NumberTheory.BSD.AG.VB.Pi
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Density for external products

In product geometry, split bundles cogenerate. In positive arity
pure arrows suffice for comparison. In any arity they suffice given
linearity.

Also basic lemmas on positive pencil setups of products and their sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage AG

namespace AG.Line.Setup

section

variable {X : Space} {P P' : Type}

/-- Enlarging the set of pencil degrees. -/
theorem Good.of_subset {s : Setup X P} {t : Setup X P'} (h : s.Good)
    (incl : ∀ p, ∃ q, Nonempty (Iso (s.d p) (t.d q))) : t.Good := by
  intro I L ht
  have hs : s.Stable L := by
    refine ⟨ht.nonempty, fun i p => ?_⟩
    obtain ⟨q, ⟨e⟩⟩ := incl p
    obtain ⟨j, ⟨f⟩⟩ := ht.add i q
    exact ⟨j, ⟨(Iso.add (.refl _) e).trans f⟩⟩
  have g := h L hs
  refine ⟨ht, g.embed, ?_, fun ses => g.coker ses, ?_⟩
  · intro A Q split step
    refine g.reach A Q split ?_
    intro i p j f
    obtain ⟨q, ⟨e⟩⟩ := incl p
    exact step i q j ((Iso.add (.refl _) e.symm).trans f)
  · intro back
    refine g.all ?_
    intro i p
    obtain ⟨q, ⟨e⟩⟩ := incl p
    obtain ⟨j, ⟨f⟩⟩ := back i q
    exact ⟨j, ⟨(Iso.sub (.refl _) e).trans f⟩⟩

variable (s : Setup X P)

/-- A domain closed under forward and backward steps. -/
def lattice : List (P ⊕ P) → Line X
  | [] => 0
  | .inl p :: ps => lattice ps + s.d p
  | .inr p :: ps => lattice ps - s.d p

theorem lattice_stable : s.Stable s.lattice where
  nonempty := ⟨[]⟩
  add ps p := ⟨.inl p :: ps, by rw [lattice]; exact ⟨.refl _⟩⟩

theorem lattice_sub (ps) (p) :
    ∃ qs, Nonempty (Iso (s.lattice ps - s.d p) (s.lattice qs)) :=
  ⟨.inr p :: ps, by rw [lattice]; exact ⟨.refl _⟩⟩

end

variable {ι : Type} [Fintype ι] {X : ι → Space} {Y : Space}
variable {P J : ι → Type}
variable (p : ∀ i, Hom Y (X i))

open Finset in
private theorem combine_step (i : ι) (L M : ∀ j, Line (X j))
    (A : Line (X i)) (h : ∀ j, j ≠ i → M j = L j) :
    ∃ B, ((∑ j, (L j).pull (p j)) + A.pull (p i) =
            (L i + A).pull (p i) + B)
      ∧ (∑ j, (M j).pull (p j)) = (M i).pull (p i) + B := by
  classical
  refine ⟨_, ?_, (add_sum_erase _ (fun j => (M j).pull (p j)) (mem_univ i)).symm⟩
  rw [← add_sum_erase _ (fun j => (L j).pull (p j)) (mem_univ i),
    add_right_comm, add_pull]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1])

theorem combine_add_eq (i : ι) (L M : ∀ j, Line (X j))
    (A : Line (X i)) (hi : M i = L i + A) (h : ∀ j, j ≠ i → M j = L j) :
    (∑ j, (L j).pull (p j)) + A.pull (p i) = ∑ j, (M j).pull (p j) := by
  obtain ⟨B, hL, hM⟩ := combine_step p i L M A h
  rw [hL, hM, hi]

/-- Family of split lines. -/
def combineFamily (L : ∀ i, J i → Line (X i)) (a : ∀ i, J i) : Line Y :=
  ∑ i, (L i (a i)).pull (p i)

private theorem combineFamily_step (L : ∀ i, J i → Line (X i)) (a : ∀ i, J i)
    (i : ι) (A : Line (X i)) (b : J i) (e : Iso (L i (a i) + A) (L i b)) :
    ∃ a', Nonempty (Iso (combineFamily p L a + A.pull (p i)) (combineFamily p L a')) := by
  classical
  let a' := Function.update a i b
  obtain ⟨B, hL, hM⟩ := combine_step p i (fun j => L j (a j)) (fun j => L j (a' j)) A
    (fun j hj => congrArg _ (Function.update_of_ne hj _ _))
  refine ⟨a', ?_⟩
  rw [combineFamily, combineFamily, hL, hM, show a' i = b from Function.update_self ..]
  exact ⟨(e.pull _).add (.refl _)⟩

variable {s : ∀ i, Setup (X i) (P i)} {L : ∀ i, J i → Line (X i)}

theorem combine_stable (h : ∀ i, (s i).Stable (L i)) :
    (combine p s).Stable (combineFamily p L) where
  nonempty := ⟨fun i => (h i).nonempty.some⟩
  add a z := by
    obtain ⟨b, ⟨e⟩⟩ := (h z.1).add (a z.1) z.2
    exact combineFamily_step p L a z.1 _ b e

theorem combine_sub (h : ∀ i a q, ∃ b, Nonempty (Iso (L i a - (s i).d q) (L i b)))
    (a) (z) :
    ∃ a', Nonempty (Iso (combineFamily p L a - (combine p s).d z)
      (combineFamily p L a')) := by
  obtain ⟨b, ⟨e⟩⟩ := h z.1 (a z.1) z.2
  rw [sub_eq_add_neg] at e
  have H := combineFamily_step p L a z.1 _ b e
  rw [neg_pull, ← sub_eq_add_neg] at H
  exact H

end AG.Line.Setup

/-! ## Künneth -/

namespace LexMod

variable {Y : Space} {K : Type} [CommRing K]

section
variable {ι : Type} [Finite ι] {X : ι → Space} {p : ∀ i, AG.Hom Y (X i)}
variable [Over K Y] [∀ i, Over K (X i)]

section
variable {U V : ∀ i, VB (X i)}

theorem split_induction (h : HomKunneth K p) (P : (splitVB p U ⟶ᵥ splitVB p V) → Prop)
    (smul : ∀ (r : K) f, P (r • splitHom p f))
    (add : ∀ a b, P a → P b → P (a + b)) (a) : P a := by
  obtain ⟨a, rfl⟩ := (h.equiv U V).surjective a
  induction a using PiTensorProduct.induction_on with
  | smul_tprod => rw [map_smul, h.equiv_tprod]; exact smul _ _
  | add _ _ ha hb => rw [_root_.map_add]; exact add _ _ ha hb

theorem splitHom_update_smul (h : HomKunneth K p) [DecidableEq ι] (i : ι) (r : K)
    (f : ∀ j, U j ⟶ᵥ V j) :
    splitHom p (Function.update f i (r • f i)) = r • splitHom p f := by
  unfold splitHom
  rw [← h.equiv_tprod, MultilinearMap.map_update_smul, Function.update_eq_self, map_smul,
    h.equiv_tprod]

end

theorem SplitCogen.dense [Nonempty ι] (g : SplitCogen p) (h : HomKunneth K p) :
    SplitDense p where
  toSplitCogen := g
  induction _ pure add := by
    classical
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact split_induction h _ (fun _ _ => by rw [← splitHom_update_smul h i]; exact pure _) add

theorem SplitCogen.denseFor {T : LexChart} [Over K T.X] {C : Stage}
    {p : ∀ i, AG.Hom T.X (X i)} {G H : LexMod T C} {s : C.Scalars K}
    (g : SplitCogen p) (h : HomKunneth K p) (hG : G.IsLinear s) (hH : H.IsLinear s) :
    DenseFor p G H where
  toSplitCogen := g
  natural u v pure := by
    refine split_induction h _ ?_ ?_
    · intro r f
      show v.comp (G.map _ _ _) = (H.map _ _ _).comp u
      rw [hG.map_smul, hH.map_smul, Scalars.comp_act, Scalars.act_comp]
      exact congrArg _ (pure f)
    · intro a b ha hb
      rw [hom_add, hom_add, Obj.Hom.comp_add, Obj.Hom.add_comp, ha, hb]


omit [Over K Y] in
private theorem transportEmbed {W A B : VB Y} {n : ℕ}
    {f : W ⟶ᵥ VB.pi (fun _ : Fin n => A)} (hf : f.Inj) (e : A ≃ᵥ B) :
    ∃ g : W ⟶ᵥ VB.pi (fun _ : Fin n => B), g.Inj :=
  let iso := VB.Iso.pi (fun _ : Fin n => e)
  ⟨iso.hom.comp f, fun x => (iso.bij x).1.comp (hf x)⟩

theorem ProductOK.cogen (h : ProductOK K p) : SplitCogen p where
  embed W := by
    let := Fintype.ofFinite ι
    obtain ⟨P, s, _, hs⟩ := h.setups
    obtain ⟨a, n, _, hf⟩ :=
      (hs _ (Line.Setup.combine_stable p (fun i => (s i).lattice_stable))).embed W
    exact ⟨(fun i => ((s i).lattice (a i)).vb), n, transportEmbed hf
      (VB.prodTensorLine (fun i => ((s i).lattice (a i)).pull (p i))).symm⟩

theorem ProductOK.dense [Nonempty ι] (h : ProductOK K p) : SplitDense p :=
  h.cogen.dense h.kunneth

theorem ProductOK.denseFor {T : LexChart} [Over K T.X] {C : Stage}
    {p : ∀ i, AG.Hom T.X (X i)} {G H : LexMod T C} {s : C.Scalars K}
    (h : ProductOK K p) (hG : G.IsLinear s) (hH : H.IsLinear s) :
    DenseFor p G H :=
  h.cogen.denseFor h.kunneth hG hH

end

/-! ## Binary -/

variable {X : Bool → Space} {p : ∀ i, AG.Hom Y (X i)}

theorem SplitCogen.binary (h : SplitCogen p) : SplitCogen₂ (p false) (p true) where
  embed W := by
    obtain ⟨U, n, _, hf⟩ := h.embed W
    exact ⟨U false, U true, n, transportEmbed hf
      (VB.prodTensorBool (fun i => (U i).pull (p i)))⟩

theorem SplitDense.binary (h : SplitDense p) : SplitDense₂ (p false) (p true) where
  toSplitCogen₂ := h.toSplitCogen.binary
  induction {U U' V V'} P pure add a := by
    let S : ∀ i, VB (X i) := Bool.rec U V
    let T : ∀ i, VB (X i) := Bool.rec U' V'
    let e : splitVB p S ≃ᵥ splitVB₂ (p false) (p true) U V := VB.prodTensorBool _
    let d : splitVB p T ≃ᵥ splitVB₂ (p false) (p true) U' V' := VB.prodTensorBool _
    suffices ∀ b, P ((d.hom.comp b).comp e.inv) by
      have t := this (d.inv.comp (a.comp e.hom))
      rw [← VB.Hom.assoc d.hom, d.hom_inv, VB.Hom.id_comp,
        VB.Hom.assoc, e.hom_inv, VB.Hom.comp_id] at t
      exact t
    refine h.induction _ ?_ ?_
    · intro f
      have eq : d.hom.comp (splitHom p f) =
          (splitHom₂ (p false) (p true) (f false) (f true)).comp e.hom :=
        VB.prodTensorBool_natural _
      rw [eq, VB.Hom.assoc, e.hom_inv, VB.Hom.comp_id]
      exact pure _ _
    · intro b c hb hc
      rw [VB.Hom.comp_add, VB.Hom.add_comp]
      exact add _ _ hb hc

variable {X₁ X₂ : Space} [Over K Y] [Over K X₁] [Over K X₂]
variable {p : AG.Hom Y X₁} {q : AG.Hom Y X₂}

theorem ProductOK₂.dense (h : ProductOK₂ K p q) : SplitDense₂ p q := by
  let : ∀ i, Over K (Bool.rec X₁ X₂ i) := Bool.rec ‹_› ‹_›
  unfold ProductOK₂ at h
  exact (ProductOK.dense h).binary

theorem ProductOK₂.cogen (h : ProductOK₂ K p q) : SplitCogen₂ p q := h.dense.toSplitCogen₂

theorem ProductOK₂.left (h : ProductOK₂ K p q) : p.IsOver K := by
  let : ∀ i, Over K (Bool.rec X₁ X₂ i) := Bool.rec ‹_› ‹_›
  unfold ProductOK₂ at h
  exact (ProductOK.kunneth h).over false

theorem ProductOK₂.right (h : ProductOK₂ K p q) : q.IsOver K := by
  let : ∀ i, Over K (Bool.rec X₁ X₂ i) := Bool.rec ‹_› ‹_›
  unfold ProductOK₂ at h
  exact (ProductOK.kunneth h).over true

end LexMod
end OAI.NumberTheory.BSD
