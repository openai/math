module

public import OAI.NumberTheory.Langlands.ED.Mix.Device

/-! # Exits from the common deck: transmitting individual entries -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

section
variable {C : Ac} [SemTensor C] {X P Z : C}

def shift (x : IsoA (X ⊗ₒ P) Z) :
    AI ((tLeft P).seq (tLeft X)) (tLeft Z) where
  app Y := (tAssoc X P Y).symm.trans (x.tensor (.refl _))
  natural {Y Y'} f := by
    have h := tAssoc_nat (aid X) (aid P) f
    rw [tMap_aid] at h
    change X ◁ₐ (P ◁ₐ f) ≫ₐ (tAssoc ..).inv ≫ₐ x.hom ▷ₐ _ =
      ((tAssoc ..).inv ≫ₐ x.hom ▷ₐ _) ≫ₐ Z ◁ₐ f
    apply (tAssoc X P Y).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← h]
    simp [wl_seq_wr, wr_seq_wl]
end

variable {W : Ac.{0}} [Tensor W] {R S : Arith}
  {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S} {M : m.Mover F G} {P : W}

@[instance_reducible] def exitDeck {X Z : S.Bundle}
    (x : IsoA (X.inB ⊗ₒ G P) Z.inB) (Y : S.Bundle) :
    IsoA (deck G X Y P) (Z.inB ⊗ₒ Y.inB) :=
  x.tensor (.refl _)

section
variable {X Z Y : S.Bundle} (x : IsoA (X.inB ⊗ₒ G P) Z.inB)

theorem gen_exitDeck (Y : S.Bundle) :
    S.gen.map (exitDeck x Y).hom = S.gen.map x.hom ▷ₐ Y.gen := by
  change S.gen.map (x.hom ▷ₐ _) = _
  rw [gen_tensor, AF.map_aid]
  rfl

theorem rear_iso (Y : S.Bundle) :
    (rear (exitDeck x Y)).iso =
      (shift (X := X.gen) (P := S.gen (G P)) (S.gen.iso x)).app Y.gen := by
  apply IsoA.ext
  change (tAssoc ..).inv ≫ₐ S.gen.map (exitDeck x Y).hom = _
  rw [gen_exitDeck]
  rfl

theorem rear_entry {Y' : S.Bundle} (r : RelA Y.gen Y'.gen) :
    Sends (tLeft X.gen) (rear (exitDeck x Y)).iso (rear (exitDeck x Y')).iso
      ((tLeft (S.gen (G P))).relMap r) ((tLeft Z.gen).relMap r) := by
  rw [Sends, rear_iso, rear_iso, ← (tLeft_exact _).seq_relMap]
  exact AI.relMap_natural ..

theorem rear_base (X Y : S.Bundle) (r : RelA (aft G Y P) (aft G Y P)) :
    let x := IsoA.refl (X.inB ⊗ₒ G P)
    Sends (tLeft X.gen) (rear (exitDeck (Z := X.tensor (G.bundle P)) x Y)).iso
      (rear (exitDeck (Z := X.tensor (G.bundle P)) x Y)).iso r
      ((tAssoc ..).hom.asRel ≫ᵣ (tLeft X.gen).relMap r ≫ᵣ (tAssoc ..).inv.asRel) := by
  dsimp only
  rw [Sends, rear_iso]
  have h : S.gen.iso (IsoA.refl (X.inB ⊗ₒ G P)) =
      IsoA.refl (X.gen ⊗ₒ S.gen (G P)) := IsoA.ext (S.gen.map_aid _)
  rw [h]
  let i := tAssoc X.gen (S.gen (G P)) Y.gen
  have eq : ((shift (IsoA.refl (X.gen ⊗ₒ S.gen (G P)))).app Y.gen).hom = i.inv := by
    simp [shift, IsoA.tensor, i]
  rw [eq]
  change _ = i.inv.asRel ≫ᵣ i.hom.asRel ≫ᵣ _
  rw [← RelA.seq_assoc, ← RelA.seq_asRel, IsoA.inv_hom, RelA.aid_asRel, RelA.refl_seq]
  rfl
end

variable (h : M.Valid) {X X' : R.Bundle} {Z Z' : S.Bundle}
  (x : IsoA ((m.bundle X).inB ⊗ₒ G P) Z.inB)

def gate : IsoA (m.g (fore F X P)) Z.gen :=
  (h.iso_gen X P).iso.trans (S.gen.iso x)

theorem front_hom (Y : S.Bundle) :
    (front h (exitDeck x Y)).iso.hom = (gate h x).hom ▷ₐ Y.gen := by
  change (M.gen X P ▷ₐ _) ≫ₐ S.gen.map (exitDeck x Y).hom =
    (M.gen X P ≫ₐ S.gen.map x.hom) ▷ₐ Y.gen
  rw [gen_exitDeck, wr_seq]
  rfl

theorem front_entry
    (x' : IsoA ((m.bundle X').inB ⊗ₒ G P) Z'.inB)
    {r : RelA (fore F X P) (fore F X' P)} {s : RelA Z.gen Z'.gen}
    (e : Sends m.g (gate h x) (gate h x') r s) (Y : S.Bundle) :
    Sends (sail m Y) (front h (exitDeck x Y)).iso (front h (exitDeck x' Y)).iso
      r ((tRight Y.gen).relMap s) := by
  rw [Sends, front_hom, front_hom, m.exactG.seq_relMap]
  have v := congrArg (tRight Y.gen).relMap e.eq
  rw [(tRight_exact _).relMap_seq, (tRight_exact _).relMap_seq,
    AF.relMap_asRel, AF.relMap_asRel] at v
  exact v

@[instance_reducible]
def stay (m : AddMap R S) (G : TFun W S.B) (P : W) (X : R.Bundle) :
    IsoA ((m.bundle X).inB ⊗ₒ G P) ((m.bundle X).tensor (G.bundle P)).inB :=
  IsoA.refl _

theorem gate_stay :
    (gate h (stay m G P X)).hom = M.gen X P := by
  change M.gen X P ≫ₐ S.gen.map (aid ((m.bundle X).inB ⊗ₒ G P)) = _
  rw [AF.map_aid]
  exact Mor.seq_aid ..

theorem gate_rotate (r : RelA (fore F X P) (fore F X' P)) :
    Sends m.g (gate h (stay m G P X)) (gate h (stay m G P X')) r
      (M.rotate X X' P P r) := by
  rw [Sends, gate_stay, gate_stay]
  exact h.square ..

end OAI.NumberTheory.Langlands.ED.Mix
