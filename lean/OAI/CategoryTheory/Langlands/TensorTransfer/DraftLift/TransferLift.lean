module

public import OAI.CategoryTheory.Langlands.TensorTransfer.TensorTransfer
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Transfer of functorial coherence through subquotients

In a square with C→D (dense) and C→E tensor functors, for a candidate monoidal
structure on the extension D→E it's enough to check unit and tensorator on C.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.TensorTransfer

open NumberTheory.Langlands

open scoped Ac

variable {α : Prop} {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]

/-- Candidate unit and tensorator compatible with restriction. -/
structure DraftLift (i : TFun C D) (F : TFun C E) {G : AF D E}
    (e : AI (i.toAF.seq G) F.toAF) where
  mul : BiAI ((tensorBi E).pre G G) ((tensorBi D).post G)
  unit : IsoA (tUnit E) (G (tUnit D))
  mul_compat : ∀ x y,
    (mul.app (i x) (i y)).hom ≫ₐ G.map (i.mul x y).hom ≫ₐ (e.app (x ⊗ₒ y)).hom =
      (e.app x).hom ⊗ₐ (e.app y).hom ≫ₐ (F.mul x y).hom
  unit_compat : unit.hom ≫ₐ G.map i.unit.hom ≫ₐ (e.app (tUnit C)).hom = F.unit.hom

namespace DraftLift

variable {i : TFun C D} {F : TFun C E} {G : AF D E}
  {e : AI (i.toAF.seq G) F.toAF} (d : DraftLift i F e)
  {x y : C} {X Y : D}

@[instance_reducible] def wire (_d : DraftLift i F e)
    (p : Wire i x X) : Wire (AF.id E) (F x) (G X) :=
  ⟨_, G.map p.incl ≫ₐ (e.app x).hom, G.map p.proj⟩

theorem wire_rel {p : Wire i x X} {q : Wire i y Y} {f g} (r : p.Rel q f g) :
    (d.wire p).Rel (d.wire q) (F.map f) (G.map g) := by
  obtain ⟨u, k, l, m⟩ := r
  refine ⟨F.map_isIso u, G.iso k, ?_, ?_⟩ <;> dsimp only [wire, AF.iso]
  · rw [← Mor.seq_assoc, ← G.map_seq, l, G.map_seq, Mor.seq_assoc, Mor.seq_assoc]
    exact congrArg _ (e.natural f)
  · rw [← G.map_seq, m, G.map_seq]

theorem unit_rel :
    (draft (TFun.id E)).oneWire.Rel (d.wire (draft i).oneWire) F.unit.hom d.unit.hom := by
  refine ⟨F.unit.hom_isIso, d.unit, ?_, ?_⟩
  · exact d.unit_compat.trans (Mor.aid_seq _).symm
  · change _ ≫ₐ G.map (aid _) = aid _ ≫ₐ _
    rw [G.map_aid, Mor.seq_aid, Mor.aid_seq]

theorem mul_rel (p : Wire i x X) (q : Wire i y Y) :
    ((draft (TFun.id E)).pair (d.wire p) (d.wire q)).Rel
      (d.wire ((draft i).pair p q)) (F.mul x y).hom (d.mul.app X Y).hom := by
  refine ⟨(F.mul x y).hom_isIso, d.mul.app p.src q.src, ?_,
    (d.mul.natural p.proj q.proj).symm⟩
  change _ ≫ₐ G.map (p.incl ⊗ₐ q.incl ≫ₐ (i.mul x y).hom) ≫ₐ (e.app (x ⊗ₒ y)).hom =
    ((G.map p.incl ≫ₐ (e.app x).hom) ⊗ₐ (G.map q.incl ≫ₐ (e.app y).hom) ≫ₐ aid _) ≫ₐ
      (F.mul x y).hom
  have n :
      (d.mul.app _ _).hom ≫ₐ G.map (p.incl ⊗ₐ q.incl) =
        G.map p.incl ⊗ₐ G.map q.incl ≫ₐ (d.mul.app _ _).hom :=
    (d.mul.natural p.incl q.incl).symm
  rw [Mor.seq_aid, tMap_seq, G.map_seq, Mor.seq_assoc, ← Mor.seq_assoc, n,
    Mor.seq_assoc, Mor.seq_assoc, d.mul_compat]

variable [Abel E]

@[instance_reducible] def monoidalOf (d : DraftLift i F e)
    (t : BiStrong α (tensorBi E))
    (k : ∀ X, ∃ x, ∃ p : Wire i.toAF x X, (d.wire p).Good α) : G.Monoidal where
  mul := d.mul.app
  mul_nat := d.mul.natural
  unit := d.unit
  assoc X Y Z := by
    obtain ⟨_, p, hp⟩ := k X
    obtain ⟨_, q, hq⟩ := k Y
    obtain ⟨_, r, hr⟩ := k Z
    let j := draft (TFun.id E)
    exact ((j.pair_rel (d.mul_rel p q) (d.wire r).aidRel).seq
      ((d.mul_rel _ r).seq (d.wire_rel ((draft i).assoc_rel p q r)))).transfer
      ((j.assoc_rel _ _ _).seq
        ((j.pair_rel (d.wire p).aidRel (d.mul_rel q r)).seq
          (d.mul_rel p _)))
      (F.assoc ..) (j.good t (j.good t hp hq) hr)
  braid X Y := by
    obtain ⟨_, p, hp⟩ := k X
    obtain ⟨_, q, hq⟩ := k Y
    exact ((d.mul_rel p q).seq (d.wire_rel ((draft i).braid_rel p q))).transfer
      (((draft (TFun.id E)).braid_rel _ _).seq (d.mul_rel q p))
      (F.braid ..) ((draft (TFun.id E)).good t hp hq)
  lunit X := by
    obtain ⟨_, p, hp⟩ := k X
    let j := draft (TFun.id E)
    exact ((j.pair_rel d.unit_rel (d.wire p).aidRel).seq
      ((d.mul_rel _ p).seq (d.wire_rel ((draft i).lunit_rel p)))).transfer
      (j.lunit_rel _) (F.lunit ..) (j.good t j.good_one hp)
  runit X := by
    obtain ⟨_, p, hp⟩ := k X
    let j := draft (TFun.id E)
    exact ((j.pair_rel (d.wire p).aidRel d.unit_rel).seq
      ((d.mul_rel p _).seq (d.wire_rel ((draft i).runit_rel p)))).transfer
      (j.runit_rel _) (F.runit ..) (j.good t hp j.good_one)

@[instance_reducible] def monoidal [Abel D] (d : DraftLift i F e)
    (h : Strong α G) (t : BiStrong α (tensorBi E))
    (k : Dense α i.toAF) : G.Monoidal :=
  d.monoidalOf t <| by
    intro X
    obtain ⟨x, p, m, v, s⟩ := k X
    have u (n : ¬α) := (G.map_isIso (s n)).seq (e.app x).hom_isIso
    refine ⟨x, p, ?_, h.right.map_epic v, u⟩
    by_cases n : α
    · exact ((h.exact n).map_monic m).seq (e.app x).hom_monic
    · exact (u n).monic

@[instance_reducible] def ofProbes [TensorRightExact E] (d : DraftLift i F e)
    (k : ∀ X, ∃ x, ∃ p : Mor (i x) X, (G.map p).Epic) : G.Monoidal :=
  d.monoidalOf tensor_strong' <| by
    intro X
    obtain ⟨x, p, hp⟩ := k X
    have u := (G.map_isIso (IsoA.refl _).hom_isIso).seq (e.app x).hom_isIso
    exact ⟨x, ⟨_, aid _, p⟩, u.monic, hp, fun _ => u⟩

end DraftLift

end OAI.CategoryTheory.Langlands.TensorTransfer
