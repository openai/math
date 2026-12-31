module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Module categories: amplification as module functor
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A C D : Ac} [Tensor A]

/-- Unit compatibility comes free if actions are coherent. -/
theorem ModFun.unit_of_assoc
    {S : ActionA C A} {T : ActionA D A}
    (hS : S.Coherent) (hT : T.Coherent)
    (F : AF C D)
    (move : ∀ X a, IsoA (T (F X) a) (F (S X a)))
    (natural : ∀ {X X' a a'} (f : Mor X X') (g : Mor a a'),
      T.map (F.map f) g ≫ₐ (move _ _).hom = (move _ _).hom ≫ₐ F.map (S.map f g))
    (assoc : ∀ X a b,
      T.map (move X a).hom (aid b) ≫ₐ (move _ _).hom ≫ₐ F.map (S.assoc X a b).hom =
      (T.assoc _ _ _).hom ≫ₐ (move _ _).hom)
    (X) :
    (move X _).hom ≫ₐ F.map (S.unit X).hom = (T.unit _).hom := by
  suffices h : ∀ b,
      T.map ((move X _).hom ≫ₐ F.map (S.unit X).hom) (aid b) =
      T.map (T.unit (F X)).hom (aid b) by
    have h' := Mor.post (h _) (T.unit (F X)).hom
    rw [T.unit_nat, T.unit_nat] at h'
    exact (T.unit _).hom_isIso.cancel_left.mp h'
  intro b
  apply (move X b).hom_isIso.cancel_right.mp

  have nat := natural (aid X) (tLUnit b).hom
  rw [F.map_aid] at nat
  have tr := Mor.post (assoc X (tUnit A) b) (F.map (S.map (aid X) (tLUnit b).hom))
  simp only [Mor.seq_assoc, ← F.map_seq, hS.triangle, ← nat] at tr
  rw [← hT.triangle, Mor.seq_assoc, ← tr, ← natural, ← Mor.seq_assoc,
    ← T.map_seq, Mor.aid_seq]

/-- Build module functor from associativity. -/
@[instance_reducible] def ModFun.ofAssoc
    {S : ActionA C A} {T : ActionA D A}
    (hS : S.Coherent) (hT : T.Coherent)
    (F : AF C D)
    (move : ∀ X a, IsoA (T (F X) a) (F (S X a)))
    (natural : ∀ {X X' a a'} (f : Mor X X') (g : Mor a a'),
      T.map (F.map f) g ≫ₐ (move _ _).hom = (move _ _).hom ≫ₐ F.map (S.map f g))
    (assoc : ∀ X a b,
      T.map (move X a).hom (aid b) ≫ₐ (move _ _).hom ≫ₐ F.map (S.assoc X a b).hom =
      (T.assoc _ _ _).hom ≫ₐ (move _ _).hom) :
    ModFun S T :=
  ⟨F, move, natural, assoc, unit_of_assoc hS hT F move natural assoc⟩

variable (S : ActionA C A)

/-- The orbit as a module functor. -/
@[instance_reducible] def orbitLeft (h : S.Coherent) (X : C) : ModFun (regular A) S :=
  .ofAssoc (regular_coherent A) h (S.left X) (S.assoc X)
    (fun _ _ => S.assoc_nat (aid X) _ _) (h.pentagon X)

/-- Interchange two amplifications. -/
def swap (X : C) (a b : A) : IsoA (S (S X a) b) (S (S X b) a) :=
  (S.assoc X a b).trans
    ((S.iso (.refl X) (tBraid a b)).trans
      (S.assoc X b a).symm)

theorem swap_assoc (X : C) (a b : A) :
    (S.swap X a b).hom ≫ₐ (S.assoc X b a).hom =
    (S.assoc X a b).hom ≫ₐ S.map (aid _) (tBraid a b).hom := by
  dsimp only [swap, BiAF.iso, IsoA.refl_hom, IsoA.trans_hom, IsoA.symm_hom]
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem swap_nat {X X' : C} {a a' b b' : A}
    (f : Mor X X') (g : Mor a a') (h : Mor b b') :
    S.map (S.map f g) h ≫ₐ (S.swap _ _ _).hom =
    (S.swap _ _ _).hom ≫ₐ S.map (S.map f h) g := by
  apply (S.assoc X' b' a').hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, S.swap_assoc, ← Mor.seq_assoc, S.assoc_nat, Mor.seq_assoc,
    ← S.map_seq, Mor.seq_aid, tBraid_nat]
  rw [Mor.seq_assoc, S.assoc_nat]
  rw [← Mor.seq_assoc (S.swap _ _ _).hom, S.swap_assoc, Mor.seq_assoc,
    ← S.map_seq, Mor.aid_seq]

theorem swap_swap (X : C) (a b : A) :
    (S.swap X a b).hom ≫ₐ (S.swap X b a).hom = aid _ := by
  apply (S.assoc X a b).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, S.swap_assoc, ← Mor.seq_assoc, S.swap_assoc, Mor.seq_assoc,
    ← S.map_seq, tSymmetry, Mor.aid_seq, S.map_aid, Mor.seq_aid, Mor.aid_seq]

variable {S}

theorem Coherent.hexagon (h : S.Coherent) (X : C) (p a b : A) :
    S.map (S.swap X p a).hom (aid b) ≫ₐ (S.swap _ p b).hom ≫ₐ
      S.map (S.assoc X a b).hom (aid p) =
    (S.assoc (S X p) a b).hom ≫ₐ (S.swap X p _).hom := by
  apply ((S.assoc X (a ⊗ₒ b) p).trans
    (S.iso (.refl X) (tAssoc a b p))).hom_isIso.cancel_right.mp
  dsimp only [IsoA.trans_hom, BiAF.iso, IsoA.refl_hom]
  rw [Mor.seq_assoc, Mor.seq_assoc, h.pentagon,
    ← Mor.seq_assoc (S.swap _ _ _).hom, S.swap_assoc, Mor.seq_assoc]
  -- the swap of p,b
  have nat' := S.assoc_nat (aid X) (aid a) (tBraid p b).hom
  rw [S.map_aid] at nat'
  rw [nat', ← Mor.seq_assoc (S.assoc _ _ _).hom, ← h.pentagon]
  -- the swap of p,a
  have tr := S.map_seq (S.assoc X p a).hom (S.map (aid X) (tBraid p a).hom)
    (aid b) (aid b)
  rw [Mor.seq_assoc, ← Mor.seq_assoc, ← S.map_seq, S.swap_assoc, tr, Mor.seq_assoc,
    Mor.seq_assoc, ← Mor.seq_assoc (S.map (S.map _ _) _), S.assoc_nat]
  -- the swap of p,(ab)
  conv =>
    rhs
    rw [Mor.seq_assoc, ← Mor.seq_assoc (S.swap _ _ _).hom, S.swap_assoc,
      Mor.seq_assoc, ← Mor.seq_assoc, ← h.pentagon]
  simp only [Mor.seq_assoc, ← S.map_seq, Mor.aid_seq, tHexagon]

variable (S)

/-- Amplification as a module functor. -/
@[instance_reducible] def amp (h : S.Coherent) (a : A) : ModFun S S :=
  .ofAssoc h h (S.right a) (fun X => S.swap X a)
    (fun _ _ => S.swap_nat _ _ _) (fun X => h.hexagon X a)

end OAI.NumberTheory.Langlands.ActionA
