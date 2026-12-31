module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnSmall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSlice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.MapInverse
import OAI.NumberTheory.Langlands.EquivExact

/-!
# From decked returns to returns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S T : Arith}

open Filter

/-- Fixing predicate for a self-map. -/
def FixedAt (m : Map R R) (c : ∀ X, Mor (m.c X) X) (g : ∀ X, Mor (m.g X) X) :
    Request R → Prop
  | .objC X => (c X).IsIso
  | .objG X => (g X).IsIso
  | .arrC f => m.c.map f ≫ₐ c _ = c _ ≫ₐ f
  | .arrG f => m.g.map f ≫ₐ g _ = g _ ≫ₐ f
  | .mulC X Y => (m.tc.mul X Y).hom ≫ₐ c _ = c X ⊗ₐ c Y
  | .mulG X Y => (m.tg.mul X Y).hom ≫ₐ g _ = g X ⊗ₐ g Y
  | .unitC => m.tc.unit.hom ≫ₐ c _ = aid _
  | .unitG => m.tg.unit.hom ≫ₐ g _ = aid _
  | .fiber X => (m.fiber.app X).hom ≫ₐ g _ = R.η.map (c X)

theorem Return.fixes_iff {m : Map R S} (r : Return m) (q : Request R) :
    r.Fixes q ↔ FixedAt (m.seq r.toMap) r.backC r.backG q := by
  cases q <;> first | rfl | (dsimp only [Fixes]; rw [← Mor.seq_assoc]; rfl)

theorem FixedAt.pre {m n : Map R R} (i : MapIso m n)
    {c g} {q} (h : FixedAt n c g q) :
    FixedAt m (fun X => (i.c.app X).hom ≫ₐ c X)
      (fun X => (i.g.app X).hom ≫ₐ g X) q := by
  cases q <;> dsimp only [FixedAt] at h ⊢
  · exact (i.c.app _).hom_isIso.seq h
  · exact (i.g.app _).hom_isIso.seq h
  · erw [raₐ% i.c.natural, h, Mor.seq_assoc]
  · erw [raₐ% i.g.natural, h, Mor.seq_assoc]
  · erw [raₐ% i.c.mul,h,tMap_seq_tMap]
  · erw [raₐ% i.g.mul,h,tMap_seq_tMap]
  · erw [raₐ% i.c.unit,h]
  · erw [raₐ% i.g.unit,h]
  · erw [← Mor.seq_assoc, ← i.fiber, Mor.seq_assoc, h, ← AF.map_seq]

theorem Returns.preIso {m n : Map R S} (i : MapIso m n) {θ} (h : Returns n θ) :
    Returns m θ := by
  intro d hd
  obtain ⟨r,e⟩ := h d hd
  let j : MapIso (m.seq r.toMap) (n.seq r.toMap) := i.post r.toTMap
  let r' : Return m := ⟨r.toMap,r.strong,fun X => (j.c.app X).hom ≫ₐ r.backC X,
    fun X => (j.g.app X).hom ≫ₐ r.backG X⟩
  exact ⟨r', fun q hq => (r'.fixes_iff q).mpr (((r.fixes_iff q).mp (e q hq)).pre j)⟩

theorem returns_of_dealt
    {m : Map R T} {p : Map T S} (e : p.IsEquiv)
    {θ : Cardinal.{0}} (reg : θ.IsRegular)
    (h : Nonempty (ReturnFilter m θ)) : Nonempty (ReturnFilter (m.seq p) θ) := by
  let i : MapIso ((m.seq p).seq (p.inverse e)) m := by
    rw [Map.seq_assoc]
    exact (TMap.Iso.pre m.toTMap (p.inverseUnit e)).symm.copyEnds rfl (TMap.seq_id _)
  obtain ⟨f⟩ := (returns_iff reg).mp (((returns_iff reg).mpr h).preIso i)
  exact ⟨f.pre (Map.strong_of_isEquiv _ (p.inverse_isEquiv e))⟩

theorem Deck.trimmed (a : Deck R) : Trimmed R :=
  ⟨fun P => ⟨.of (a P).X, _, _, (a P).sq.proj_epic⟩⟩

namespace Labels

variable (D : Labels R.G)

theorem trimmed [Trimmed R] : Trimmed D.dup :=
  Deck.trimmed fun P => (D.card_surjective P (Deck.ofTrim R _)).choose

theorem full [Full R] : Full D.dup :=
  (Map.Slice.mk (m := D.down)
    (fun _ => D.down_isEquiv.c.sub_surjective)
    (fun _ => D.down_isEquiv.g.sub_surjective)).full

theorem strong : D.down.Strong := Map.strong_of_isEquiv _ D.down_isEquiv

end Labels

open Cardinal

theorem Deck.returns
    {Λ} (lg : LargeCard Λ) (a : Deck R)
    (h : ∀ (S : Arith) [Full S] [Trimmed S] (b : Deck S), S.SizeLE Λ →
      ∀ m : Map R S, m.Strong → m.Decked a b → Nonempty (ReturnFilter m Λ.ord.cof))
    (S : Arith) [Full S] [Trimmed S] (size : S.SizeLE Λ)
    (m : Map R S) (hm : m.Strong) : Nonempty (ReturnFilter m Λ.ord.cof) := by
  let b := Deck.ofTrim S
  have := b.labels.full
  have := b.labels.trimmed
  have hh : ℵ₀ ≤ Λ := (aleph0_lt_continuum.trans lg.cof_gt).le.trans (Ordinal.cof_ord_le _)
  have hs : (b.dealt a m).Strong := (Map.strong_seq_iff _ _ b.labels.strong).mp (by
    rw [dealt_down]; exact hm)
  have H := returns_of_dealt b.labels.down_isEquiv lg.returnRegular
    (h _ b.deal (size.labels hh b) _ hs (b.dealt_decked a m))
  rwa [dealt_down] at H

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
