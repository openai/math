module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate.Side

/-!
# Tracks with spectator
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

namespace Plate
variable {c} (P Q : c.Plate) (E : c.B.R.N)

abbrev two := c.tape.tight P.f ⊗ₒ E
abbrev twin : IsoA (P.slot (c.G E)) (c.G (P.two E)) := c.G.mul _ _

abbrev twinX (X : c.B.R.N) :
    IsoA (c.G X ⊗ₒ P.slot (c.G E)) (c.G (X ⊗ₒ P.two E)) :=
  ((tLeft _).iso (P.twin E)).trans (c.G.mul _ _)

lemma twist_twin (f : Mor P.obj Q.obj) :
    c.twist (P.twin E) (Q.twin E) (c.wr f E) = f ▷ₐ c.G E := by
  simp [twist, wr, twin]

variable [HaveTight]

lemma cover_twin (x : c.S.pred X) : c.J.mem (c.tape.jetR P.f x E) :=
  c.J.map _ (c.J.cyl _ (P.jet_cover le_rfl x))

lemma twin_side (x : c.S.pred X) (z) {t} (ht : 0 < t) :
    c.post (P.twinX E X).hom (P.side (c.G E) z ht x) =
      c.sp z ht (c.tape.jetR P.f x E) := by
  rw [Tower.Level.IsTape.jetR, c.sp_iso ht z _ (c.J.cyl _ (P.jet_cover le_rfl x)),
    c.sp_cyl ht z _ (P.jet_cover le_rfl _)]
  unfold side tight wide
  rw [c.cyl_post, ← c.post_seq, ← c.post_seq]
  change c.post (_ ≫ₐ (tAssoc ..).hom ≫ₐ c.G X ◁ₐ _ ≫ₐ _) _ =
    c.post (c.G.map _) (c.post _ _)
  rw [← c.G.assoc, ← Mor.seq_assoc, ← wr_seq, IsoA.inv_hom,tMap_aid,Mor.aid_seq,c.post_seq]

lemma sends_twin {r : c.S.pred (bip (P.two E) (Q.two E))}
    {f} (h : c.Tracks r f) (x : c.S.pred X)
    (i : c.S.image (relL c.S X r) (c.tape.jetR P.f x E) ≤ c.tape.jetR Q.f x E)
    (z) {t} (ht : 0 < t) :
    c.sends (c.G X ◁ₐ c.twist (P.twin E) (Q.twin E) (f z))
      (P.side (c.G E) z ht x) (Q.side (c.G E) z ht x) := by
  unfold sends
  apply (c.post_le_iff _ _ (Q.twinX E X)).mp
  have e := (h.left X).inc (P.cover_twin E x) (Q.cover_twin E x) i z ht
  rw [← P.twin_side, ← Q.twin_side] at e
  apply le_trans _ e
  apply le_of_eq
  change c.post _ _ = c.post _ _
  rw [← c.post_seq, ← c.post_seq]
  congr 1
  change (_ ◁ₐ _) ≫ₐ c.G X ◁ₐ _ ≫ₐ _ = (c.G X ◁ₐ _ ≫ₐ _) ≫ₐ _
  rw [← Mor.seq_assoc, ← wl_seq, Mor.seq_assoc (c.G X ◁ₐ (P.twin E).hom), wl]
  rw [IsoA.hom_inv_seq, ← Mor.seq_assoc (c.G X ◁ₐ (P.twin E).hom), ← wl_seq,twist]
  simp

end Plate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
