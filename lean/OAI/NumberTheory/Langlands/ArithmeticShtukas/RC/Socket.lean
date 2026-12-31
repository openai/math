module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Flame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Term
public import OAI.NumberTheory.Langlands.ActionA.Measured
import OAI.NumberTheory.Langlands.StringDiagramTactic


public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac

variable {N M D B : Ac.{0}} {p : Pocket N M} {U V : N}

namespace Pocket.Card

variable [Abel D] [Measured D] {r : p.Card U V}

theorem Takes.turn [Tensor D] {w : AF N D} {ψ : AF p.J D}
    {a : Mor (w U ⊗ₒ ψ p.h) (w V ⊗ₒ ψ p.h)} (h : r.Takes w ψ a) :
    r.Decodes ((tensorBi D).flip.pre (p.wires.incl.seq w) ψ) (turn a) := by
  let L := (tensorBi D).pre (p.wires.incl.seq w) ψ
  let e : BiAI (L.post (AF.id D)) ((tensorBi D).flip.pre (p.wires.incl.seq w) ψ) :=
    ⟨fun _ _ => tBraid ..,fun _ _ => tBraid_nat ..⟩
  refine h.decode.forward (AF.scales_id D) e ?_
  change a ≫ₐ (tBraid ..).hom = (tBraid ..).hom ≫ₐ RC.turn a
  unfold RC.turn
  strings

end Pocket.Card

variable [Tensor N] [Tensor M] [Tensor B] {m : TFun N M} {b : TFun N B}
    (t : Arm m b) (S : ActionA D B) (X : D)

namespace Arm

private def plug (U : N) (H : M) :
    IsoA (S (S X (t.leg H)) (b U)) (S X (t.leg (H ⊗ₒ m U))) :=
  (S.assoc ..).trans ((S.left X).iso
    (((tLeft _).iso (t.link.app U).symm).trans (t.leg.mul ..)))

private theorem match_plug {H H' : M} (f : Mor (m U) (m V)) (g : Mor H H') :
    S.map ((S.left X).map (t.leg.map g)) (t.cast f) ≫ₐ (t.plug S X V H').hom =
      (t.plug S X U H).hom ≫ₐ (S.left X).map (t.leg.map (g ⊗ₐ f)) := by
  have sq : t.cast f ≫ₐ (t.link.app V).inv =
      (t.link.app U).inv ≫ₐ t.leg.map f := by simp [cast]
  have tensor :
      (t.leg.map g ⊗ₐ t.cast f) ≫ₐ (t.leg H' ◁ₐ (t.link.app V).inv) =
      (t.leg H ◁ₐ (t.link.app U).inv) ≫ₐ (t.leg.map g ⊗ₐ t.leg.map f) := by
    rw [tMap_seq_tMap,tMap_seq_tMap,sq,Mor.aid_seq,Mor.seq_aid]
  change S.map (S.map _ _) _ ≫ₐ (S.assoc ..).hom ≫ₐ
      (S.left X).map ((t.leg H' ◁ₐ (t.link.app V).inv) ≫ₐ (t.leg.mul ..).hom) =
    ((S.assoc ..).hom ≫ₐ (S.left X).map ((t.leg H ◁ₐ (t.link.app U).inv) ≫ₐ (t.leg.mul ..).hom))
       ≫ₐ _
  rw [← Mor.seq_assoc,S.assoc_nat,Mor.seq_assoc,Mor.seq_assoc]
  change _ ≫ₐ (S.left X).map _ ≫ₐ _ = _
  rw [← AF.map_seq,← AF.map_seq,← Mor.seq_assoc (t.leg.map g ⊗ₐ _),tensor]
  simp [t.leg.mul_nat]


private theorem plug_inv {H H' : M} (f : Mor (m U) (m V)) (g : Mor H H') :
    (S.left X).map (t.leg.map (g ⊗ₐ f)) ≫ₐ (t.plug S X V H').inv =
      (t.plug S X U H).inv ≫ₐ S.map ((S.left X).map (t.leg.map g)) (t.cast f) := by
  apply (t.plug S X V H').hom_isIso.cancel_right.mp
  simp [match_plug]

variable [Abel M] [Measured M] [Abel B] [Measured B] [Abel D] [Measured D]

theorem decode (meas : S.IsMeasured) (sc : t.leg.Scales 1)
    {r : p.Card U V} {f : Mor (m U) (m V)} (h : r.Reads m.toAF f) :
    r.Decodes (S.flip.pre (p.wires.incl.seq b.toAF)
      (p.book.incl.seq (t.leg.toAF.seq (S.left X))))
      ((S.left (S X (t.leg p.battery))).map (t.cast f)) := by
  let A := (tensorBi M).flip.pre (p.wires.incl.seq m.toAF) p.book.incl
  have h0 : r.Decodes A (p.battery ◁ₐ f) := by
    have e : p.battery ◁ₐ f = turn (f ▷ₐ p.battery) := by unfold turn; strings
    erw [e]
    exact Pocket.Card.Takes.turn h

  let F := t.leg.toAF.seq (S.left X)
  let e : BiAI (A.post F)
      (S.flip.pre (p.wires.incl.seq b.toAF) (p.book.incl.seq F)) :=
    ⟨fun _ _ => (t.plug S X _ _).symm, fun a g => by
      have eq := t.plug_inv S X (m.map (p.wires.incl.map a)) (p.book.incl.map g)
      rw [cast_map] at eq
      exact eq⟩
  refine h0.forward (sc.one_seq (meas.left_scales X)) e ?_
  have j := t.plug_inv S X f (aid p.battery)
  rw [AF.map_aid,AF.map_aid] at j
  exact j

end Arm

open Loom

variable {E C A : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]
  {L : Loom D E} {F : BiAF C A D} {G : BiAF C A E}

omit [Tensor N] [Tensor M] in
theorem PairThread.string (t : PairThread L F G)
    (c : p.Card U V) (w : AF p.wires.ac C) (b : AF p.J A)
    {f} (h : c.Decodes (F.pre w b) f)
    {g} (k : c.Decodes (G.pre w b) g) :
    Edge (t.tag (w c.src) (b p.h)) (t.tag (w c.tgt) (b p.h)) f g := by
  obtain ⟨a,e,ha⟩ := t.decode c w b h
  rwa [Recipe.Takes.unique k ha]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
