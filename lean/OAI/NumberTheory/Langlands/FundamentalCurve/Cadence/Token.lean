module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Links
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! # Tickets for arithmetic limits -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

/-! ## Passage as a panel -/

section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).B}
variable {X Y Z W : S.B}

abbrev BridgeP (p : Passage U R S) (A : ∀ i, (R i).B) (X : S.B) := Bridge p A X

variable (a : BridgeP p A X) (b : BridgeP p B Y)
variable (c : BridgeP p C Z) (d : BridgeP p D W)

/-- `Bridge.mor` with typing in the bundle categories. -/
def wave (a : BridgeP p A X) (b : BridgeP p B Y) (f : ∀ i, Mor (A i) (B i)) : Mor X Y :=
  a.mor b f

def waveIso (f : ∀ i, IsoA (A i) (B i)) : IsoA X Y :=
  isoObj (a.morIso b (fun i => (R i).obj.iso (f i)))

lemma wave_aid :
    wave a a (fun _ => aid _) = aid X :=
  a.mor_aid

lemma wave_seq (f : ∀ i, Mor (A i) (B i)) (g : ∀ i, Mor (B i) (C i)) :
    wave a c (fun i => f i ≫ₐ g i) = wave a b f ≫ₐ wave b c g :=
  a.mor_seq b c f g

def stitch (a : BridgeP p A X) (b : BridgeP p B Y) :
    BridgeP p (fun i => A i ⊗ₒ B i) (X ⊗ₒ Y) :=
  a.tensor b

lemma wave_stitch (f : ∀ i, Mor (A i) (C i)) (g : ∀ i, Mor (B i) (D i)) :
    wave (stitch a b) (stitch c d) (fun i => f i ⊗ₐ g i) =
      wave a c f ⊗ₐ wave b d g :=
  a.mor_tMap b c d f g

lemma wave_rel [RelAPI] (f : ∀ i, Mor (A i) (B i)) :
    a.Rel b (fun i => traceWire (f i)) (traceWire (wave a b f)) :=
  (a.lifts_mor b f).rel

def platform (p : Passage U R S) : Panel R S where
  ticket := BridgeP p
  rel := Bridge.Rel
  pair a b c f g := wave (stitch a b) c f = g

lemma full_platform {L : Arith} {f : Map S L} (u : ALim U R f) :
    (platform u.pass).Full where
  cover X := by
    obtain ⟨b,⟨e⟩⟩ := u.cover X
    exact ⟨_, ⟨(u.bridge (UISeq.ui b)).via (S.obj.iso e)⟩⟩
  lift a b r := by
    obtain ⟨s,h⟩ := (Bridge.bip a b).exists_Cut r.sb
    exact ⟨fun i => .ofSb (s i), ⟨by simpa using h⟩⟩
  tensor a b := ⟨stitch a b, wave_aid _⟩

end

/-! ## Recognizing tensor isomorphisms at the limiting panel -/

section

private lemma keepsUnit {C D : Ac} [Tensor C] [Tensor D] (F G : TFun C D)
    (e : STI F.toSTFun G.toSTFun) :
    F.unit.hom ≫ₐ (e.app (tUnit C)).hom = G.unit.hom := by
  have h (X) : F.unit.hom ▷ₐ F X ≫ₐ
      (e.app (tUnit C)).hom ⊗ₐ (e.app X).hom =
      tUnit D ◁ₐ (e.app X).hom ≫ₐ G.unit.hom ▷ₐ G X := by
    apply (G.mul _ _).hom_isIso.cancel_right.mp
    apply (G.toAF.map_isIso (tLUnit X).hom_isIso).cancel_right.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, G.lunit,
      ← raₐ% e.mul, ← e.natural, raₐ% F.lunit, tLUnit_nat]
  let f := F.unit.hom ≫ₐ (e.app _).hom
  replace h := h (tUnit C)
  rw [wl_seq_wr, tMap_seq_tMap, Mor.aid_seq] at h
  let i := F.unit.trans (e.app (tUnit C))
  have g : f ▷ₐ tUnit D = G.unit.hom ▷ₐ tUnit D := by
    replace h := congrArg
      (fun k => (tUnit D ◁ₐ F.unit.hom ≫ₐ k) ≫ₐ G (tUnit C) ◁ₐ i.inv) h
    rw [tMap_seq_tMap, tMap_seq_tMap, tMap_seq_tMap, tMap_seq_tMap] at h
    simpa [i] using h
  apply (tRUnit (tUnit D)).hom_isIso.cancel_left.mp
  rw [← tRUnit_nat, ← tRUnit_nat]
  exact congrArg (· ≫ₐ _) g

namespace Token

variable {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}
variable {p : Panel R T} {q : Passage U S T'}
variable {a b : ∀ i, Bus (R i) (S i)} {m n : Bus T T'}
variable {A B : ∀ i, (R i).B} {X Y : T.B}
variable (k : Tour p (platform q) a m) (l : Tour p (platform q) b n)
variable (e : ∀ i, (a i).Link (b i))

/-- Comparison at any ticket. -/
private def cmp (x : p.ticket A X) : IsoA (m.F X) (n.F X) :=
  waveIso (k.ride x) (l.ride x) (fun i => (e i).iso.app _)

private lemma cmp_hom (x : p.ticket A X) :
    (cmp k l e x).hom =
      wave (k.ride x) (l.ride x) (fun i => ((e i).iso.app _).hom) := rfl

variable [RelAPI]
variable (h : p.Full)

include h

private lemma across (x : p.ticket A X) (y : p.ticket B Y) (f : Wire X Y) :
    m.step X Y f ≫ᵣ traceWire (cmp k l e y).hom =
      traceWire (cmp k l e x).hom ≫ᵣ n.step X Y f := by
  obtain ⟨r,g⟩ := h.lift x y f
  rw [cmp_hom, cmp_hom]
  refine (Bridge.Rel.seq (k.rel g) (wave_rel ..)).unique ?_
  simp only [fun i => (e i).across]
  exact Bridge.Rel.seq (wave_rel ..) (l.rel g)

private lemma natural (x : p.ticket A X) (y : p.ticket B Y) (f : Mor X Y) :
    m.F.map f ≫ₐ (cmp k l e y).hom = (cmp k l e x).hom ≫ₐ n.F.map f := by
  apply trace_inj
  rw [trace_seq, trace_seq, ← m.graph, ← n.graph]
  exact across k l e h x y _

include k l e in
lemma matchLink : Nonempty (m.Link n) := by
  choose A d using h.cover
  let j X := cmp k l e (d X).some
  have eq {X B} (z : p.ticket B X) : (j X).hom = (cmp k l e z).hom := by
    simpa [j] using natural k l e h z (d X).some (aid X)
  let t : AI m.F.toAF n.F.toAF := ⟨j, fun f => natural k l e h _ _ f⟩
  refine (fun mul =>
    let u : STI m.F.toSTFun n.F.toSTFun := ⟨t, mul⟩
    ⟨⟨⟨u, keepsUnit _ _ u⟩, fun _ _ r => across k l e h _ _ r⟩⟩) ?_
  intro X Y
  obtain ⟨z,g⟩ := h.tensor (d X).some (d Y).some
  have g₁ := k.pair g
  have g₂ := l.pair g
  simp only [platform, Bus.join, AF.map_aid, Mor.seq_aid] at g₁ g₂
  change (m.F.mul X Y).hom ≫ₐ (j _).hom =
    (j X).hom ⊗ₐ (j Y).hom ≫ₐ (n.F.mul X Y).hom
  erw [← g₁, ← g₂, eq z, eq (d X).some, eq (d Y).some, cmp_hom, cmp_hom, cmp_hom,
    ← wave_stitch, ← wave_seq, ← wave_seq]
  exact congrArg _ (funext fun i => (e i).iso.mul _ _)

end Token

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
