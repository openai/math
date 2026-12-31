module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.AF.AFDefs
public import OAI.NumberTheory.Langlands.ED.Landing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Relations and landing when sweeping -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

open ED Filter Topology

section

variable {R S : Arith} (m : TMap R S) (A B : R.Bundle)

lemma image_sb (r : RelA A.gen B.gen) :
    (m.g.relMap r).sb =
      ((m.bundle (A.bip B)).map ((m.bundle A).bip (m.bundle B)) (m.c.bipIso ..).hom).push
        (m.g.sub r.sb) := by
  rw [m.bundle_bipIso_hom, AF.sb_relMap]

lemma image_graph (f : Mor A.obj B.obj) :
    m.g.relMap (A.map B f).asRel =
      ((m.bundle A).map (m.bundle B) (m.c.map f)).asRel := by
  rw [AF.relMap_asRel, m.bundle_map]

variable {m} {c : ℝ}

lemma Zoom.d_image (g : Zoom m c) (r : RelA A.gen B.gen) :
    ((m.bundle A).bip (m.bundle B)).d (m.g.relMap r).sb = c * (A.bip B).d r.sb := by
  rw [image_sb m A B, Bundle.d_map_iso, g.d]

end

/-- Push cut along a morphism with known limit. -/
lemma push_cut [RelAPI]
    {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
    {A A' : ∀ i, (R i).Bundle} {B B' : S.Bundle}
    (b : Bridge p A B) (b' : Bridge p A' B')
    {f g} (e : b.mor b' f = g) {X Y} (h : b.Cut X Y) :
    b'.Cut (fun i => ((A i).map (A' i) (f i)).push (X i)) ((B.map B' g).push Y) := by
  subst g
  simpa using (b.lifts_mor b' f).rel.push h

variable {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}
variable {p : Passage U R T} {q : Passage U S T'}
variable {a : ∀ i, TMap (R i) (S i)} {m : TMap T T'}
variable (k : ByTerms p q a m)
variable {A A' : ∀ i, (R i).Bundle} {B B' : T.Bundle}
variable {b : Bridge p A B} {b' : Bridge p A' B'}
variable {r : ∀ i, RelA (A i).gen (A' i).gen}

private lemma bip_iso :
    (k.ride (b.bip b')).mor ((k.ride b).bip (k.ride b'))
      (fun i => ((a i).c.bipIso ..).hom) = (m.c.bipIso ..).hom := by
  change (k.ride (b.bip b')).mor ((k.ride b).bip (k.ride b'))
    (fun i => bip.lift ((a i).c.map bip.fst) ((a i).c.map bip.snd)) =
    bip.lift (m.c.map bip.fst) (m.c.map bip.snd)
  rw [Bridge.mor_lift, k.mor, k.mor, Bridge.mor_fst, Bridge.mor_snd]

variable [RelAPI]

lemma ByTerms.rel {s} (h : b.Rel b' r s) :
    (k.ride b).Rel (k.ride b') (fun i => (a i).g.relMap (r i)) (m.g.relMap s) := by
  constructor
  have hcut := k.cut _ h.cut
  have t := push_cut _ _ (bip_iso k) hcut
  simp only [image_sb m B B', fun i => image_sb (a i) (A i) (A' i)]
  exact t

variable {c : I → ℝ} {x : ℝ}
variable (src : ∀ i, Zoom (a i) (c i)) (tc : Tendsto c U.f (𝓝 x))

include src tc

lemma ByTerms.lifts (tgt : Zoom m x) {f} (h : b.Lifts b' r f) :
    (k.ride b).Lifts (k.ride b') (fun i => (a i).g.relMap (r i)) (m.c.map f) := by
  have eq :
      (m.g.relMap (B.map B' f).asRel).sb =
        ((m.bundle B).map (m.bundle B') (m.c.map f)).graph := by
    rw [image_graph]; simp
  have g := (k.rel h.rel).cut
  rw [eq] at g
  refine ⟨⟨g,((m.bundle B).rat_map (m.bundle B') _).rational,?_⟩⟩
  simp only [fun i => (src i).d_image, ← eq, tgt.d_image, RelA.sb_asRel]
  have ne : (x : EReal) ≠ 0 := by exact_mod_cast tgt.pos.ne'
  exact EReal.Tendsto.mul (EReal.tendsto_coe.mpr tc) h.recover.degree
    (Or.inl ne) (Or.inl ne) (by simp) (by simp)

lemma Sweep.lands (h : Sweep p q a x m)
    [Division] {d : Type} [Fintype d] {X : ∀ i, RelDiagram d (R i)} {F : Diagram d T.B}
    (l : Lands p X F) :
    Lands q (fun i => (X i).post (a i).toAddMap) (F.post m.bundleAF) := by
  obtain ⟨k⟩ := h.terms
  obtain ⟨g⟩ := l
  exact ⟨⟨fun W => k.ride (g.bridge W), fun f => k.lifts src tc h.toZoom (g.lifts f)⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
