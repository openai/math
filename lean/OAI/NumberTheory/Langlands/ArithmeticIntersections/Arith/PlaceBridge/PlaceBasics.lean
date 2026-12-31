module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Canonicality of place transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


namespace PlaceBridge

variable {v : ∀ i, (R i).Place} {w w' : S.Place}
  (br : PlaceBridge p v w) (br' : PlaceBridge p v w')

private theorem map_line_comp (a) :
    (w.lineBundle a).map (w'.lineBundle a) ((br.line a).comp (br'.line a)).hom = aid _ := by
  have h := (br.unit a).seq ((br.line a).GenMor_comp (br'.line a))
  simp only [Mor.aid_seq] at h
  exact h.unique (br'.unit a)

include br br' in
private theorem path_le (a) : w.path a ≤ w'.path a := by
  rw [Form.le_iff]
  exact ⟨_,map_line_comp br br' a⟩

include br br' in
theorem unique : w = w' := by
  have h₁ : w.weight = w'.weight := tendsto_nhds_unique br.weight br'.weight
  have h₂ : w.path = w'.path := funext fun a =>
    (path_le br br' a).antisymm (path_le br' br a)
  cases w; cases w'; congr

instance : Subsingleton (PlaceBridge p v w) := by
  refine ⟨fun x y => ?_⟩
  have h : x.line = y.line := funext fun a => by
    have : (x.line a).comp (y.line a) = .refl _ :=
      IsoA.ext <| (w.lineBundle a).map_injective _ <| (map_line_comp x y a).trans
        (Bundle.map_aid _).symm
    have e := (x.line a).via_comp (y.line a)
    rwa [this, Bridge.via_refl] at e
  cases x; cases y; congr


theorem mor_lineUnit :
    (br.line 0).mor p.unit (fun i => (v i).lineUnit.hom) = w.lineUnit.hom := by
  apply (w.lineBundle 0).map_injective S.unit
  rw [w.map_lineUnit_hom]
  have h := (br.unit 0).seq ((br.line 0).GenMor_mor p.unit (fun i => (v i).lineUnit.hom))
  simp only [Mor.aid_seq, Place.map_lineUnit_hom] at h
  exact h.unique p.unit.GenMor_aid

theorem mor_lineMul {a b c} (he : a+b=c) :
    ((br.line a).tensor (br.line b)).mor (br.line c) (fun i => ((v i).lineMul he).hom) =
      (w.lineMul he).hom := by
  apply ((w.lineBundle a).tensor (w.lineBundle b)).map_injective (w.lineBundle c)
  rw [w.map_lineMul_hom]
  have h := ((br.unit a).tMap (br.unit b)).seq
    (((br.line a).tensor (br.line b)).GenMor_mor (br.line c)
      (fun i => ((v i).lineMul he).hom))
  simp only [tMap_aid, Place.map_lineMul_hom] at h
  have k := p.unit.GenMor_tLUnit.seq (br.unit c)
  simp only [Mor.seq_aid] at k
  have heq := h.unique (k.congr (.of_forall fun _ => (Mor.aid_seq _).symm))
  exact (Mor.aid_seq _).symm.trans heq

theorem line_unit
    (l : ∀ a, Bridge p (fun i => (v i).lineBundle a) (w.lineBundle a))
    (step : ∀ a b, (l a).mor (l b) (fun i => (v i).step a b) = w.step a b)
    (unit : (l 0).mor p.unit (fun i => (v i).lineUnit.hom) = w.lineUnit.hom) (a) :
    p.unit.GenMor (l a) (fun _ => aid _) (aid _) := by
  have h := (l 0).GenMor_mor p.unit (fun i => (v i).lineUnit.hom)
  simp only [unit, Place.map_lineUnit_hom] at h
  have k (a b) (hab : a ≤ b) : (l a).GenMor (l b) (fun _ => aid _) (aid _) := by
    simpa only [step, Place.map_step _ hab] using
      (l a).GenMor_mor (l b) (fun i => (v i).step a b)
  have hl : (l a).GenMor (l 0) (fun _ => aid _) (aid _) := by
    rcases le_total a 0 with ha|ha
    · exact k a 0 ha
    exact (k 0 a ha).inverse (.of_forall fun i => ⟨Mor.aid_seq _,Mor.aid_seq _⟩)
      (Mor.aid_seq _) (Mor.aid_seq _)
  have t := hl.seq h
  simp only [Mor.aid_seq] at t
  exact t.inverse (.of_forall fun i => ⟨Mor.aid_seq _,Mor.aid_seq _⟩)
    (Mor.aid_seq _) (Mor.aid_seq _)

end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
