module

public import OAI.NumberTheory.Langlands.WireSys.EmbOver.EmbFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols.SymbolsShear
import OAI.NumberTheory.Langlands.CutsShear
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Framed symbols

Suppose we have pricing on a wire system, and realize the wires in a second
system. This file transports degrees to symbols over the second system,
consisting of an original symbol plus a frame (identification of a wire
with the realization of the original symbol's wire). Frames are convenient
because we have symbol operations on objects literally, not up to the
realization functor's additivity or tensor constraints.

Taking an abelian category as second system, this construction will be used
as input in the arithmetic envelope. For Paper 1, degree extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]

namespace Symbols

/-- Symbols imported via a tensor functor. -/
structure Framed (S : Symbols C) (F : TFun C D) (X : D) where
  wire : C
  sym : S.sym wire
  frame : F.Frame wire X

namespace Framed

@[instance_reducible]
def nil (S : Symbols C) (F : TFun C D) : Framed S F 0 := ⟨0, S.base 0, .zero _⟩

@[instance_reducible]
def unit (S : Symbols C) (F : TFun C D) : Framed S F (tUnit D) :=
  ⟨tUnit C, S.base _, .unit _⟩

variable {S : Symbols C} {F : TFun C D} {X Y Z : D}
  (x : S.Framed F X) (y : S.Framed F Y) (z : S.Framed F Z)

@[instance_reducible]
def sum : S.Framed F (bip X Y) :=
  ⟨_, S.sum x.sym y.sym, x.frame.sum y.frame⟩

@[instance_reducible]
def tensor : S.Framed F (X ⊗ₒ Y) :=
  ⟨_, S.tensor x.sym y.sym, x.frame.tensor y.frame⟩

@[instance_reducible]
def of (F : TFun C D) {A} (a : S.sym A) : S.Framed F (F A) := ⟨A, a, .refl ..⟩

/-- Matching over a given isomorphism. -/
def Match (e : IsoA X Y) : Prop :=
  ∃ i, S.Match i x.sym y.sym ∧ x.frame.Lifts y.frame i.hom e.hom

theorem Match.symm {x : S.Framed F X} {y : S.Framed F Y} {e}
    (h : x.Match y e) : y.Match x e.symm := by
  obtain ⟨i, hi, hl⟩ := h
  exact ⟨_, S.match_symm hi, hl.inv⟩

theorem match_refl : x.Match x (.refl _) :=
  ⟨_, S.match_refl _, x.frame.lifts_aid⟩

theorem match_swap : (x.sum y).Match (y.sum x) (bip.swap X Y) :=
  ⟨_, S.match_swap _ _, x.frame.lifts_swap y.frame⟩

theorem match_assoc : ((x.sum y).sum z).Match (x.sum (y.sum z)) (bip.assoc X Y Z) :=
  ⟨_, S.match_assoc .., x.frame.lifts_assoc y.frame z.frame⟩

theorem match_tAssoc :
    ((x.tensor y).tensor z).Match (x.tensor (y.tensor z)) (tAssoc X Y Z) :=
  ⟨_, S.match_tAssoc .., x.frame.lifts_tAssoc y.frame z.frame⟩

theorem match_tBraid : (x.tensor y).Match (y.tensor x) (tBraid X Y) :=
  ⟨_, S.match_tBraid .., x.frame.lifts_tBraid y.frame⟩

theorem match_tLUnit : ((unit S F).tensor x).Match x (tLUnit X) :=
  ⟨_, S.match_tLUnit _, x.frame.lifts_tLUnit⟩

theorem match_tRUnit : (x.tensor (unit S F)).Match x (tRUnit X) :=
  ⟨_, S.match_tRUnit _, x.frame.lifts_tRUnit⟩

theorem match_distrib :
    ((x.sum y).tensor z).Match ((x.tensor z).sum (y.tensor z)) ((tRight Z).bipIso X Y) :=
  ⟨_, S.match_bipIsoRight .., x.frame.lifts_tRight_bipIso y.frame z.frame⟩

theorem match_frame : x.Match (of F x.sym) x.frame.iso := by
  refine ⟨_, S.match_refl _, ?_⟩
  change _ ≫ₐ F.map (aid _) = x.frame.iso.hom ≫ₐ aid _
  rw [F.map_aid]

variable (F) {A B : C}

theorem match_of {a : S.sym A} {b : S.sym B} {i} (h : S.Match i a b) :
    (of F a).Match (of F b) (F.iso i) :=
  ⟨i, h, TFun.Frame.lifts_refl F _⟩

theorem match_unit :
    (unit S F).Match (of F (S.base _)) F.unit :=
  (unit S F).match_frame

theorem match_of_sum (a : S.sym A) (b : S.sym B) :
    ((of F a).sum (of F b)).Match (of F (S.sum a b)) (F.bipIso A B).symm := by
  have h : ((of F a).sum (of F b)).frame.iso = (F.bipIso A B).symm := by
    apply IsoA.ext
    change bip.map (aid _) (aid _) ≫ₐ _ = _
    rw [bip.map_aid, Mor.aid_seq]
    rfl
  rw [← h]
  exact match_frame _

theorem match_of_tensor (a : S.sym A) (b : S.sym B) :
    ((of F a).tensor (of F b)).Match (of F (S.tensor a b)) (F.mul A B) := by
  have h : ((of F a).tensor (of F b)).frame.iso = F.mul A B := by
    apply IsoA.ext
    change aid _ ⊗ₐ aid _ ≫ₐ _ = _
    rw [tMap_aid, Mor.aid_seq]
    rfl
  rw [← h]
  exact match_frame _

end Framed
end Symbols

namespace Pricing

variable {S : Symbols C} {W : WireSys C} (P : Pricing S W)
  {A B : C}

/-- Diagonals have full degree; follows using the unit shear as in the manuscript. -/
theorem degree_graph_aid (a : S.sym A) :
    P.degree (S.sum a a) (W.graph (aid A)) = P.degree a ⊤ := by
  rw [W.graph_eq_shear, P.degree_match (S.match_shear_aid a), P.degree_prod, Degree.bot, add_zero]

theorem degree_graph_match {a : S.sym A} {b : S.sym B} {i} (h : S.Match i a b) :
    P.degree (S.sum a b) (W.graph i.hom) = P.degree a ⊤ := by
  have g : W.map (bip.iso (.refl A) i).hom (W.graph (aid A)) = W.graph i.hom := by
    rw [RawPP.graph, RawPP.graph, ← W.map_seq]
    congr 2
    apply bip.ext_in <;> simp [bip.iso]
  rw [← g, P.degree_match (S.match_sum (S.match_refl _) h), P.degree_graph_aid]

theorem degree_graph_base (f : Mor A B) :
    P.degree (S.sum (S.base A) (S.base B)) (W.graph f) = P.degree (S.base A) ⊤ := by
  have hm : S.Match (bip.shear f) (S.sum (S.base A) (S.base B))
      (S.sum (S.base A) (S.base B)) := by
    rw [S.sum_base]; exact S.match_base _
  rw [W.graph_eq_shear, P.degree_match hm, P.degree_prod, Degree.bot, add_zero]

open Symbols

variable {V : WireSys D} {F : TFun C D} (e : W.EmbOver F V) (he : e.FrameOnto)
  {X Y : D}

/-- Price in a frame, on a frame-transported predicate wire. -/
def framedDegree (x : S.Framed F X) : Degree (V.pred X) where
  toFun p := P.degree x.sym ((e.frameIso x.frame he).symm p)
  bot := by rw [map_bot, Degree.bot]
  top_ne_bot := by rw [map_top]; exact Degree.top_ne_bot _
  bounded := by
    obtain ⟨c, hc⟩ := (P.degree x.sym).bounded
    exact ⟨c, fun _ => hc _⟩
  supermod := by
    intro p q
    dsimp only
    rw [map_sup, map_inf]
    exact (P.degree x.sym).supermod _ _
  usc := by
    have h : Isometry (e.frameIso x.frame he).symm := by
      apply Isometry.of_dist_eq
      intro p q
      rw [← e.dist_frame x.frame, e.frame_symm, e.frame_symm]
    exact (P.degree x.sym).usc.comp h.continuous

theorem framedDegree_frame (x : S.Framed F X) (p : W.pred x.wire) :
    P.framedDegree e he x (e.frame x.frame p) = P.degree x.sym p :=
  congrArg _ (e.symm_frame _ _ _)

theorem framedDegree_of (a : S.sym A) (p : W.pred A) :
    P.framedDegree e he (.of F a) (e p) = P.degree a p := by
  rw [← e.frame_refl p]
  exact P.framedDegree_frame ..

theorem framedDegree_top (x : S.Framed F X) :
    P.framedDegree e he x ⊤ = P.degree x.sym ⊤ := by
  rw [← e.frame_top x.frame, framedDegree_frame]

theorem framedDegree_prod (x : S.Framed F X) (y : S.Framed F Y) (p : V.pred X) (q : V.pred Y) :
    P.framedDegree e he (x.sum y) (V.prod p q) =
      P.framedDegree e he x p + P.framedDegree e he y q := by
  obtain ⟨a, rfl⟩ := e.frame_surjective x.frame he p
  obtain ⟨b, rfl⟩ := e.frame_surjective y.frame he q
  rw [framedDegree_frame, framedDegree_frame, ← e.frame_prod]
  exact (P.framedDegree_frame e he (x.sum y) (W.prod a b)).trans (P.degree_prod ..)

theorem framedDegree_match {x : S.Framed F X} {y : S.Framed F Y} {i : IsoA X Y}
    (h : x.Match y i) (p : V.pred X) :
    P.framedDegree e he y (V.map i.hom p) = P.framedDegree e he x p := by
  obtain ⟨_, h, hl⟩ := h
  obtain ⟨_, rfl⟩ := e.frame_surjective x.frame he p
  rw [← e.frame_map _ _ hl, framedDegree_frame, framedDegree_frame]
  exact P.degree_match h _

theorem framedDegree_graph (x : S.Framed F X) (y : S.Framed F Y)
    {f : Mor x.wire y.wire} {g} (hl : x.frame.Lifts y.frame f g) :
    P.framedDegree e he (x.sum y) (V.graph g) =
      P.degree (S.sum x.sym y.sym) (W.graph f) := by
  rw [← e.frame_graph _ _ hl]
  exact P.framedDegree_frame e he (x.sum y) (W.graph f)

theorem framedDegree_graph_match {x : S.Framed F X} {y : S.Framed F Y} {i : IsoA X Y}
    (h : x.Match y i) :
    P.framedDegree e he (x.sum y) (V.graph i.hom) = P.framedDegree e he x ⊤ := by
  obtain ⟨_, h, hl⟩ := h
  rw [framedDegree_graph _ _ _ _ _ hl, framedDegree_top]
  exact P.degree_graph_match h

theorem framedDegree_graph_base (f : Mor A B) :
    P.framedDegree e he ((Framed.of F (S.base A)).sum (.of F (S.base B))) (V.graph (F.map f)) =
      P.framedDegree e he (.of F (S.base A)) ⊤ := by
  rw [framedDegree_top]
  exact (P.framedDegree_graph e he (.of F (S.base A)) (.of F (S.base B))
    (TFun.Frame.lifts_refl F f)).trans (P.degree_graph_base f)

end Pricing
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
