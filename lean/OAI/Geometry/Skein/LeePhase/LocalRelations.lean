import OAI.Geometry.Skein.LeePhase.LocalTables

/-!
Extend the finite tables to tangle words with spectator strands. This gives cancellation, the
braid relation, cup and cap slides, and distant commutation.
-/

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open scoped Matrix Classical
noncomputable section
variable {m n k l : ℕ} {Y : Type}
namespace StrandEmbedding

lemma exists_of_strictMono {x : Fin m→Fin n} (h : StrictMono x) :
    ∃ Y : Type, Nonempty (Fintype Y) ∧ ∃ p : StrandEmbedding m n Y, p.core = x := by
 classical
 let C := Set.range x
 let Y := (Cᶜ : Set _)
 let W : Fin m⊕Y ≃ Fin n :=
   (Equiv.sumCongr (Equiv.ofInjective x h.injective) (Equiv.refl _)).trans (Equiv.sumCompl (·∈C))
 have Q : W∘Sum.inl = x := rfl
 exact ⟨Y, ⟨inferInstance⟩, ⟨W, h⟩, Q⟩

private lemma strictMono_skip (v : Position n) : StrictMono (Position.skipPair v) := by
  rintro i j h; change i.val < j.val at h; unfold Position.skipPair; rw [Fin.lt_def]; dsimp only; split_ifs<;> omega

lemma removePair {i : Position m} {v : Position k} {p : StrandEmbedding (m+2) (k+2) Y}
    (a : MarksPair i v p) :
    ∃ t : StrandEmbedding m k Y, InsertsPair i v t p := by
 classical
 let d(x : Fin m ⊕ Y) : Fin (m+2)⊕Y := x.map (Position.skipPair i) id
 have b(x) : ∃ u : Fin k, p.equiv (d x) = Position.skipPair v u := by
   obtain u|u|⟨u,h⟩:= Position.cover v (p.equiv (d x)); all_goals cases x
   · rename_i m; exact ((a.other_core_avoids_pair m).1 u).elim
   · rename_i z; exact ((a.spectator_avoids_pair z).1 u).elim
   · rename_i m; exact ((a.other_core_avoids_pair m).2 u).elim
   · rename_i z; exact ((a.spectator_avoids_pair z).2 u).elim
   all_goals exact ⟨_, h⟩
 choose e L using b
 have c : Bijective e := by
    constructor
    · intro z h E
      exact (Sum.map_injective.mpr ⟨Position.injective i, Function.injective_id⟩)
        (p.equiv.injective ((L z).trans ((congrArg _ E).trans (L h).symm)))
    intro x
    obtain ⟨z|h,w⟩ := p.equiv.surjective (Position.skipPair v x)
    · obtain rfl|rfl|⟨z,rfl⟩:= Position.cover i z
      · exact ((not_top v x) (w.symm.trans a.mapFirst)).elim
      · exact ((not_bot v x) (w.symm.trans a.mapSecond)).elim
      exact ⟨.inl z, Position.injective _ ((L (.inl z)).symm.trans w)⟩
    exact ⟨.inr h, Position.injective _ ((L (.inr h)).symm.trans w)⟩
 let f := Equiv.ofBijective e c
 let t : StrandEmbedding m k Y := {
   equiv := f
   strictMono := (show _ from (by
     intro j k e; apply (strictMono_skip v).lt_iff_lt.mp
     change Position.skipPair v (f (.inl j)) < Position.skipPair v (f (.inl k)); erw [← show _ = _ from L (.inl j), ← show _ = _ from L (.inl k)]; exact p.strictMono (strictMono_skip i e))) }
 exact ⟨t, ⟨a.mapFirst, a.mapSecond, fun x => L (.inl x), fun x => L (.inr x)⟩⟩

end StrandEmbedding
namespace StrandEmbedding

lemma parity_skip {u : Position m} {v : Position n} {p : StrandEmbedding m n Y}
    {q : StrandEmbedding (m+2) (n+2) Y} (d : InsertsPair u v p q) (x : Fin m) :
    checkerboard (p.core x) = checkerboard (q.core (Position.skipPair u x)) := by
  rw [d.mapSkip, checkerboard_skipPair]

end StrandEmbedding
namespace LocalRelations

variable {A B C : OrientedBoundary}

def singleton (s : Step A B) := Word.cons s (.nil B)

def crossStep (i : Position n) (f : Bool) (x : Fin (n+2)→Bool) :
    Step ⟨n+2, x⟩ ⟨n+2, x∘Permutation.swap i⟩ :=
  Step.cross i f x _ rfl

lemma thin_singleton (s : Step A B) : BasedEquiv.Thin (LocalRelations.singleton s).basedComplex :=
  BraidConjugation.post s.orientationData.thin (BasedTangle.bijectiveEnds_unit _)

lemma cable_cross (i : Position n) (e : Bit) {x y : Fin (n+2)→Bool} {h} :
    Lee.BasedTangle.BijectiveEnds (LocalRelations.singleton (Step.cross i e x y h)).basedComplex :=
  BasedTangle.bijectiveEnds_comp _ _ BraidConjugation.crossing_bijective
    (BasedTangle.bijectiveEnds_unit _)

@[simp] lemma checks_singleton (V : Step A B) {p q} :
    (LocalRelations.singleton V).CompatiblePermutations p q ↔ V.CompatiblePermutations p q := by
 change (∃r, V.CompatiblePermutations p r ∧ r = q) ↔ _; simp

lemma paired_singleton (v : Step A B) {p : Permutation A.n} {q} (h : v.CompatiblePermutations p q) :
    ExtremalSupport.DiagonalEntry.EqualEntries (LocalRelations.singleton v).basedComplex :=
  RelativePhase.paired_of_rank (LocalRelations.singleton v) p q (checks_singleton v|>.mpr h)

lemma class_cons {u : Step A B} {v : Word B C} :
    DiagramClass.ofComplex (Word.cons u v).basedComplex.complex =
      DiagramClass.ofComplex u.basedComplex.complex ≫ₓ DiagramClass.ofComplex
      v.basedComplex.complex := rfl

lemma class_nil (A : OrientedBoundary) :
    DiagramClass.ofComplex (Word.nil A).basedComplex.complex = DiagramClass.identity A.n := rfl

lemma class_singleton {u : Step A B} :
    DiagramClass.ofComplex (LocalRelations.singleton u).basedComplex.complex =
      DiagramClass.ofComplex u.basedComplex.complex := by
  unfold LocalRelations.singleton; rw [class_cons, class_nil, DiagramClass.comp_identity]

lemma class_cup (i : Position n) {x : Fin n→Bool} {y : Fin (n+2)→Bool} {h : CupDirections i x y} :
    DiagramClass.ofComplex (Step.cup i x y h).basedComplex.complex = DiagramClass.cup i := rfl

lemma class_cap (i : Position n) {x : Fin n→Bool} {y : Fin (n+2)→Bool} {h : CupDirections i x y} :
    DiagramClass.ofComplex (Step.cap i x y h).basedComplex.complex = DiagramClass.cap i := rfl

end LocalRelations
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open RelativePhase
open RestrictedWord (marks)
open scoped Matrix Classical
noncomputable section
variable {m n k l : ℕ} {Y : Type}
namespace LocalRelations
variable (i : Position n) (e : Bit) (x y : Diagram.Orientations (n+2))

def firstParity (i : Position n) := checkerboard (top i)

private lemma exists_pair_embedding (i : Position n) :
    ∃ Y : Type, Nonempty (Fintype Y) ∧ ∃ p : StrandEmbedding (0+2) (n+2) Y, MarksPair 0 i p := by
 let R := ![top i, bot i]
 have H:StrictMono R:=by apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i; exact Nat.lt_succ_self _
 obtain ⟨Y, u, t, g⟩ := StrandEmbedding.exists_of_strictMono H
 exact ⟨Y, u, t, ⟨Eq.trans (congrFun g _) rfl, Eq.trans (congrFun g _) rfl⟩⟩

private lemma marks_pair (p : StrandEmbedding 2 (n+2) Y) (a : MarksPair 0 i p) :
    marks p=[firstParity i, !firstParity i] := by
 let V (z : Fin 2) := checkerboard (p.core z)
 change marks _ = _; unfold marks StrandEmbedding.restrictCore
 have v:ofFn V=[V 0,V 1]:= by rw [ofFn_succ,ofFn_succ,ofFn_zero];rfl
 change ofFn V = _
 have g : p.core 0 = top i := a.mapFirst; have e : p.core 1 = bot i := a.mapSecond
 rw [v]; unfold V; rw [g, e, edge_opp];rfl

lemma cancel (p : y = x∘Permutation.swap i) (q : x = y∘Permutation.swap i) :
 PhaseEquiv (Word.cons (.cross i e x y p) (LocalRelations.singleton (.cross i (!e) y x q)))
   (.nil ⟨n+2, x⟩) := by
 classical
 obtain ⟨Y, ⟨_⟩, t, H⟩ := exists_pair_embedding i
 let P := Step.cross i e x y p; let Q := Step.cross i (!e) y x q
 let s := Word.cons P (LocalRelations.singleton Q); let v := Word.nil (⟨n+2, x⟩ : OrientedBoundary)
 let α := firstParity i
 let p0 : RestrictedStep t t P (crossOp 0 e) := RestrictedStep.cross (i := 0) H
 let q0 : RestrictedStep t t Q (crossOp 0 (!e)) := RestrictedStep.cross (i := 0) H
 let u : RestrictedWord t t s [crossOp 0 e, crossOp 0 (!e)] := (.cons p0 (.cons q0 (.nil _)))
 let w : RestrictedWord t t v [] := .nil _
 refine RelativePhase.phaseEquiv_of_validTable (Y := Y) (E := inverseCrossings α e) s v u w
   (Tables.InverseCrossings.valid α e) (marks_pair i t H).symm (marks_pair i t H).symm ?_ rfl ?_
   (BraidConjugation.post (Step.orientationData P|>.thin) (cable_cross i _))
   (BraidConjugation.thin (BasedTangle.bijectiveEnds_unit _)) (RelativePhase.paired_of_rank v
     (1 : Permutation (n+2)) 1 rfl) ?_
 · change [marks t, marks t] = _
   rw [marks_pair i t H];rfl
 · intro z; let c : Bool := decide (t.spectator z < top i)
   change ([c, c],[])∈[([true, true],[]), ([false, false],[])]
   cases c<;>simp
 unfold s v P Q; erw [class_cons, class_singleton, class_nil, BraidConjugation.class_crossing, BraidConjugation.class_crossing, DiagramClass.cancel_crossings]

lemma cup_kink {x : Fin n→Bool} {y z : Fin (n+2)→Bool} (u : CupDirections i x y)
    (q : z = y ∘ Permutation.swap i) (r : CupDirections i x z) (p : Permutation n)
    (s : Permutation (n+2)) (l : (Step.cup i x z r).CompatiblePermutations p s) :
  PhaseEquiv (Word.cons (.cup i x y u) (LocalRelations.singleton (.cross i false y z q)))
    (LocalRelations.singleton (.cup i x z r)) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H⟩ := exists_pair_embedding i
 obtain ⟨F, L⟩ := StrandEmbedding.removePair H
 let U := Step.cup i x y u; let V := Step.cup i x z r; let X := Step.cross i false y z q
 let f : RestrictedStep F T U (cupOp 0) := RestrictedStep.cup (i := 0) L
 let v : RestrictedStep F T V (cupOp 0) := RestrictedStep.cup (i := 0) L
 let h : RestrictedStep T T X (crossOp 0 false) := RestrictedStep.cross (i := 0) H
 let d : RestrictedWord F T (Word.cons U (LocalRelations.singleton X)) [cupOp 0, crossOp 0 false] :=
   RestrictedWord.cons f (RestrictedWord.cons h (RestrictedWord.nil (A := ⟨n+2, z⟩) T))
 let g : RestrictedWord F T (LocalRelations.singleton V) [cupOp 0] := RestrictedWord.cons v (.nil _)
 refine RelativePhase.phaseEquiv_of_validTable _ (LocalRelations.singleton V) d g
   (Tables.CupKink.valid (firstParity i)) rfl (marks_pair i T H).symm ?_ ?_ ?_
   (BraidConjugation.post (Step.orientationData U|>.thin) (cable_cross ..)) (thin_singleton _)
   (paired_singleton _ l) ?_
 · change [marks T, marks T] = _; rw [marks_pair i _ H];rfl
 · change [marks T] = _; rw [marks_pair i _ H];rfl
 · intro z; let c : Bool := decide (T.spectator z < top i)
   change ([c, c],[c])∈[([true, true],[true]), ([false, false],[false])]
   cases c<;>simp
 erw [class_cons, class_singleton, BraidConjugation.class_crossing, class_singleton, class_cup,
     DiagramClass.cup_curl]

lemma cap_kink {x : Fin (n+2)→Bool} {y : Fin (n+2)→Bool} {z : Fin n→Bool}
    (q : y = x ∘ Permutation.swap i) (u : CupDirections i z y) (r : CupDirections i z x)
    (p : Permutation (n+2)) (s : Permutation n) (l : (Step.cap i z x r).CompatiblePermutations p
      s) :
  PhaseEquiv (Word.cons (.cross i false x y q) (LocalRelations.singleton (.cap i z y u)))
    (LocalRelations.singleton (Step.cap i z x r)) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H⟩ := exists_pair_embedding i
 obtain ⟨F, L⟩ := StrandEmbedding.removePair H
 let U := Step.cap i z y u; let V := Step.cap i z x r; let X := Step.cross i false x y q
 let f : RestrictedStep T F U (capOp 0) := RestrictedStep.cap (i := 0) L
 let v : RestrictedStep T F V (capOp 0) := RestrictedStep.cap (i := 0) L
 let h : RestrictedStep T T X (crossOp 0 false) := RestrictedStep.cross (i := 0) H
 let d : RestrictedWord T F (Word.cons X (LocalRelations.singleton U)) [crossOp 0 false, capOp 0] :=
   RestrictedWord.cons h (RestrictedWord.cons f (RestrictedWord.nil (A := ⟨n, z⟩) F))
 let g : RestrictedWord T F (LocalRelations.singleton V) [capOp 0] := RestrictedWord.cons v (.nil _)
 refine RelativePhase.phaseEquiv_of_validTable _ (LocalRelations.singleton V) d g
   (Tables.CapKink.valid (firstParity i)) (marks_pair i T H).symm rfl ?_ ?_ ?_
   (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton (Step.cap i z y u)))
   (thin_singleton _) (paired_singleton (Step.cap i z x r) l) ?_
 · change [marks T, marks T] = _; rw [marks_pair i _ H]; rfl
 · change [marks T] = _; rw [marks_pair i _ H];rfl
 · intro z; let c : Bool := decide (T.spectator z < top i)
   change ([c, c],[c])∈[([true, true],[true]), ([false, false],[false])]
   cases c<;>simp
 erw [class_cons, class_singleton, BraidConjugation.class_crossing]

 exact (DiagramClass.cap_curl i false).symm

end LocalRelations
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase.LocalRelations

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Complexes.ChainComplex Lee.ColoringSystem Lee.Diagram.Position
open Lee.BasedTangle hiding identityResolution
open RelativePhase
open RestrictedWord (marks)
open scoped Matrix Classical
noncomputable section
variable {m n k l : ℕ} {Y : Type}

lemma exists_adjacent_embedding {i j : Position n} (H : i.val+1 = j.val) :
    ∃ Y : Type, Nonempty (Fintype Y) ∧ ∃ (p : StrandEmbedding 3 (n+2) Y),
      MarksPair (0 : Position 1) i p ∧ MarksPair (1 : Position 1) j p := by
 let R := ![top i, bot i, bot j]
 let v : bot i = top j := Fin.ext H
 obtain ⟨Y, F, p, e⟩ :=
   StrandEmbedding.exists_of_strictMono (show StrictMono R from Fin.strictMono_iff_lt_succ.mpr
       fun x => by
     fin_cases x
     · exact Nat.lt_succ_self _
     change bot i < bot j; rw [v]; exact Nat.lt_succ_self _)
 exact ⟨Y, F, p, ⟨Eq.trans (congrFun e _) rfl, Eq.trans (congrFun e _) rfl⟩,
     ⟨Eq.trans (congrFun e _) v, Eq.trans (congrFun e _) rfl⟩⟩

lemma marks_adjacent {i j : Position n} (H : i.val+1 = j.val) (p : StrandEmbedding 3 (n+2) Y)
    (l : MarksPair (0 : Position 1) i p) (r : MarksPair (1 : Position 1) j p) :
 marks p=[firstParity i, !firstParity i, firstParity i] := by
 unfold marks StrandEmbedding.restrictCore; rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
 change [checkerboard (p.core (top (0 : Position 1))), checkerboard (p.core (bot (0 : Position 1))),
     checkerboard (p.core (bot (1 : Position 1)))] = _
 rw [l.mapFirst, l.mapSecond, r.mapSecond, edge_opp, edge_opp, show top j = bot i from Fin.ext H.symm, edge_opp, Bool.not_not];rfl

lemma spectator_before_adjacent_iff {i j : Position n} (H : i.val+1 = j.val)
    {p : StrandEmbedding 3 (n+2) Y} (l : MarksPair (0 : Position 1) i p)
    (r : MarksPair (1 : Position 1) j p) (x : Y) :
    p.spectator x < top i ↔ p.spectator x < top j := by
 have a := mt Fin.ext (l.spectator_avoids_pair x).1; have b := mt Fin.ext (r.spectator_avoids_pair x).1
 simp only [top, Fin.lt_def] at *; omega

variable {i j : Position n} {a b c d e f : Fin (n+2)→Bool}

lemma braid_relation (h : i.val+1 = j.val) (m : b = a∘Permutation.swap i)
    (p : c = b∘Permutation.swap j) (q : d = c∘ Permutation.swap i)
 (A : e = a∘ Permutation.swap j)(B : f = e∘Permutation.swap i)(C : d =
     f∘Permutation.swap j){u v}(Z : (Word.cons (.cross j false a e A)
       (.cons (.cross i false e f B) (LocalRelations.singleton
         (Step.cross j false f d C)))).CompatiblePermutations u v) : PhaseEquiv
   (Word.cons (.cross i false a b m) (.cons (.cross j false b c p) (LocalRelations.singleton
         (.cross i false c d q))))
   (Word.cons (.cross j false a e A) (.cons (.cross i false e f B) (LocalRelations.singleton
           (.cross j false f d C)))) := by
 classical
 obtain ⟨Y, ⟨_⟩, t, H, J⟩ := exists_adjacent_embedding h
 let P := Step.cross i false a b m; let Q := Step.cross j false b c p; let R := Step.cross i false c d q; let L := Step.cross j false a e A; let M := Step.cross i false e f B; let N := Step.cross j false f d C
 let W := crossOp 0 false; let Y' := crossOp 1 false
 let x : RestrictedWord t t (Word.cons P (.cons Q (LocalRelations.singleton R))) [W, Y', W] :=
   RestrictedWord.cons (.cross (i := (0 : Position 1)) H) (RestrictedWord.cons
       (.cross (i := (1 : Position 1)) J) (RestrictedWord.cons (.cross (i := (0 : Position 1)) H)
         (.nil _)))
 let k : RestrictedWord t t (Word.cons L (.cons M (LocalRelations.singleton N))) [Y', W, Y'] :=
   RestrictedWord.cons (.cross (i := (1 : Position 1)) J) (RestrictedWord.cons
       (.cross (i := (0 : Position 1)) H) (RestrictedWord.cons (.cross (i := (1 : Position 1)) J)
         (.nil _)))
 refine RelativePhase.phaseEquiv_of_validTable _ _ x k (Tables.BraidRelation.valid (firstParity i))
   (marks_adjacent h _ H J).symm (marks_adjacent h _ H J).symm ?_ ?_ ?_ ?_ ?_
   (paired_of_rank _ _ _ Z) ?_
 · change [marks t, marks t, marks t] = _
   rw [marks_adjacent h t H J];rfl
 · change [marks t, marks t, marks t] = _
   rw [marks_adjacent h t H J];rfl
 · intro z; let b := decide (t.spectator z < top i); let y := decide (t.spectator z < top j)
   change ([b, y, b],[y, b, y]) ∈ [([true, true, true],[true, true, true]),
       ([false, false, false],[false, false, false])]
   rw [show y = b from (by unfold y b; simp only [spectator_before_adjacent_iff h H J z])]; cases b<;> simp
 · exact BraidConjugation.pre BraidConjugation.crossing_bijective
     (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _))
 · exact BraidConjugation.pre BraidConjugation.crossing_bijective
     (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _))
 unfold LocalRelations.singleton

 calc
   _ = (DiagramClass.crossing i false ≫ₓ DiagramClass.crossing j false ≫ₓ DiagramClass.crossing i false) := by simp only [class_cons,class_nil,DiagramClass.comp_identity, BraidConjugation.class_crossing i false a b m,BraidConjugation.class_crossing j false b c p,BraidConjugation.class_crossing i false c d q]
   _ = (DiagramClass.crossing j false ≫ₓ DiagramClass.crossing i false ≫ₓ DiagramClass.crossing j false) := DiagramClass.braid_relation (.inl h) false
   _ = _ := by simp only [class_cons,class_nil,DiagramClass.comp_identity, BraidConjugation.class_crossing j false a e A,BraidConjugation.class_crossing i false e f B,BraidConjugation.class_crossing j false f d C]

lemma shift_insertion {i j : Position n} (h : i.val+1 = j.val) {T : StrandEmbedding 3 (n+2) Y}
    {p : StrandEmbedding 1 n Y} (l : InsertsPair (0 : Position 1) i p T)
    (r : MarksPair (1 : Position 1) j T) :
    InsertsPair (1 : Position 1) j p T := by
 obtain ⟨x, d, f, g, u⟩ := adjacent_aux h
 have v := l.mapSkip 0
 have H : Position.skipPair i (p.core 0) = bot j :=
   v.symm.trans (show T.core _ = _ from r.mapSecond)
 have Q : p.core 0 = x := Position.injective _ (H.trans g.symm)
 refine ⟨r.mapFirst, r.mapSecond, ?_, ?_⟩
 · intro y; rw [Subsingleton.elim y 0, Q]; exact (Eq.trans l.mapFirst f.symm)
 intro y; have z : p.spectator y ≠ x := Q ▸ p.equiv.injective.ne (by simp)
 rw [← u _ z];exact l.mapSpectator y

lemma marks_shift {i j : Position n} (h : i.val+1 = j.val) {p : StrandEmbedding 1 n Y}
    {T : StrandEmbedding 3 (n+2) Y} (l : InsertsPair (0 : Position 1) i p T)
    (r : MarksPair (1 : Position 1) j T) :
    marks p=[firstParity i] := by
 unfold marks StrandEmbedding.restrictCore; rw [ofFn_succ, ofFn_zero];
 change [checkerboard (p.core 0)] = _; rw [StrandEmbedding.parity_skip l, show T.core (Position.skipPair (0 : Position 1) 0) = bot j from r.mapSecond, edge_opp, show top j = bot i from Fin.ext h.symm, edge_opp, Bool.not_not]; rfl

lemma slide_cup_right (A : i.val+1 = j.val) {r : Fin n→Bool}
    (s : CupDirections i r a) (v : b = a∘Permutation.swap j)(u : c = b∘Permutation.swap i)(m :
        CupDirections j r c) (p : Permutation n)(q : Permutation (n+2))
    (z : (Step.cup j r c m).CompatiblePermutations p q) :
 PhaseEquiv (Word.cons (.cup i r a s) (.cons (.cross j false a b v)
       (LocalRelations.singleton (.cross i false b c u)))) (LocalRelations.singleton
     (.cup j r c m)) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, e⟩ := exists_adjacent_embedding A
 obtain ⟨F, l⟩ := StrandEmbedding.removePair H
 have g := shift_insertion A l e
 let P := Step.cup i r a s
 let Q := Step.cross j false a b v; let R := Step.cross i false b c u; let M := Step.cup j r c m; let W := Word.cons P (.cons Q (LocalRelations.singleton R))
 let E : RestrictedStep F T P (cupOp 0) := RestrictedStep.cup (i := 0) l
 let G : RestrictedStep T T Q (crossOp 1 false) := RestrictedStep.cross (i := 1) e; let B : RestrictedStep T T R (crossOp 0 false) := RestrictedStep.cross (i := 0) H
 let Y' : RestrictedStep F T M (cupOp 1) := RestrictedStep.cup (i := 1) g
 let w : RestrictedWord F T W [cupOp 0, crossOp 1 false, crossOp 0 false] :=
   RestrictedWord.cons E (RestrictedWord.cons G (RestrictedWord.cons B (.nil _)))
 let m' : RestrictedWord F T (LocalRelations.singleton M) [cupOp 1] :=
   RestrictedWord.cons Y' (.nil _)
 refine RelativePhase.phaseEquiv_of_validTable _ _ w m' (Tables.SlideCup.valid
     (firstParity i) false) (marks_shift A l e).symm (marks_adjacent A _ H e).symm ?_ ?_ ?_ ?_
   (thin_singleton _) (paired_singleton _ z) ?_
 · change [marks T, marks T, marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · change [marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · intro z; let s0 := decide (T.spectator z < top i); let t0 := decide (T.spectator z < top j);
   change ([s0, t0, s0],[t0])∈[([true, true, true],[true]), ([false, false, false],[false])]
   rw [show s0 = t0 from by unfold s0 t0;simp only [spectator_before_adjacent_iff A H e z]]; cases t0<;>simp
 · exact BraidConjugation.post P.orientationData.thin (BasedTangle.bijectiveEnds_comp _ _
       BraidConjugation.crossing_bijective (cable_cross i false))

 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cup,
     BraidConjugation.class_crossing j false a b v, BraidConjugation.class_crossing i false b c u,
     DiagramClass.cup_slide (i := i) (j := j) (Or.inl A)]

lemma slide_cap_left (A : i.val+1 = j.val) {r : Fin n→Bool}
    (s : CupDirections i r a) (v : b = a∘Permutation.swap j)(u : c = b∘Permutation.swap i)(m :
        CupDirections j r c) (p : Permutation (n+2))(q : Permutation n)
    (z : (Word.cons (.cross j false a b v) (.cons (.cross i false b c u)
            (LocalRelations.singleton (.cap j r c m)))).CompatiblePermutations p q) :
 PhaseEquiv (LocalRelations.singleton (Step.cap i r a s)) (Word.cons (.cross j false a b v)
     (.cons (.cross i false b c u) (LocalRelations.singleton (.cap j r c m)))) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, e⟩ := exists_adjacent_embedding A
 obtain ⟨F, l⟩ := StrandEmbedding.removePair H
 have g := shift_insertion A l e
 let P := Step.cap j r c m
 let Q := Step.cross j false a b v; let R := Step.cross i false b c u; let M := Step.cap i r a s; let W := Word.cons Q (.cons R (LocalRelations.singleton P))
 let E : RestrictedStep T F P (capOp 1) := RestrictedStep.cap (i := 1) g
 let G : RestrictedStep T T Q (crossOp 1 false) := RestrictedStep.cross (i := 1) e; let B : RestrictedStep T T R (crossOp 0 false) := RestrictedStep.cross (i := 0) H
 let Y' : RestrictedStep T F M (capOp 0) := RestrictedStep.cap (i := 0) l
 let w : RestrictedWord T F W [crossOp 1 false, crossOp 0 false, capOp 1] :=
   RestrictedWord.cons G (RestrictedWord.cons B (RestrictedWord.cons E (.nil _)))
 let m' : RestrictedWord T F (LocalRelations.singleton M) [capOp 0] :=
   RestrictedWord.cons Y' (.nil _)
 refine RelativePhase.phaseEquiv_of_validTable _ _ m' w (Tables.SlideCap.valid
     (firstParity i) false) (marks_adjacent A _ H e).symm (marks_shift A l e).symm ?_ ?_ ?_
   (thin_singleton _) (BraidConjugation.pre BraidConjugation.crossing_bijective
     (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _)))
   (paired_of_rank _ _ _ z) ?_
 · change [marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · change [marks T, marks T, marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · intro z; let s0 := decide (T.spectator z < top i); let t0 := decide (T.spectator z < top j);
   change ([s0],[t0, s0, t0])∈[([true],[true, true, true]), ([false],[false, false, false])]
   rw [show s0 = t0 from by unfold s0 t0;simp only [spectator_before_adjacent_iff A H e z]]; cases t0<;>simp
 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cap,
     BraidConjugation.class_crossing j false a b v, BraidConjugation.class_crossing i false b c u]
 exact DiagramClass.cap_slide (i := i) (j := j) (Or.inl A) false

lemma slide_cup_left (A : i.val+1 = j.val) {r : Fin n→Bool}
    (s : CupDirections j r a) (v : b = a∘Permutation.swap i)(u : c = b∘Permutation.swap j)(m :
        CupDirections i r c) (p : Permutation n)(q : Permutation (n+2))
    (z : (Step.cup i r c m).CompatiblePermutations p q) :
 PhaseEquiv (Word.cons (.cup j r a s) (.cons (.cross i false a b v)
       (LocalRelations.singleton (.cross j false b c u)))) (LocalRelations.singleton
     (.cup i r c m)) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, e⟩ := exists_adjacent_embedding A
 obtain ⟨F, l⟩ := StrandEmbedding.removePair H
 have g := shift_insertion A l e
 let P := Step.cup j r a s
 let Q := Step.cross i false a b v; let R := Step.cross j false b c u; let M := Step.cup i r c m; let W := Word.cons P (.cons Q (LocalRelations.singleton R))
 let E : RestrictedStep F T P (cupOp 1) := RestrictedStep.cup (i := 1) g
 let G : RestrictedStep T T Q (crossOp 0 false) := RestrictedStep.cross (i := 0) H; let B : RestrictedStep T T R (crossOp 1 false) := RestrictedStep.cross (i := 1) e
 let Y' : RestrictedStep F T M (cupOp 0) := RestrictedStep.cup (i := 0) l
 let w : RestrictedWord F T W [cupOp 1, crossOp 0 false, crossOp 1 false] :=
   RestrictedWord.cons E (RestrictedWord.cons G (RestrictedWord.cons B (.nil _)))
 let m' : RestrictedWord F T (LocalRelations.singleton M) [cupOp 0] :=
   RestrictedWord.cons Y' (.nil _)
 refine RelativePhase.phaseEquiv_of_validTable _ _ w m' (Tables.SlideCup.valid (firstParity i) true)
   (marks_shift A l e).symm (marks_adjacent A _ H e).symm ?_ ?_ ?_ ?_ (thin_singleton _)
   (paired_singleton _ z) ?_
 · change [marks T, marks T, marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · change [marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · intro z; let s0 := decide (T.spectator z < top j); let t0 := decide (T.spectator z < top i);
   change ([s0, t0, s0],[t0])∈[([true, true, true],[true]), ([false, false, false],[false])]
   rw [show s0 = t0 from by unfold s0 t0;simp only [spectator_before_adjacent_iff A H e z]]; cases t0<;>simp
 · exact BraidConjugation.post P.orientationData.thin (BasedTangle.bijectiveEnds_comp _ _
       BraidConjugation.crossing_bijective (cable_cross j false))

 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cup,
     BraidConjugation.class_crossing i false a b v, BraidConjugation.class_crossing j false b c u,
     DiagramClass.cup_slide (i := j) (j := i) (Or.inr A)]

lemma slide_cap_right (A : i.val+1 = j.val) {r : Fin n→Bool}
    (s : CupDirections j r a) (v : b = a∘Permutation.swap i)(u : c = b∘Permutation.swap j)(m :
        CupDirections i r c) (p : Permutation (n+2))(q : Permutation n)
    (z : (Word.cons (.cross i false a b v) (.cons (.cross j false b c u)
            (LocalRelations.singleton (.cap i r c m)))).CompatiblePermutations p q) :
 PhaseEquiv (LocalRelations.singleton (Step.cap j r a s)) (Word.cons (.cross i false a b v)
     (.cons (.cross j false b c u) (LocalRelations.singleton (.cap i r c m)))) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, e⟩ := exists_adjacent_embedding A
 obtain ⟨F, l⟩ := StrandEmbedding.removePair H
 have g := shift_insertion A l e
 let P := Step.cap i r c m
 let Q := Step.cross i false a b v; let R := Step.cross j false b c u; let M := Step.cap j r a s; let W := Word.cons Q (.cons R (LocalRelations.singleton P))
 let E : RestrictedStep T F P (capOp 0) := RestrictedStep.cap (i := 0) l
 let G : RestrictedStep T T Q (crossOp 0 false) := RestrictedStep.cross (i := 0) H; let B : RestrictedStep T T R (crossOp 1 false) := RestrictedStep.cross (i := 1) e
 let Y' : RestrictedStep T F M (capOp 1) := RestrictedStep.cap (i := 1) g
 let w : RestrictedWord T F W [crossOp 0 false, crossOp 1 false, capOp 0] :=
   RestrictedWord.cons G (RestrictedWord.cons B (RestrictedWord.cons E (.nil _)))
 let m' : RestrictedWord T F (LocalRelations.singleton M) [capOp 1] :=
   RestrictedWord.cons Y' (.nil _)
 refine RelativePhase.phaseEquiv_of_validTable _ _ m' w (Tables.SlideCap.valid (firstParity i) true)
   (marks_adjacent A _ H e).symm (marks_shift A l e).symm ?_ ?_ ?_ (thin_singleton _)
   (BraidConjugation.pre BraidConjugation.crossing_bijective
     (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _)))
   (paired_of_rank _ _ _ z) ?_
 · change [marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · change [marks T, marks T, marks T] = _; rw [marks_adjacent A _ H e]; rfl
 · intro z; let s0 := decide (T.spectator z < top j); let t0 := decide (T.spectator z < top i);
   change ([s0],[t0, s0, t0])∈[([true],[true, true, true]), ([false],[false, false, false])]
   rw [show s0 = t0 from by unfold s0 t0;simp only [spectator_before_adjacent_iff A H e z]]; cases t0<;>simp
 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cap,
     BraidConjugation.class_crossing i false a b v, BraidConjugation.class_crossing j false b c u]
 exact DiagramClass.cap_slide (i := j) (j := i) (Or.inr A) false

end

end OAI.Geometry.Skein.LeePhase.LocalRelations

namespace OAI.Geometry.Skein.LeePhase.LocalRelations

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Complexes.ChainComplex Lee.ColoringSystem Lee.Diagram.Position
open Lee.BasedTangle hiding identityResolution
open RelativePhase
open RestrictedWord (marks)
open scoped Matrix Classical
noncomputable section
variable {m n k l : ℕ} {Y : Type}
variable {i j : Position (n+2)} {u v : Position n}

private lemma exists_disjoint_embedding (r : i.val+1 < j.val) :
    ∃ Y : Type, Nonempty (Fintype Y) ∧ ∃ (p : StrandEmbedding 4 (n+2+2) Y),
      MarksPair (0 : Position 2) i p ∧ MarksPair (2 : Position 2) j p := by
 let V := ![top i, bot i, top j, bot j]
 obtain ⟨Y, H, p, d⟩ :=
   StrandEmbedding.exists_of_strictMono (show StrictMono V from Fin.strictMono_iff_lt_succ.mpr
       fun x => by
    fin_cases x
    exacts [Nat.lt_succ_self _, r, Nat.lt_succ_self _])
 refine ⟨Y, H, p, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> exact Eq.trans (congrFun d _) rfl

private lemma marks_disjoint (p : StrandEmbedding 4 (n+2+2) Y) (l : MarksPair (0 : Position 2) i p)
    (r : MarksPair (2 : Position 2) j p) :
    marks p =[firstParity i, ! firstParity i, firstParity j, ! firstParity j] := by
 unfold marks StrandEmbedding.restrictCore;rw [ofFn_succ, ofFn_succ, ofFn_succ, ofFn_succ, ofFn_zero]
 let V : Position 2 := 0; let W : Position 2 := 2
 change [checkerboard (p.core (top V)), checkerboard (p.core (bot V)),
     checkerboard (p.core (top W)), checkerboard (p.core (bot W))] = _
 dsimp only [V, W];rw [l.mapFirst, l.mapSecond, r.mapFirst, r.mapSecond, edge_opp, edge_opp];rfl

lemma restrict_disjoint {T : StrandEmbedding 4 (n+2+2) Y} {P : StrandEmbedding 2 (n+2) Y}
    {b b' : Position 2} (y : Position.skipPair b (0 : Fin 2) = top b')
    (Y' : Position.skipPair b 1 = bot b')
   (h : Apart i j u v)(t : InsertsPair b i P T)(k : MarksPair b' j T) :
  MarksPair 0 v P ∧ marks P=[firstParity j, !firstParity j] ∧ ∀y : Y,
    (T.spectator y < Position.top j ↔ P.spectator y < Position.top v) := by
 have w : top j = Position.skipPair i (top v) := Position.tops (Position.apart_symm h); have e : bot j = Position.skipPair i (bot v) := Position.bots (Position.apart_symm h)
 have s : P.core 0 = top v :=
   Position.injective _ (Eq.trans (t.mapSkip 0).symm (y ▸ k.mapFirst.trans w))
 have a : P.core 1 = bot v :=
   Position.injective _ (Eq.trans (t.mapSkip 1).symm (Y' ▸ k.mapSecond.trans e))
 refine ⟨⟨s, a⟩, ?_, ?_⟩
 · unfold marks StrandEmbedding.restrictCore; rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; change [checkerboard (P.core 0), checkerboard (P.core 1)] = _
   unfold firstParity; rw [s, a, w, checkerboard_skipPair, edge_opp]
 intro z; rw [w, t.mapSpectator]; constructor
 · exact Permutation.lt_of_skipPair_lt

 intro k; unfold Position.skipPair; rw [Fin.lt_def]; dsimp only; simp only [Fin.lt_def] at k; split_ifs<;>omega

variable {a b c d : Fin (n+2+2)→Bool}

lemma commute_crossings (r : i.val+1 < j.val) (h : Apart i j u v) (l : b = a∘ Permutation.swap i)
    (m : c = b∘ Permutation.swap j) (k : d = a∘ Permutation.swap j) (g : c = d∘Permutation.swap i)
    {V W} (P : (Word.cons (.cross j false a d k) (LocalRelations.singleton
          (.cross i false d c g))).CompatiblePermutations V W) :
 PhaseEquiv (Word.cons (.cross i false a b l) (LocalRelations.singleton (.cross j false b c m)))
   (Word.cons (.cross j false a d k) (LocalRelations.singleton (.cross i false d c g))) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, D⟩ := exists_disjoint_embedding r
 let A : RestrictedStep T T (.cross i false a b l) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 2)) H
 let B : RestrictedStep T T (.cross j false b c m) (crossOp 2 false) :=
   RestrictedStep.cross (i := (2 : Position 2)) D
 let C : RestrictedStep T T (.cross j false a d k) (crossOp 2 false) :=
   RestrictedStep.cross (i := (2 : Position 2)) D
 let E : RestrictedStep T T (.cross i false d c g) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 2)) H
 refine RelativePhase.phaseEquiv_of_validTable _ _ (RestrictedWord.cons A
     (.cons B (RestrictedWord.nil _))) (RestrictedWord.cons C (.cons E (RestrictedWord.nil _)))
   (Tables.CommuteCrossings.valid (firstParity i) (firstParity j)) (marks_disjoint T H D).symm
   (marks_disjoint T H D).symm ?_ ?_ ?_ (BraidConjugation.pre BraidConjugation.crossing_bijective
     (thin_singleton _)) (BraidConjugation.pre BraidConjugation.crossing_bijective
     (thin_singleton _)) (paired_of_rank _ _ _ P) ?_
 · change [marks T, marks T] = _; rw [marks_disjoint T H D];rfl
 · change [marks T, marks T] = _; rw [marks_disjoint T H D];rfl
 · intro z; let L := decide (T.spectator z < top i); let s := decide (T.spectator z < top j)
   change ([L, s],[s, L]) ∈ [([false, true],[true, false]), ([true, true],[true, true]),
       ([false, false],[false, false])]
   have w : L = true→s = true := fun e => decide_eq_true (lt_trans (of_decide_eq_true e) (show top i < top j from (by rw [Fin.lt_def]; unfold top;dsimp only; omega)))
   exact (show ∀ a b : Bool, (a = true→b = true)→ ([a, b],[b, a]) ∈ _ by decide) L s w
 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity,
     BraidConjugation.class_crossing i false a b l, BraidConjugation.class_crossing j false b c m,
     BraidConjugation.class_crossing j false a d k, BraidConjugation.class_crossing i false d c g]
 exact DiagramClass.commute_crossings h _ _

lemma commute_cup_left (r : i.val+1 < j.val) (h : Apart i j u v) {x y : Diagram.Orientations (n+2)}
    (l : CupDirections i x a) (m : b = a∘ Permutation.swap j) (k : y = x∘ Permutation.swap v)
    (g : CupDirections i y b) {V W} (U : (Word.cons (.cross v false x y k)
        (LocalRelations.singleton (.cup i y b g))).CompatiblePermutations V W) :
 PhaseEquiv (Word.cons (.cup i x a l) (LocalRelations.singleton (.cross j false a b m)))
   (Word.cons (.cross v false x y k) (LocalRelations.singleton (.cup i y b g))) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, D⟩ := exists_disjoint_embedding r
 obtain ⟨P, L⟩ := StrandEmbedding.removePair H
 obtain ⟨Q, R, W⟩ := restrict_disjoint rfl rfl (h) L D
 let A : RestrictedStep P T (.cup i x a l) (cupOp 0) := RestrictedStep.cup (i := (0 : Position 2)) L
 let B : RestrictedStep T T (.cross j false a b m) (crossOp 2 false) :=
   RestrictedStep.cross (i := (2 : Position 2)) D
 let C : RestrictedStep P P (.cross v false x y k) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 0)) Q
 let E : RestrictedStep P T (.cup i y b g) (cupOp 0) := RestrictedStep.cup (i := (0 : Position 2)) L
 refine RelativePhase.phaseEquiv_of_validTable _ _ (RestrictedWord.cons A
     (.cons B (RestrictedWord.nil _))) (RestrictedWord.cons C (.cons E (RestrictedWord.nil _)))
   (Tables.CommuteCup.valid (firstParity i) (firstParity j) false) R.symm
   (marks_disjoint T H D).symm ?_ ?_ ?_ (BraidConjugation.post (Step.orientationData _ |>.thin)
     (cable_cross ..)) (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _))
   (paired_of_rank _ _ _ U) ?_
 · change [marks T, marks T] = _; rw [marks_disjoint T H D];rfl
 · change [marks P, marks T] = _; rw [marks_disjoint T H D, R];rfl
 · intro z; let A := decide (T.spectator z < top i); let B := decide (T.spectator z < top j)
   have w : A = true→B = true := fun e => decide_eq_true (lt_trans (of_decide_eq_true e) (show top i < top j from (by rw [Fin.lt_def]; unfold top;dsimp only; omega)))
   change ([A, B],[decide (P.spectator z < top v), A]) ∈ _
   rw [show decide (P.spectator z < top v) = B from (by unfold B;simp only [W z])]
   exact (show ∀ A B : Bool, (A = true→B = true)→([A, B],[B, A]) ∈
       ([false, true],[true, false])::[([true, true],[true, true]),
         ([false, false],[false, false])] by decide) A B w
 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cup,
     BraidConjugation.class_crossing j false a b m, BraidConjugation.class_crossing v false x y k]
 exact DiagramClass.commute_cup (h) _

lemma commute_cap_left (r : i.val+1 < j.val) (h : Apart i j u v) {x y : Diagram.Orientations (n+2)}
    (l : CupDirections i x a) (m : b = a∘ Permutation.swap j) (k : y = x∘ Permutation.swap v)
    (g : CupDirections i y b) {V W} (U : (Word.cons (.cap i x a l) (LocalRelations.singleton
          (Step.cross v false x y k))).CompatiblePermutations V W) :
 PhaseEquiv (Word.cons (.cross j false a b m) (LocalRelations.singleton (Step.cap i y b g)))
   (Word.cons (.cap i x a l) (LocalRelations.singleton (.cross v false x y k))) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, D⟩ := exists_disjoint_embedding r
 obtain ⟨P, L⟩ := StrandEmbedding.removePair H
 obtain ⟨Q, R, W⟩ := restrict_disjoint rfl rfl (h) L D
 let A : RestrictedStep T P (.cap i x a l) (capOp 0) := RestrictedStep.cap (i := (0 : Position 2)) L
 let B : RestrictedStep T T (.cross j false a b m) (crossOp 2 false) :=
   RestrictedStep.cross (i := (2 : Position 2)) D
 let C : RestrictedStep P P (.cross v false x y k) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 0)) Q
 let E : RestrictedStep T P (.cap i y b g) (capOp 0) := RestrictedStep.cap (i := (0 : Position 2)) L
 refine RelativePhase.phaseEquiv_of_validTable _ _ (RestrictedWord.cons B
     (.cons E (RestrictedWord.nil _))) (RestrictedWord.cons A (.cons C (RestrictedWord.nil _)))
   (Tables.CommuteCap.valid (firstParity i) (firstParity j) false) (marks_disjoint T H D).symm
   R.symm ?_ ?_ ?_ (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _))
   (BraidConjugation.post (Step.orientationData _ |>.thin) (cable_cross ..))
   (paired_of_rank _ _ _ U) ?_
 · change [marks T, marks T] = _; rw [marks_disjoint T H D];rfl
 · change [marks T, marks P] = _; rw [marks_disjoint T H D, R];rfl
 · intro z; let A := decide (T.spectator z < top i); let B := decide (T.spectator z < top j)
   have w : A = true→B = true := fun e => decide_eq_true (lt_trans (of_decide_eq_true e) (show top i < top j from (by rw [Fin.lt_def]; unfold top;dsimp only; omega)))
   change ([B, A],[A, decide (P.spectator z < top v)]) ∈ _
   rw [show decide (P.spectator z < top v) = B from (by unfold B;simp only [W z])]
   exact (show ∀ A B : Bool, (A = true→B = true)→([B, A],[A, B]) ∈
       ([true, false],[false, true])::[([true, true],[true, true]),
         ([false, false],[false, false])] by decide) A B w
 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cap,
     BraidConjugation.class_crossing j false a b m, BraidConjugation.class_crossing v false x y k]
 exact (DiagramClass.commute_cap (h) _).symm

lemma commute_cup_right (r : i.val+1 < j.val) (h : Apart i j u v) {x y : Diagram.Orientations (n+2)}
    (l : CupDirections j x a) (m : b = a∘ Permutation.swap i) (k : y = x∘ Permutation.swap u)
    (g : CupDirections j y b) {V W} (U : (Word.cons (.cross u false x y k)
        (LocalRelations.singleton (.cup j y b g))).CompatiblePermutations V W) :
 PhaseEquiv (Word.cons (.cup j x a l) (LocalRelations.singleton (.cross i false a b m)))
   (Word.cons (.cross u false x y k) (LocalRelations.singleton (.cup j y b g))) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, D⟩ := exists_disjoint_embedding r
 obtain ⟨P, L⟩ := StrandEmbedding.removePair D
 obtain ⟨Q, R, W⟩ := restrict_disjoint rfl rfl (Position.apart_symm h) L H
 let A : RestrictedStep P T (.cup j x a l) (cupOp 2) := RestrictedStep.cup (i := (2 : Position 2)) L
 let B : RestrictedStep T T (.cross i false a b m) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 2)) H
 let C : RestrictedStep P P (.cross u false x y k) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 0)) Q
 let E : RestrictedStep P T (.cup j y b g) (cupOp 2) := RestrictedStep.cup (i := (2 : Position 2)) L
 refine RelativePhase.phaseEquiv_of_validTable _ _ (RestrictedWord.cons A
     (.cons B (RestrictedWord.nil _))) (RestrictedWord.cons C (.cons E (RestrictedWord.nil _)))
   (Tables.CommuteCup.valid (firstParity i) (firstParity j) true) R.symm
   (marks_disjoint T H D).symm ?_ ?_ ?_ (BraidConjugation.post (Step.orientationData _ |>.thin)
     (cable_cross ..)) (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _))
   (paired_of_rank _ _ _ U) ?_
 · change [marks T, marks T] = _; rw [marks_disjoint T H D];rfl
 · change [marks P, marks T] = _; rw [marks_disjoint T H D, R];rfl
 · intro z; let A := decide (T.spectator z < top i); let B := decide (T.spectator z < top j)
   have w : A = true→B = true := fun e => decide_eq_true (lt_trans (of_decide_eq_true e) (show top i < top j from (by rw [Fin.lt_def]; unfold top;dsimp only; omega)))
   change ([B, A],[decide (P.spectator z < top u), B]) ∈ _
   rw [show decide (P.spectator z < top u) = A from (by unfold A;simp only [W z])]
   exact (show ∀ A B : Bool, (A = true→B = true)→([B, A],[A, B]) ∈
       ([true, false],[false, true])::[([true, true],[true, true]),
         ([false, false],[false, false])] by decide) A B w
 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cup,
     BraidConjugation.class_crossing i false a b m, BraidConjugation.class_crossing u false x y k]
 exact DiagramClass.commute_cup (Position.apart_symm h) _

lemma commute_cap_right (r : i.val+1 < j.val) (h : Apart i j u v) {x y : Diagram.Orientations (n+2)}
    (l : CupDirections j x a) (m : b = a∘ Permutation.swap i) (k : y = x∘ Permutation.swap u)
    (g : CupDirections j y b) {V W} (U : (Word.cons (.cap j x a l) (LocalRelations.singleton
          (Step.cross u false x y k))).CompatiblePermutations V W) :
 PhaseEquiv (Word.cons (.cross i false a b m) (LocalRelations.singleton (Step.cap j y b g)))
   (Word.cons (.cap j x a l) (LocalRelations.singleton (.cross u false x y k))) := by
 classical
 obtain ⟨Y, ⟨_⟩, T, H, D⟩ := exists_disjoint_embedding r
 obtain ⟨P, L⟩ := StrandEmbedding.removePair D
 obtain ⟨Q, R, W⟩ := restrict_disjoint rfl rfl (Position.apart_symm h) L H
 let A : RestrictedStep T P (.cap j x a l) (capOp 2) := RestrictedStep.cap (i := (2 : Position 2)) L
 let B : RestrictedStep T T (.cross i false a b m) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 2)) H
 let C : RestrictedStep P P (.cross u false x y k) (crossOp 0 false) :=
   RestrictedStep.cross (i := (0 : Position 0)) Q
 let E : RestrictedStep T P (.cap j y b g) (capOp 2) := RestrictedStep.cap (i := (2 : Position 2)) L
 refine RelativePhase.phaseEquiv_of_validTable _ _ (RestrictedWord.cons B
     (.cons E (RestrictedWord.nil _))) (RestrictedWord.cons A (.cons C (RestrictedWord.nil _)))
   (Tables.CommuteCap.valid (firstParity i) (firstParity j) true) (marks_disjoint T H D).symm R.symm
   ?_ ?_ ?_ (BraidConjugation.pre BraidConjugation.crossing_bijective (thin_singleton _))
   (BraidConjugation.post (Step.orientationData _ |>.thin) (cable_cross ..))
   (paired_of_rank _ _ _ U) ?_
 · change [marks T, marks T] = _; rw [marks_disjoint T H D];rfl
 · change [marks T, marks P] = _; rw [marks_disjoint T H D, R];rfl
 · intro z; let A := decide (T.spectator z < top i); let B := decide (T.spectator z < top j)
   have w : A = true→B = true := fun e => decide_eq_true (lt_trans (of_decide_eq_true e) (show top i < top j from (by rw [Fin.lt_def]; unfold top;dsimp only; omega)))
   change ([A, B],[B, decide (P.spectator z < top u)]) ∈ _
   rw [show decide (P.spectator z < top u) = A from (by unfold A;simp only [W z])]
   exact (show ∀ A B : Bool, (A = true→B = true)→([A, B],[B, A]) ∈
       ([false, true],[true, false])::[([true, true],[true, true]),
         ([false, false],[false, false])] by decide) A B w
 unfold LocalRelations.singleton
 simp only [class_cons, class_nil, DiagramClass.comp_identity, LocalRelations.class_cap,
     BraidConjugation.class_crossing i false a b m, BraidConjugation.class_crossing u false x y k]
 exact (DiagramClass.commute_cap (Position.apart_symm h) _).symm

end

end OAI.Geometry.Skein.LeePhase.LocalRelations
