import OAI.Algebra.ArcAlgebra.Koszulity
import OAI.Algebra.Graded.KoszulDuality.DualCategory
import OAI.CategoryTheory.BigradedDG.HochschildTrace.FirstDiagonal
import OAI.CategoryTheory.BigradedDG.HochschildTrace.MatchingCups

/-!
The matching presentation of the disk satisfies the tangle relations. Its first diagonal obeys the
bound obtained from twists and cups.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

open OAI.Algebra.ArcAlgebra
set_option backward.isDefEq.respectTransparency false

variable {n i j k : ℕ} {q : ℤ} {f : Raw} {p v w : Word} {t : Bool}

def AdjacentPair (i j k : ℕ) := (i = k ∧ j = k+1) ∨ (j = k ∧ i = k+1)

namespace AdjacentPair
variable (e : AdjacentPair i j k)
include e

lemma swap : AdjacentPair j i k := Or.symm e

lemma exchange_color (h : color (insertPair i t p) i = color p k) :
    insertPair i t p = insertPair j (!t) p := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact insertPair_move h
  · exact insertPair_move' h

lemma color_insertCup (h : HasOppositePair j (insertPair i t p)) :
    color (insertPair i t p) i = color p k := by
  rw [fit_test] at h
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [color_insertPair, h]
    simpa only [skip, ite_eq_right (lt_irrefl i)] using color_skip (p := p) (i := i) (t := t)
      (k := i)
  · rw [←h]
    simpa only [skip, ite_eq_left (Nat.lt_succ_self j)] using color_skip (p := p) (i := j+1)
      (t := t) (k := j)

lemma adjacent_cups_ne : insertPair i false v ≠ insertPair j false w := by
  intro eq
  have := congrFun eq (k+1)
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at this

abbrev strandColor (k : ℕ) (p : Word) := color p k

lemma adjacent_cancellation (hi : i ≤ 2*n) (hj : j ≤ 2*n) (a : Dyck n) :
    LabelReduction n i (insertPair j false a.val) a.val (strandColor k) where
  index_le := hi
  avoids _ := e.swap.adjacent_cups_ne
  balanced := a.balanced
  colorProjection := Or.inr ⟨_, rfl⟩
  admissibleLabel_iff := by
    intro t p
    constructor
    · intro h
      have eq := e.color_insertCup (h.inserted hj)
      rw [e.exchange_color eq, admissibleLabel_insertPair hj] at h
      exact ⟨h, eq⟩
    · rintro ⟨h, eq⟩
      rw [e.exchange_color eq, admissibleLabel_insertPair hj]
      exact h
  flipCount_eq := by
    intro t p h
    rw [e.exchange_color (e.color_insertCup (h.inserted hj)), flips_insertPair hj]
    cases t <;> simp [bit, add_comm]

lemma adjacent_eq :
    cross i (strandColor k) p = cross j (strandColor k) p := by
  unfold cross
  rw [e.exchange_color (color_eq_iff.mpr rfl)]
  congr 1
  apply (color_eq_iff (p := p)).mp
  exact e.swap.color_insertCup ⟨_, _, (e.exchange_color (color_eq_iff.mpr rfl)).symm⟩

lemma fill_adjacent :
    weightedExtension i (strandColor k) f = weightedExtension j (strandColor k) f := by
  funext r
  by_cases g : ∃ p, r = cross i (strandColor k) p
  · obtain ⟨p, rfl⟩ := g
    rw [weightedExtension_cross, e.adjacent_eq, weightedExtension_cross]
  rw [weightedExtension_apply, weightedExtension_apply, ite_eq_right (fun h => g ⟨_, h⟩),
      ite_eq_right
    (fun h => g ⟨_, h.trans e.swap.adjacent_eq⟩)]

end AdjacentPair

section
variable [HasMultiplicativeFiltration] {C : BasedCompletion (dyckCategory n)}
  {D : BasedCompletion (dyckCategory (n+1))}
variable {x z : C} {y : D} {U : DGFunctor C D}

lemma TwistRealization.adjacent_cancel {K L : TwistData C.cat D.cat}
    (g : TwistRealization K i) (h : TwistRealization L j) (e : AdjacentPair i j k) :
    Nonempty (ShiftedNatIso (intShift 1) (K.cap ◇ L.cup) (idFunctor C)) := by
  let T := generatorPresentation C
  let A a := g.up (T a)
  let B a := h.up (T a)
  have hk (a) : LabelReduction n i (B a).word (T a).word (AdjacentPair.strandColor k) :=
    e.adjacent_cancellation g.index_le h.index_le a
  let f a := g.saddleHom (T a) (B a) (AdjacentPair.strandColor k)
  have nat {a b} (c : hom (C.generator a) (C.generator b)) :
      f b ◆ K.cup.map c = L.cup.map c ◆ f a := by
    induction c using raw_ind (T b) (T a) with
    | add => simp [*]
    | raw q r hr =>
      unfold f
      rw [g.saddleHom_act _ _ _ (hk b) hr, h.map_diagramHom _ _ hr, CupRealization.saddleHom,
        diagramHom_pair (B b) (B a) (A a) (hr.cup h.index_le) (saddleLabel_degree (hk a))]
      have fe :
          saddleLabel n i (AdjacentPair.strandColor k) (T a).word = saddleLabel n j
            (AdjacentPair.strandColor k) (T a).word :=
        e.fill_adjacent
      rw [fe, mul_comm, saddleLabel_mul hr.swap, e.fill_adjacent]
  let t a := K.cupAdj.mate (f a)
  have ct a : Homogeneous (intShift 1) (t a) :=
    (K.cupAdj.mate_homogeneous (g := f a) (diagramHom_homogeneous ..)).retag (by decide)
  obtain ⟨u, cu, slots⟩ := install (F := idFunctor C) (G := K.cap ◇ L.cup) t ct (by
    intro a b c
    change (K.cap.map (f b) ◆ K.cupAdj.η _) ◆ c =
      K.cap.map (L.cup.map c) ◆ K.cap.map (f a) ◆ K.cupAdj.η _
    rw [comp_assoc, K.cupAdj.incoming, ←comp_assoc, ←map_comp, nat, map_comp, comp_assoc])
  obtain ⟨r, _⟩ :=
    vertex_shiftedNatIso (PreservesConcentration.idFunctor C)
      (g.cap.compFunctor h.preservesConcentration) cu (fun a => by
    rw [slots]
    exact K.cupAdj.mate_iff.mp (g.saddleHom_universal _ _ (hk a)))
  exact ⟨r⟩

lemma TwistRealization.adjacent {K L : TwistData C.cat D.cat}
    (g : TwistRealization K i) (h : TwistRealization L (i+1)) :
    Nonempty (TwistData.Adjacent K L) := by
  have e : AdjacentPair i (i+1) i := Or.inl ⟨rfl, rfl⟩
  obtain ⟨f⟩ := g.adjacent_cancel h e
  obtain ⟨d⟩ := h.adjacent_cancel g e.swap
  exact ⟨f, d⟩

end

variable {i' j' : ℕ}

lemma hasCup_stable (h : AdjacentInsertion j' i i' j) :
    HasCup i' (insertPair j' false v) → HasCup i v := by
  rintro ⟨w, e⟩
  obtain ⟨s, r, rfl⟩ := h.factor e
  rw [h.insertPair_exchange, insertPair_eq] at e
  exact ⟨r, by rw [e.1]⟩

private lemma cup_off (miss : ¬ ∃ s t r, p = insertPair i s (insertPair j t r)) :
    cup i (cup j f) p = 0 := by
  by_cases h : HasOppositePair i p
  · obtain ⟨s, r, rfl⟩ := h
    rw [cup_insertPair, cup_apply, ite_eq_right]
    rintro ⟨t, u, rfl⟩
    exact miss ⟨s, t, u, rfl⟩
  rw [cup_apply, ite_eq_right h]

lemma cup_interchange (h : AdjacentInsertion j' i i' j) :
    cup j' (cup i f) = cup i' (cup j f) := by
  funext r
  by_cases g : ∃ s t p, r = insertPair j' s (insertPair i t p)
  · obtain ⟨s, t, p, rfl⟩ := g
    rw [cup_insertPair, cup_insertPair, h.insertPair_exchange, cup_insertPair, cup_insertPair]
  rw [cup_off g, cup_off]
  rintro ⟨s, t, p, rfl⟩
  exact g ⟨t, s, p, h.insertPair_exchange.symm⟩

variable [HasMultiplicativeFiltration] {C : BasedCompletion (dyckCategory n)}
section
variable {x y z : C} (X : MatchingPresentation x) (Y : MatchingPresentation y)
  (Z : MatchingPresentation z)

def matchingIdentity := diagramHom X Y 0 (baseFunction n X.word Y.word)

lemma matchingIdentityL (e : X.word = Y.word) (hf : Filtered n Y.word Z.word q f) :
    matchingIdentity X Y ◆ diagramHom Y Z q f = diagramHom X Z q f := by
  rw [matchingIdentity, diagramHom_pair X Y Z _ hf, zero_add, e, hf.left_id]
  rw [e]; exact Filtered.self

lemma matchingIdentityR (e : Y.word = Z.word) (hf : Filtered n X.word Y.word q f) :
    diagramHom X Y q f ◆ matchingIdentity Y Z = diagramHom X Z q f := by
  rw [matchingIdentity, diagramHom_pair X Y Z hf, add_zero, mul_comm, ←e, hf.swap.left_id]
  rw [e]; exact Filtered.self

lemma matchingIdentity_inv (e : X.word = Y.word) :
    matchingIdentity X Y ◆ matchingIdentity Y X = id x := by
  nth_rw 2 [matchingIdentity]
  rw [matchingIdentityL _ _ _ e, ←e, diagramHom_id]
  rw [e]; exact Filtered.self

end

variable {D : BasedCompletion (dyckCategory (n+1))} {E : BasedCompletion (dyckCategory (n+1+1))}
variable {K L : TwistData C.cat D.cat} {K' L' : TwistData D.cat E.cat}

lemma TwistRealization.interchange (g : TwistRealization K i) (g' : TwistRealization K' i')
    (h : TwistRealization L j) (h' : TwistRealization L' j')
    (e : AdjacentInsertion j' i i' j) :
    Nonempty (BeckChevalley K K' L.cup L'.cup) := by
  let A a := h'.up (g.up (generatorPresentation C a))
  let B a := g'.up (h.up (generatorPresentation C a))
  have eq (a) : (A a).word = (B a).word := e.insertPair_exchange
  obtain ⟨u, c, t⟩ := install (q := 0) (F := K'.cup ◇ L.cup) (G := L'.cup ◇ K.cup)
    (fun a => matchingIdentity (A a) (B a)) (fun _ => diagramHom_homogeneous ..) (by
      intro a b z
      change matchingIdentity (A b) (B b) ◆ K'.cup.map (L.cup.map z) =
        L'.cup.map (K.cup.map z) ◆ matchingIdentity (A a) (B a)
      induction z using raw_ind (generatorPresentation C b) (generatorPresentation C a) with
      | add => simp [*]
      | raw q f hf =>
        rw [h.map_diagramHom _ _ hf, g.map_diagramHom _ _ hf]
        have hs :
            Filtered _ (h.up (generatorPresentation C b)).word
              (h.up (generatorPresentation C a)).word q _ :=
          hf.cup h.index_le
        have ht :
            Filtered _ (g.up (generatorPresentation C b)).word
              (g.up (generatorPresentation C a)).word q _ :=
          hf.cup g.index_le
        rw [g'.map_diagramHom _ _ hs, h'.map_diagramHom _ _ ht,
          matchingIdentityL _ _ (B a) (eq b) (hs.cup g'.index_le),
          matchingIdentityR (A b) _ _ (eq a) (ht.cup h'.index_le),
          cup_interchange e])
  obtain ⟨r, _⟩ :=
    vertex_shiftedNatIso (g'.preservesConcentration.compFunctor h.preservesConcentration)
      (h'.preservesConcentration.compFunctor g.preservesConcentration) c
    (fun a => by rw [t]; exact ⟨_, matchingIdentity_inv _ _ (eq a).symm, matchingIdentity_inv _ _ (eq a)⟩)
  apply beckChevalley r (h.preservesConcentration.compFunctor g.cap)
    (g'.cap.compFunctor h'.preservesConcentration)
  intro a
  by_cases hn : HasCup i a.val
  · obtain ⟨b, rfl⟩ := eq_insertCup_of_hasCup g.index_le hn
    have tr := h'.transports_dot i
    rw [show skip j' i = i' by have := e.layout; unfold skip; split <;> omega] at tr
    exact BeckChevalleyCriterion.universal_on_cup r g.compatibleDot g'.compatibleDot tr
      (g.onGenerator b).two_p
  · exact BeckChevalleyCriterion.simple r (fun ne => L'.cup_nz ne)
      (h.raisesShiftedGenerator (g.capShiftedGenerator (generatorPresentation D a) hn))
      (g'.capShiftedGenerator (h'.up (generatorPresentation D a)) (fun h => hn (hasCup_stable e h)))

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! The identity-coefficient trace is the ordinary `PositiveCategory` Hochschild homology.
Output the support statement and the rank bound. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
open OAI.Algebra.BigradedComplex (totalDegree)
open PointedSequence

namespace BasedCompletion

variable {I : Type} {A : PositiveCategory I} (C : BasedCompletion A) {i j k : I}

private def diagonalMap :
    Algebra.Graded.KoszulDuality.Bimodule.Map A.delta (graphBimodule (idFunctor C)) where
  g i j := {
    m := fun a => coordinates (generatorHom C a)
    degreeM := fun a => coordinates_homogeneous.mp (generatorHom_homogeneous C a)
    closed := fun a => by
      change barD (G := homComplex _ _) (coordinates (generatorHom C a)) = extend 0 _
      rw [homComplex_d, (generatorHom_closedHom C a).closed, map_zero, extend_zero]
  }
  left a b := by
    change (⨍ₘ u ← A.comp a b, coordinates (generatorHom C u)) =
      ⨍ₘ t ← coordinates (generatorHom C b), coordinates (generatorHom C a ◆ basisHom t)
    rw [generatorHom_roll C a b coordinates, basisHom_roll _ (fun d => coordinates (generatorHom C a ◆ d))] <;> simp
  right a b := by
    change (⨍ₘ u ← A.comp a b, coordinates (generatorHom C u)) =
      ⨍ₘ t ← coordinates (generatorHom C a), coordinates (basisHom t ◆ generatorHom C b)
    rw [generatorHom_roll C a b coordinates, basisHom_roll _ (fun d => coordinates (d ◆ generatorHom C b))] <;> simp

private abbrev traceChainMap := Hochschild.map C.diagonalMap

private def inverseWord (p : Path A i j) :
    hom (C.generator i) (C.generator j) →ₗ[ℂ] Coefficients A.hochschildComplex :=
  extendL (fun t => ⌜Hochschild.w t p⌝) ∘ₗ C.homEquiv.symm.toLinearMap

private lemma inverseWord_generatorHom (p : Path A i j) (a : A.A j i) :
    C.inverseWord p (generatorHom C a) = ⌜Hochschild.w a p⌝ := by
  change extend (C.homEquiv.symm (C.homEquiv ⌜a⌝)) _ = _
  rw [C.homEquiv.symm_apply_apply, extend_basisVec]

private def inverseTraceBasisMap : traceComplex (idFunctor C) → Coefficients A.hochschildComplex
  | .w t p => C.inverseWord p (basisHom t)

private lemma read_barWord (p : Path A i j) (a : hom (C.generator i) (C.generator j)) :
    extend (HochschildTrace.barWord (idFunctor C) p a) C.inverseTraceBasisMap =
      C.inverseWord p a := by
  rw [barWord_def, extend_extend]
  simp only [extend_basisVec, inverseTraceBasisMap]
  exact basisHom_roll _ _ (map_add _) (map_smul _)

private lemma diagonalMap_bij :
    Function.Bijective (fun x => extend x C.traceChainMap.m) := by
  constructor
  · refine Function.LeftInverse.injective (g := fun y => extend y C.inverseTraceBasisMap) ?_
    intro x
    change extend (extend x _) _ = _
    rw [extend_extend]
    refine Eq.trans ?_ (extend_id x)
    refine extend_congr fun z _ => ?_
    cases z with
    | w a p =>
      change extend (HochschildTrace.barWord (idFunctor C) p (generatorHom C a))
        C.inverseTraceBasisMap = _
      rw [read_barWord, inverseWord_generatorHom]
  · have hop {i j} (p : Path A i j) (a : hom (C.generator i) (C.generator j)) :
        extend (C.inverseWord p a) C.traceChainMap.m = HochschildTrace.barWord (idFunctor C) p a := by
      obtain ⟨u, rfl⟩ := C.homEquiv.surjective a
      induction u using coefficients_ind with
      | ket t =>
        rw [show C.homEquiv ⌜t⌝ = generatorHom C t from rfl, inverseWord_generatorHom,
            extend_basisVec]
        rfl
      | _ => simp [*]
    intro x
    refine ⟨extend x C.inverseTraceBasisMap, ?_⟩
    beta_reduce
    rw [extend_extend]
    refine Eq.trans ?_ (extend_id x)
    refine extend_congr fun z _ => ?_
    cases z with
    | w t p =>
      change extend (C.inverseWord p (basisHom t)) _ = _
      rw [hop, barWord_basisHom]

def diagonalTraceIso :
    Morita.CohomologyMap A.hochschildComplex.chain (traceComplex (idFunctor C)).chain :=
  C.traceChainMap.h

lemma diagonalTraceIso_bij : Function.Bijective C.diagonalTraceIso :=
  C.traceChainMap.quasi_of_bij C.diagonalMap_bij

lemma traceVanishing (s : Geometry.ExoticSphere.JetBounds.DiagonalSupport
      A.hochschildComplex.chain) :
    TraceVanishing (idFunctor C) := by
  apply traceVanishing_idFunctor
  intro w d ne y g
  obtain ⟨x, rfl⟩ := C.diagonalTraceIso_bij.surjective y
  have h := C.diagonalTraceIso.reflects_degree C.diagonalTraceIso_bij.injective g
  rw [show x = 0 from by_contradiction fun n => ne ((s w _ h n).2.2 d), map_zero]

end BasedCompletion

def FirstDiagonalBound (G : BasedComplex) (n : ℕ) : Prop :=
  (∀ w, totalDegree w = 1 → w.2 ≠ 2 → ∀ x : G.H, Morita.Homogeneous w x → x = 0) ∧
  Geometry.ExoticSphere.JetBounds.Injects (Geometry.ExoticSphere.JetBounds.diagonal G.chain 1)
    (Fin ((2*n).choose (n+1) - (2*n).choose (n+2)) → ℂ)

namespace TangleAction
variable {I : ℕ → Type} {A : ∀ n, PositiveCategory (I n)}
variable (H : TangleAction A)
variable {n i j k h : ℕ} {w : Algebra.Graded.KoszulDuality.Degree}

include H

theorem firstDiagonalBound
    (s : ∀ n, Geometry.ExoticSphere.JetBounds.DiagonalSupport (A n).hochschildComplex.chain)
    (i : I 0) (u : ∀ j, j = i)
    (flat : ∀ {a b} (c : (A 0).A a b), (A 0).q c = 0)
    (n : ℕ) :
    FirstDiagonalBound (A n).hochschildComplex n := by
  have q : H.UntwistedVanishing := fun k => (H.completion k).traceVanishing (s k)
  let C := H.completion n
  have off {w} (d : totalDegree w = 1) (ne : w ≠ returnShift 0)
      {x : (A n).hochschildComplex.H} (g : Morita.Homogeneous w x) : x = 0 := by
    apply C.diagonalTraceIso_bij.injective
    rw [map_zero]
    exact (H.firstDiagonal_estimate q i u flat d n).2 ne _ (C.diagonalTraceIso.map_degree g)
  constructor
  · exact fun _ d l _ g => off d (by rintro rfl; exact l rfl) g
  obtain ⟨p, r⟩ := (H.firstDiagonal_estimate q i u flat (diagonal_returnShift 0) n).1
  have mono :
      Geometry.ExoticSphere.JetBounds.diagonal (A n).hochschildComplex.chain 1 ≤
        (A n).hochschildComplex.chain.coh.G (returnShift 0) := by
    refine iSup_le fun w => iSup_le fun d => ?_
    by_cases e : w = returnShift 0
    · subst w; exact le_rfl
    exact fun x g => by rw [off d e g]; exact Morita.Homogeneous.zero
  refine ⟨p ∘ₗ C.diagonalTraceIso.toLinearMap ∘ₗ (Geometry.ExoticSphere.JetBounds.diagonal _
        1).subtype, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x h
  apply Subtype.ext
  apply C.diagonalTraceIso_bij.injective
  change _ = C.diagonalTraceIso 0
  rw [map_zero]
  exact r _ (C.diagonalTraceIso.map_degree (mono x.property)) h

end TangleAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

open OAI.Algebra.ArcAlgebra
set_option backward.isDefEq.respectTransparency false

private lemma exists_cup {n : ℕ} {v : Word} (h : DyckPath (n+1) v) :
    ∃ i, i ≤ 2*n ∧ (0 < n → 0 < i) ∧ HasCup i v := by
  obtain ⟨i, hi, w, rfl⟩ := h.peak
  by_cases g : 0 < n → 0 < i
  · exact ⟨i, hi, g, w, rfl⟩
  obtain (_|n) := n
  · exact absurd (by omega) g
  obtain rfl : i = 0 := by omega
  obtain ⟨j, hj, r, rfl⟩ := ((dyckPath_insertPair hi).mp h).peak
  exact ⟨j+2, by omega, by omega, _, insertPair_swap (Nat.zero_le _)⟩

theorem exists_matchingAction [HasMultiplicativeFiltration] :
    Nonempty (TangleAction dyckCategory) := by
  let C n := MatrixModel.model (dyckCategory n)
  choose K win using fun n (i : ℕ) =>
    TwistRealization.build (C n) (C (n+1)) (min_le_right i (2*n))
  have ok {n i} (h : i ≤ 2*n) : Nonempty (TwistRealization (K n i) i) := by
    simpa only [min_eq_left h] using win n i
  let g {n} (i) (h : i ≤ 2*n) := (ok h).some
  refine ⟨{
    completion := C
    twist := K
    cup_concentrated := fun n i => (win n i).some.preservesConcentration
    cap_concentrated := fun n i => (win n i).some.cap
    generatedByCups := ?_
    adjacent := fun n i h => (g i h.le).adjacent (g (i+1) h)
    leftSquare := ?_
    rightSquare := ?_
    strandDot := fun n => dot (C n)
    dotGenerated := fun n => dot_dotGenerated (C n)
    scalarCocyclesTrivial := ?_
    preservesDots := fun _ i h j => (g i h).transports_dot j
    exchangesDots := fun _ i h => (g i h).exchangesDots
  }⟩
  · intro n a
    obtain ⟨i, hi, p, f⟩ := exists_cup a.mem
    obtain ⟨b, rfl⟩ := eq_insertCup_of_hasCup hi f
    exact ⟨i, hi, p, b, ⟨((g i hi).onGenerator b).symm⟩⟩
  · intro n i j h hj
    exact (g i (h.trans hj)).interchange (g i (by omega)) (g j hj) (g (j+2) (by omega))
      ⟨Or.inr ⟨h, rfl, rfl⟩⟩
  · intro n i j h hj
    exact (g j hj).interchange (g (j+2) (by omega)) (g i (h.trans hj)) (g i (by omega))
      ⟨Or.inl ⟨h, rfl, rfl⟩⟩
  · intro n
    induction n with
    | zero =>
      have : Subsingleton (Dyck 0) := ⟨fun a b =>
        FamilyWord.ext (a.balanced.zero.trans b.balanced.zero.symm)⟩
      exact ScalarCocyclesTrivial.trivial (C 0)
    | succ n ih => exact (g 0 (Nat.zero_le (2*n))).scalarCocyclesTrivial_differential ih

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Trace bound for the concrete quadratic corner. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

open OAI.Algebra.ArcAlgebra
set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.ExoticSphere.JetBounds

lemma matching_positive [HasMultiplicativeFiltration] (n : ℕ) :
    DiagonalSupport (dyckCategory n).hochschildComplex.chain :=
  fun _ _ g ne => secure_part (e := includeFamily dyckFamily n) balancedCategory_pure
    ((balancedCategory n).homologyModel.parityGrading (koszul_balancedCategory n)) g ne

theorem matching_firstDiagonalBound [HasMultiplicativeFiltration] (n : ℕ) :
    HochschildTrace.FirstDiagonalBound (dyckCategory n).hochschildComplex n := by
  refine exists_matchingAction.some.firstDiagonalBound matching_positive ⟨_, dyckPath_emptyWord⟩
    (fun j => FamilyWord.ext (dyck_emptyWord j)) ?_ n
  intro a b c
  change arrowDegree 0 _ _ _ = 0
  simp [arrowDegree, flips]

lemma matching_traceBound [HasMultiplicativeFiltration] (n : ℕ) :
    Injects (ComplementTraces (dualCategory (koszul_balancedCategory n))
        (Set.range (includeFamily dyckFamily n)))
      (Fin (spinOne n) → ℂ) :=
  injects_trans
    (((balancedCategory n).homologyModel.pathPresentation (koszul_balancedCategory n)).from_traces
      ((balancedCategory n).homologyModel.parityGrading (koszul_balancedCategory n)) (includeFamily dyckFamily n) balancedCategory_pure (matching_firstDiagonalBound n).1)
    (matching_firstDiagonalBound n).2

theorem disk_firstDiagonalBound (S : Geometry.Skein.SignedDisk.Sectors) :
    SpinOneBound (arcCover S) := by
  intro n
  let := hasMultiplicativeFiltration S.formal
  change Injects (ComplementTraces (dualCategory (koszul_balancedCategory n))
      (Set.range (matchingEmbedding n))) (Fin (spinOne n) → ℂ)
  have h : Set.range (matchingEmbedding n) = Set.range (includeFamily dyckFamily n) := by
    exact (MatchingBoundary.strip n).equiv.symm.surjective.range_comp (includeFamily dyckFamily n)
  rw [h]
  exact matching_traceBound n

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
