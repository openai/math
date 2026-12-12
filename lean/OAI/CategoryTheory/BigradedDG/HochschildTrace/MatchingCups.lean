import OAI.CategoryTheory.BigradedDG.HochschildTrace.MatchingMorphisms

/-!
Cup insertion on planar matchings and the saddle morphisms determining its shifted adjunction and
twist.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

open OAI.Algebra.ArcAlgebra
set_option backward.isDefEq.respectTransparency false

variable {n i : ℕ} {q : ℤ} {f : Raw} {p : Word}

abbrev insertCup (hi : i ≤ 2*n) (a : Dyck n) : Dyck (n+1) :=
  ⟨insertPair i false a.val, (dyckPath_insertPair hi).mpr a.mem⟩

variable [HasMultiplicativeFiltration] {C : BasedCompletion (dyckCategory n)}
  {D : BasedCompletion (dyckCategory (n+1))}
variable {x z : C} {y : D} {U : DGFunctor C D}

structure CupRealization (U : DGFunctor C D) (i : ℕ) where
  index_le : i ≤ 2*n
  preservesConcentration : PreservesConcentration U
  onGenerator : ∀ a, ShiftedIso 0 (U (C.generator a)) (D.generator (insertCup index_le a))
  map_cup : ∀ a b q f, Filtered n a.val b.val q f →
    U.map (diagramHom (generatorPresentation C a) (generatorPresentation C b) q f) ◆ (onGenerator b).i =
      (onGenerator a).i ◆ diagramHom (generatorPresentation D (insertCup index_le a)) (generatorPresentation D (insertCup index_le b)) q (cup i f)

namespace CupRealization

variable (l : CupRealization U i) (X : MatchingPresentation x) (Z : MatchingPresentation z)

abbrev up : MatchingPresentation (U x) :=
  ⟨insertCup l.index_le X.matching, (X.iso.map U).trans (l.onGenerator X.matching)⟩

lemma map_diagramHom (hf : Filtered n X.word Z.word q f) :
    U.map (diagramHom X Z q f) = diagramHom (l.up X) (l.up Z) q (cup i f) := by
  rw [←diagramHom_via, map_comp, map_comp, ←diagramHom_via (l.up X)]
  dsimp only [up, ShiftedIso.trans, ShiftedIso.map]
  rw [comp_assoc, ←more% (l.map_cup X.matching Z.matching _ _ hf),
      more% (l.onGenerator _).right_inv]

lemma build (C : BasedCompletion (dyckCategory n)) (D : BasedCompletion (dyckCategory (n+1)))
    (hi : i ≤ 2*n) :
    ∃ U : DGFunctor C D, Nonempty (CupRealization U i) := by
  let Pic a := generatorPresentation D (insertCup hi a)
  choose M useM using fun a b =>
    induceDiagramMap (generatorPresentation C a) (generatorPresentation C b) (Pic a) (Pic b) (cup i) 0
      (fun q f hf => by rw [add_zero]; exact hf.cup hi)
  simp only [add_zero] at useM
  let seed : GeneratorFunctor C D :=
    { obj := fun a => D.generator (insertCup hi a)
      concentrated_obj := fun a => D.concentrated _
      mapLinear := fun {a b} => M b a
      map_degree := by
        intro a b w u c
        by_cases h : w.1 = 0
        · obtain ⟨f, hf, rfl⟩ :=
            diagramHom_full (generatorPresentation C b) (generatorPresentation C a)
            (c.retag (show w = intShift w.2 from Prod.ext h rfl))
          rw [useM _ _ hf]
          exact (diagramHom_homogeneous ..).retag (Prod.ext h.symm rfl)
        · rw [C.concentrated _ h c, map_zero]
          exact Homogeneous.zero
      map_id := fun a => by
        rw [← diagramHom_id (generatorPresentation C a), useM _ _ Filtered.self, cup_base hi]
        exact diagramHom_id _
      map_comp := by
        intro a b c u v
        induction u using raw_ind (generatorPresentation C c) (generatorPresentation C b) with
        | add => simp [*]
        | raw q f hf =>
          induction v using raw_ind (generatorPresentation C b) (generatorPresentation C a) with
          | add => simp [*]
          | raw r g hg =>
            rw [diagramHom_pair _ _ _ hf hg, useM _ _ (hf.mul hg), useM _ _ hf, useM _ _ hg,
              cup_mul, diagramHom_pair (Pic c) (Pic b) (Pic a) (hf.cup hi) (hg.cup hi)] }
  obtain ⟨U, leg, stat, eq⟩ := seed.extend
  refine ⟨U, ⟨hi, stat, leg, ?_⟩⟩
  intro a b q f hf
  rw [eq]
  exact congrArg ((leg a).i ◆ ·) (useM a b hf)

include l in
lemma transports_dot (k : ℕ) :
    (dot C k).CommutesStrictly (dot D (skip i k)) U := by
  let X := dot C k
  let Y := dot D (skip i k)
  have e : U ⋙ₛ X.val = Y.val ⋘ₛ U := by
    apply (X.property.homogeneous.whiskerTarget U).trans_ext
      (Y.property.homogeneous.whiskerSource U)
    intro a
    change U.map ((dot C k).dot (C.generator a)) = (dot D (skip i k)).dot _
    rw [existsDot_matchingPresentation (generatorPresentation C a), l.map_diagramHom _ _
        (dotLabel_degree k), existsDot_matchingPresentation (l.up (generatorPresentation C a))]
    congr 1
    unfold dotLabel
    change cup i _ = colorSign (skip i k) *
      baseFunction (n+1) (insertPair i false a.val) (insertPair i false a.val)
    rw [← cup_base l.index_le]
    funext p
    by_cases hp : HasOppositePair i p
    · obtain ⟨t, r, rfl⟩ := hp
      simp [colorSign, color_skip]
    · simp [cup_apply, hp]
  exact fun x => congrArg (fun a : U ⇉ₛ U => app a x) e

include l in
lemma adjacentDots_eq (a : Dyck n) :
    (dot D i).dot (U (C.generator a)) = (dot D (i+1)).dot (U (C.generator a)) := by
  rw [existsDot_matchingPresentation (l.up (generatorPresentation C a)),
      existsDot_matchingPresentation (l.up (generatorPresentation C a))]
  congr 1
  unfold dotLabel
  funext p
  simp only [Pi.mul_apply]
  by_cases h : baseFunction (n+1) (insertPair i false a.val) (insertPair i false a.val) p = 0
  · simp only [MatchingPresentation.word, h, mul_zero]
  · obtain ⟨t, r, rfl⟩ := (baseFunction_ne.mp h).1.inserted l.index_le
    simp only [colorSign, color_insertPair (i := i)]

open OAI.Geometry.Skein.Lee

section
omit [HasMultiplicativeFiltration]
private def capLabel (i : ℕ) :=
  (Geometry.Skein.Lee.sign (alternate i false) / 2) • pairDifference i

private lemma capLabel_cup : capLabel i (cup i f) = 0 := by
  funext p; simp [capLabel]

private lemma capLabel_dot : capLabel i (colorSign i * cup i f) = f := by
  funext p
  simp only [capLabel, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, pairDifference_apply,
    Pi.mul_apply, cup_insertPair, colorSign, color, insertPair_here, alternate]
  split <;> simp only [Bool.not_true, Bool.not_false, sign_true, sign_false] <;> ring

private lemma capLabel_homogeneous (hi : i ≤ 2*n) {v w}
    (hf : Filtered (n+1) (insertPair i false v) (insertPair i false w) q f) :
    Filtered n v w (q-2) (capLabel i f) :=
  (hf.pairDifference hi).smul _

private lemma capLabel_split (hi : i ≤ 2*n) {v w}
    (hf : Filtered (n+1) (insertPair i false v) (insertPair i false w) q f) :
    ∃ g, Filtered n v w q g ∧ cup i g + colorSign i * cup i (capLabel i f) = f := by
  refine ⟨_, ((hf.evalPair true hi).add (hf.evalPair false hi)).smul (1/2), ?_⟩
  funext p
  by_cases h : HasOppositePair i p
  · obtain ⟨t, r, rfl⟩ := h
    rw [Pi.add_apply, Pi.mul_apply, cup_insertPair, cup_insertPair]
    simp only [Pi.smul_apply, Pi.add_apply, evalPair_apply, smul_eq_mul, capLabel,
      LinearMap.smul_apply, pairDifference_apply, colorSign, color, insertPair_here]
    unfold alternate
    cases t <;> split <;> simp only [Bool.not_true, Bool.not_false, sign_true, sign_false] <;> ring
  · rw [Pi.add_apply, Pi.mul_apply, cup_apply, cup_apply, ite_eq_right h, ite_eq_right h, mul_zero,
        zero_add]
    exact (hf.supp fun hp => h (hp.1.inserted hi)).symm

end
include l X Z
lemma dotDecomposition : DotDecomposition U (dot D i) x z := by
  constructor
  · obtain ⟨bot, b⟩ := induceDiagramMap (l.up Z) (l.up X) Z X (evalPair i false) 0
      (fun _ _ hf => by rw [add_zero]; exact hf.evalPair _ l.index_le)
    obtain ⟨top, t⟩ := induceDiagramMap (l.up Z) (l.up X) Z X (capLabel i) (-2)
      (fun _ _ hf => capLabel_homogeneous l.index_le hf)
    have test (u : hom x z) :
        bot (U.map u) = u ∧ top (U.map u) = 0 ∧
        top ((dot D i).dot _ ◆ U.map u) = u := by
      induction u using raw_ind Z X with
      | add _ _ ia ib => simp [ia,ib]
      | raw q f hf =>
        have c : Filtered _ (l.up Z).word (l.up X).word q (cup i f) := hf.cup l.index_le
        have e : evalPair i false (cup i f) = f := by funext; simp
        rw [l.map_diagramHom _ _ hf, b c, add_zero, e, t c, capLabel_cup, map_zero, dot_act _ _ _ c,
          t (c.dot i), capLabel_dot]
        simp
    intro u v h
    have e := congrArg top h
    rw [map_add, (test u).2.1, (test v).2.2, map_zero, zero_add] at e
    rw [e, fmap_zero, comp_zero, add_zero] at h
    exact ⟨by rw [← (test u).1, h, map_zero], e⟩
  intro a
  induction a using raw_ind (l.up Z) (l.up X) with
  | add _ _ hu hv =>
    obtain ⟨u, v, rfl⟩ := hu
    obtain ⟨u', v', rfl⟩ := hv
    refine ⟨u+u', v+v', ?_⟩
    rw [fmap_add, fmap_add, comp_add, add_add_add_comm]
  | raw q f hf =>
    obtain ⟨g, hg, e⟩ := capLabel_split l.index_le hf
    have ht := capLabel_homogeneous l.index_le hf
    exact ⟨diagramHom Z X q g, diagramHom Z X (q-2) (capLabel i f), by
      rw [l.map_diagramHom _ _ hg, l.map_diagramHom _ _ ht,
        dot_act (l.up Z) (l.up X) i (ht.cup l.index_le), sub_add_cancel, ←map_add, e]⟩

end CupRealization

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

open OAI.Algebra.ArcAlgebra
set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Skein.Lee

variable {n i : ℕ} {q : ℤ} {f : Raw} {d : Word → Bool}
variable {v w p : Word} {t : Bool}

def saddleLabel (n i : ℕ) (d : Word → Bool) (v : Word) :=
  weightedExtension i d (baseFunction n v v)

lemma saddleLabel_degree (h : LabelReduction n i w v d) :
    Filtered (n+1) w (insertPair i false v) 1 (saddleLabel n i d v) :=
  (Filtered.self.weightedExtension h).swap

lemma saddleLabel_mul {i : ℕ} (hf : Filtered n v w q f) :
    saddleLabel n i d v * cup i f = weightedExtension i d f := by
  unfold saddleLabel
  funext r
  by_cases he : r = cross i d (cut i r)
  · rw [he, Pi.mul_apply, weightedExtension_cross, weightedExtension_cross,
      show cup i f (cross i d (cut i r)) = f (cut i r) from cup_insertPair, mul_assoc]
    rw [←Pi.mul_apply, hf.left_id]
  · simp [weightedExtension_apply, he]

lemma fit_test :
    HasOppositePair i p ↔ color p i = color p (i+1) := by
  constructor
  · rintro ⟨t, r, rfl⟩
    exact color_insertPair
  intro e
  refine ⟨p (i+1), insertPair_exists_iff.mpr ⟨?_, rfl⟩⟩
  unfold color alternate at e
  split_ifs at e
  · omega
  · exact e
  · rw [←e]; simp
  · omega

lemma stripe_none (h : ¬ AdmissibleLabel n v p) : baseFunction n v v p = 0 :=
  by_contra fun ne => h (baseFunction_ne.mp ne).1

lemma saddleLabel_lower (h : LabelReduction n i w v d) :
    saddleLabel n i d v * saddleLabel n i d v = dotLabel (n+1) i w + dotLabel (n+1) (i+1) w := by
  funext r
  simp only [dotLabel, Pi.mul_apply, Pi.add_apply, colorSign]
  by_cases hr : AdmissibleLabel (n+1) w r
  · rw [baseFunction_self hr, mul_one, mul_one]
    by_cases e : color r i = color r (i+1)
    · obtain ⟨s, a, rfl⟩ := fit_test.mpr e
      obtain ⟨ha, eq⟩ := h.admissibleLabel_iff.mp hr
      rw [←e, eq]
      have : insertPair i s a = cross i d a := by rw [color_eq_iff.mp eq]; rfl
      rw [this, saddleLabel, weightedExtension_cross, baseFunction_self ha, mul_one, leeRoot_sq,
          two_mul]
    · have zero : saddleLabel n i d v r = 0 := (saddleLabel_degree h).supp
        (fun hp => e (fit_test.mp (hp.2.inserted h.index_le)))
      rw [zero, zero_mul, sign_of_ne _ _ e, neg_add_cancel]
  · rw [(saddleLabel_degree h).supp (fun hp => hr hp.1), stripe_none hr]
    simp

lemma saddleLabel_upper (hi : i ≤ 2*n) :
    saddleLabel n i d v * saddleLabel n i d v =
      dotLabel (n+1) i (insertPair i false v) +
      cup i ((fun p => Geometry.Skein.Lee.sign (d p)) * baseFunction n v v) := by
  funext r
  rw [Pi.mul_apply, Pi.add_apply, dotLabel, ←cup_base hi, Pi.mul_apply, colorSign, saddleLabel]
  by_cases hr : HasOppositePair i r
  · obtain ⟨s, a, rfl⟩ := hr
    rw [cup_insertPair, cup_insertPair, Pi.mul_apply]
    by_cases e : color (insertPair i s a) i = d a
    · have : insertPair i s a = cross i d a := by rw [color_eq_iff.mp e]; rfl
      rw [e, this, weightedExtension_cross]
      by_cases ha : AdmissibleLabel n v a
      · rw [baseFunction_self ha, mul_one, mul_one, leeRoot_sq, two_mul]
      · rw [stripe_none ha]; simp
    · have : insertPair i s a ≠ cross i d a := by intro eq; rw [eq,color_cross] at e; exact e rfl
      rw [weightedExtension_apply, cut_insertPair, ite_eq_right this, sign_of_ne _ _ e, neg_mul,
          neg_add_cancel, zero_mul]
  · have : r ≠ cross i d (cut i r) := fun eq => hr ⟨_, _, eq⟩
    simp [cup_apply, hr, weightedExtension_apply, this]

variable [HasMultiplicativeFiltration] {C : BasedCompletion (dyckCategory n)}
  {D : BasedCompletion (dyckCategory (n+1))}
variable {x z : C} {y : D} {U : DGFunctor C D}

namespace CupRealization
variable (l : CupRealization U i) (X : MatchingPresentation x) (Y : MatchingPresentation y)

def saddleHom (d : Word → Bool) :=
  diagramHom Y (l.up X) 1 (saddleLabel n i d X.word)

lemma saddleHom_act (Z : MatchingPresentation z)
    (h : LabelReduction n i Y.word X.word d)
    (hf : Filtered n X.word Z.word q f) :
    l.saddleHom X Y d ◆ U.map (diagramHom X Z q f) =
      diagramHom Y (l.up Z) (q+1) (weightedExtension i d f) := by
  rw [saddleHom, l.map_diagramHom _ _ hf,
    diagramHom_pair Y (l.up X) (l.up Z) (saddleLabel_degree h) (hf.cup h.index_le),
    add_comm 1 q, saddleLabel_mul hf]

lemma saddleHom_universal (h : LabelReduction n i Y.word X.word d) :
    Universal U (l.saddleHom X Y d) := by
  apply Universal.of_vertex
  intro a
  let Z := generatorPresentation C a
  obtain ⟨P, useP⟩ := induceDiagramMap Y (l.up Z) X Z (weightedRestriction i d) (-1)
    (fun _ _ hf => (hf.swap.weightedRestriction h).swap)
  have ret (b : hom (C.generator a) x) : P (l.saddleHom X Y d ◆ U.map b) = b := by
    induction b using raw_ind X Z with
    | add => simp [*]
    | raw q f hf =>
      rw [l.saddleHom_act _ _ _ h hf, useP (hf.swap.weightedExtension h).swap,
          weightedRestriction_weightedExtension]
      simp
  refine ⟨fun b c e => by dsimp only at e; rw [←ret b, e, ret], fun r => ⟨P r, ?_⟩⟩
  change l.saddleHom X Y d ◆ U.map (P r) = r
  induction r using raw_ind Y (l.up Z) with
  | add => simp [*]
  | raw q f hf =>
    rw [useP hf, ←sub_eq_add_neg, l.saddleHom_act _ _ _ h (hf.swap.weightedRestriction h).swap,
        hf.swap.weightedExtension_weightedRestriction h]
    simp

include l X Y in
lemma saddleMaps (h : LabelReduction n i Y.word X.word d) :
    Nonempty (SaddleMaps U (dot D i) (dot D (i+1)) x y) := by
  have hg : Filtered _ Y.word (l.up X).word 1 _ := saddleLabel_degree h
  refine ⟨{
    forward := diagramHom Y (l.up X) 1 (saddleLabel n i d X.word)
    reverse := diagramHom (l.up X) Y 1 (saddleLabel n i d X.word)
    deg_forward := diagramHom_homogeneous ..
    deg_reverse := diagramHom_homogeneous ..
    universal := l.saddleHom_universal X Y h
    factorThroughReverse := ?_
    reverse_forward := ?_
    forward_reverse := ?_
  }⟩
  · intro a b
    let Z := generatorPresentation C a
    induction b using raw_ind (l.up Z) Y with
    | add _ _ s t =>
      obtain ⟨u, rfl⟩ := s
      obtain ⟨v, rfl⟩ := t
      exact ⟨u+v, by simp⟩
    | raw q f hf =>
      have hs : Filtered n Z.word X.word (q-1) _ := hf.weightedRestriction h
      refine ⟨diagramHom Z X (q-1) (weightedRestriction i d f), ?_⟩
      rw [l.map_diagramHom _ _ hs, diagramHom_pair (l.up Z) (l.up X) Y (hs.cup h.index_le) hg.swap,
        sub_add_cancel, mul_comm, saddleLabel_mul hs.swap, hf.weightedExtension_weightedRestriction h]
  · refine ⟨diagramHom X X 2 ((fun p => Geometry.Skein.Lee.sign (d p)) *
          baseFunction n X.word X.word), ?_⟩
    have hs : Filtered n X.word X.word 2 _ := Filtered.self.colorProjection h.colorProjection
    rw [diagramHom_pair _ _ _ hg.swap hg, saddleLabel_upper h.index_le, map_add,
        existsDot_matchingPresentation (l.up X),
      l.map_diagramHom _ _ hs]
    rfl
  · rw [diagramHom_pair _ _ _ hg hg.swap, saddleLabel_lower h, map_add,
        existsDot_matchingPresentation Y, existsDot_matchingPresentation Y]
    rfl

end CupRealization

def HasCup (i : ℕ) (v : Word) := ∃ w, v = insertPair i false w

omit [HasMultiplicativeFiltration] in
lemma eq_insertCup_of_hasCup (hi : i ≤ 2*n) {a : Dyck (n+1)} (ha : HasCup i a.val) :
    ∃ b, a = insertCup hi b := by
  obtain ⟨w, e⟩ := ha
  exact ⟨⟨w, (dyckPath_insertPair hi).mp (e ▸ a.mem)⟩, FamilyWord.ext e⟩

lemma no_hasCup (hi : i ≤ 2*n) (Y : MatchingPresentation y) (ha : ¬ HasCup i Y.word) :
    ∃ (b : Dyck n), ∃ d, LabelReduction n i Y.word b.val d := by
  obtain ⟨v, hv, d, h⟩ := dyckPath_labelReduction Y.matching.mem hi (fun w e => ha ⟨w, e⟩)
  exact ⟨⟨v, hv⟩, d, h⟩

lemma CupRealization.cupCriterion (l : CupRealization U i) :
    CupCriterion U (dot D i) (dot D (i+1)) where
  preservesConcentration := l.preservesConcentration
  dots_agree := l.adjacentDots_eq
  dot_sq a := dot_nil (l.up (generatorPresentation C a)) _
  splitHoms a b := l.dotDecomposition (generatorPresentation C a) (generatorPresentation C b)
  generatorCases a := by
    by_cases h : HasCup i a.val
    · obtain ⟨b, rfl⟩ := eq_insertCup_of_hasCup l.index_le h
      exact .inl ⟨b, ⟨(l.onGenerator b).symm⟩⟩
    · obtain ⟨b, d, hk⟩ := no_hasCup l.index_le (generatorPresentation D a) h
      exact .inr ⟨b, l.saddleMaps (generatorPresentation C b) (generatorPresentation D a) hk⟩

structure TwistRealization (K : TwistData C.cat D.cat) (i : ℕ) extends CupRealization K.cup i where
  cap : PreservesConcentration K.cap
  compatibleDot : K.CompatibleDot (dot D i)
  exchangesDots : (dot D i).CommutesUpToHomotopy (dot D (i+1)).neg K.twist ∧
    (dot D (i+1)).CommutesUpToHomotopy (dot D i).neg K.twist

namespace TwistRealization

lemma build (C : BasedCompletion (dyckCategory n)) (D : BasedCompletion (dyckCategory (n+1)))
    (hi : i ≤ 2*n) :
    ∃ K : TwistData C.cat D.cat, Nonempty (TwistRealization K i) := by
  obtain ⟨U, ⟨l⟩⟩ := CupRealization.build C D hi
  obtain ⟨K, rfl, c, p, x⟩ := l.cupCriterion.assemble
  exact ⟨K, ⟨l, c, p, x⟩⟩

variable {K : TwistData C.cat D.cat} (g : TwistRealization K i)
include g

lemma scalarCocyclesTrivial_differential (hc : ScalarCocyclesTrivial C) : ScalarCocyclesTrivial D :=
  ScalarCocyclesTrivial.differential K (insertCup g.index_le) (fun a => (g.onGenerator a).symm) _ _
    g.cupCriterion
    (dot_alive D (by have := g.index_le; omega) (by have := g.index_le; omega)) hc

lemma capShiftedGenerator (Y : MatchingPresentation y) (nh : ¬HasCup i Y.word) :
    ShiftedGenerator (intShift 1) (K.cap y) := by
  obtain ⟨a, d, h⟩ := no_hasCup g.index_le Y nh
  obtain ⟨s⟩ := g.saddleMaps (generatorPresentation C a) Y h
  have w := K.cupAdj.mate_iff.mp s.universal
  have c : ClosedHom (intShift 1) s.forward :=
    ⟨s.deg_forward, (g.preservesConcentration _).closed Y.concentrated _⟩
  obtain ⟨r, _⟩ := w.inv (K.cupAdj.mate_closedHom c)
  exact ⟨a, ⟨r⟩⟩

lemma raisesShiftedGenerator {m : Degree} (s : ShiftedGenerator m x) :
    ShiftedGenerator m (K.cup x) := by
  obtain ⟨a, ⟨r⟩⟩ := s
  exact ⟨_, ⟨((r.map K.cup).trans (g.onGenerator a)).reTag (by abel)⟩⟩

end TwistRealization

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
