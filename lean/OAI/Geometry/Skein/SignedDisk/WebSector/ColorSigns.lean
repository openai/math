import OAI.Geometry.Skein.SignedDisk.WebSector.Coherence

/-!
Color reversal and interchange produce the signs in the two web products.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

section

open Lee.ModFour Lee.ModFour.Orientation
open scoped ColorSimp

variable {a b c d e f : BoundaryDegree}

section
variable {x y : Web a b}

def shadeSign (s : x.BinaryColoring) : ℂˣ :=
  ⟨correctionSign (Decomposition.choose _) s, correctionSign (Decomposition.choose _) s,
      correctionSign_sq .., correctionSign_sq ..⟩

def signRatio (s : x.BinaryColoring) (t : y.BinaryColoring) : ℂˣ := shadeSign s / shadeSign t

theorem shade_step {F : x.Matrix y} {q} (h : IsPolynomialAt q F) (s t) :
    (signRatio s t : ℂ) * F (t.recolor Bool.not) (s.recolor Bool.not) =
      ((imagUnit ^ q : ℂˣ) : ℂ) * F t s := by
  have i := ((isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mp h).2
  rw [Units.val_zpow_eq_zpow_val]
  exact congrArg (fun G : x.Matrix y => G t s) i

theorem exists_nonzero_entry {s : x.BinaryColoring} {t : y.BinaryColoring} (h : SameEnds s t) :
    ∃ (F : x.Matrix y) (q : ℤ), IsPolynomialAt q F ∧ F t s ≠ 0 := by

  let P := Decomposition.choose x.diagram
  let Q := Decomposition.choose y.diagram
  let u := monomial (A := ClosedComponents P Q) (fun _ => false)
  refine ⟨ModFour.ofValues P Q u, _, (isPolynomialAt_iff P Q).mpr ⟨monomial_filtered ..,
        ModFour.quarterTurn_monomial ..⟩, ?_⟩
  let d : CompatiblePair _ _ Bool := ⟨s, t, h.1, h.2⟩
  obtain ⟨p, hp⟩ := ((ClosedColoring.componentCoordinates P Q).equiv Bool).surjective d
  change ClosedColoring.fromComponents P Q p = d at hp
  change ModFour.ofValues P Q u d.target d.source ≠ 0
  erw [← hp, ModFour.quarterTurn_entry]
  refine mul_ne_zero (boundaryFactor_ne_zero _) (Finset.prod_ne_zero_iff.mpr ?_)
  simp [factor]

theorem shadeSign_webIso (e : WebIso x y) (s : x.BinaryColoring) :
    shadeSign (e.colorEquiv s) = shadeSign s := by
  have h := shade_step e.inDegree s (e.colorEquiv s)
  rw [WebIso.mat_entry, WebIso.mat_entry, e.natural, ite_eq_left rfl, ite_eq_left rfl,
    mul_one, mul_one, zpow_zero] at h
  exact (div_eq_one.mp (Units.ext h)).symm

private theorem signRatio_unique {F : x.Matrix y} {q} (h : IsPolynomialAt q F)
    (s : x.BinaryColoring) (t : y.BinaryColoring) (hne : F t s ≠ 0) (A : ℂˣ)
    (goal : (A : ℂ) * F (t.recolor Bool.not) (s.recolor Bool.not) =
      ((imagUnit ^ q : ℂˣ) : ℂ) * F t s) : signRatio s t = A := by
  by_cases z : F (t.recolor Bool.not) (s.recolor Bool.not) = 0
  · rw [z, mul_zero] at goal
    exact (mul_ne_zero (Units.ne_zero _) hne goal.symm).elim
  exact Units.ext (mul_right_cancel₀ z ((shade_step h s t).trans goal.symm))

end

theorem signRatio_stack {x x' : Web a b} {y y' : Web b c}
    (s : (x.stack y).BinaryColoring) (t : (x'.stack y').BinaryColoring)
    (h : SameEnds (WebSector.leftColors s) (WebSector.leftColors t))
      (j : SameEnds (WebSector.rightColors s) (WebSector.rightColors t)) :
    signRatio s t = signRatio (WebSector.leftColors s) (WebSector.leftColors t) *
      signRatio (WebSector.rightColors s) (WebSector.rightColors t) := by
  obtain ⟨F, _, u, i⟩ := exists_nonzero_entry h
  obtain ⟨G, _, v, k⟩ := exists_nonzero_entry j
  apply signRatio_unique (stackMatrix_inDegree u v) _ _ (by rw [stackMatrix_entry]; exact mul_ne_zero i k)
  simp only [Units.val_mul, stackMatrix_entry, leftColors_colorMap, rightColors_colorMap, zpow_add]
  rw [mul_mul_mul_comm, shade_step u, shade_step v, mul_mul_mul_comm]

theorem signRatio_side {x x' : Web a b} {y y' : Web c d} {l : e = a+c} {r : f = b+d}
    (s : (x.side y l r).BinaryColoring) (t : (x'.side y' l r).BinaryColoring)
    (h : SameEnds (lo s) (lo t)) (j : SameEnds (hi s) (hi t)) :
    signRatio s t = signRatio (lo s) (lo t) * signRatio (hi s) (hi t) := by
  obtain ⟨F, _, u, i⟩ := exists_nonzero_entry h
  obtain ⟨G, _, v, k⟩ := exists_nonzero_entry j
  apply signRatio_unique (tensorMatrix_inDegree l r u v) _ _ (by rw [tensorMatrix_entry]; exact mul_ne_zero i k)
  simp only [Units.val_mul, tensorMatrix_entry, lo_colorMap, hi_colorMap, zpow_add]
  rw [mul_mul_mul_comm, shade_step u, shade_step v, mul_mul_mul_comm]

end

open scoped ColorSimp

@[ext] structure ColoredBoundary where
  boundaryDegree : BoundaryDegree
  colors : List Bool
  length_eq : colors.length = boundaryDegree.size

instance : Append ColoredBoundary :=
  ⟨fun l r => ⟨l.boundaryDegree+r.boundaryDegree, l.colors++r.colors, by rw [List.length_append, l.length_eq, r.length_eq]; rfl⟩⟩

instance : Zero ColoredBoundary := ⟨⟨0,[], rfl⟩⟩

theorem coloredBoundary_assoc (u v w : ColoredBoundary) :
    (u++v)++w = u++(v++w) := ColoredBoundary.ext (add_assoc ..) (List.append_assoc ..)

theorem coloredBoundary_right (u : ColoredBoundary) : u++(0 : ColoredBoundary) = u :=
  ColoredBoundary.ext (add_zero ..) (List.append_nil ..)

@[ext] structure SignedColoring where
  source : ColoredBoundary
  target : ColoredBoundary
  sign : ℂˣ
  exists_webColoring : ∃ (x : Web source.boundaryDegree target.boundaryDegree) (s : x.BinaryColoring),
    leftBoundary s = source.colors ∧ rightBoundary s = target.colors ∧ shadeSign s = sign

namespace SignedColoring
variable {a b c d e f : BoundaryDegree} {x : Web a b}

def ofWebColoring (s : x.BinaryColoring) : SignedColoring where
  source := ⟨a, leftBoundary s, leftBoundary_length s⟩
  target := ⟨b, rightBoundary s, rightBoundary_length s⟩
  sign := shadeSign s
  exists_webColoring := ⟨x, s, rfl, rfl, rfl⟩

theorem surj (t : SignedColoring) :
    ∃ (a b : BoundaryDegree) (x : Web a b) (s : x.BinaryColoring), t = ofWebColoring s :=
  let ⟨_, s, l, r, h⟩ := t.exists_webColoring
  ⟨_, _, _, s, SignedColoring.ext (ColoredBoundary.ext rfl l.symm) (ColoredBoundary.ext rfl r.symm)
      h.symm⟩

theorem webIso {y : Web a b} (u : WebIso x y) (s : x.BinaryColoring) :
    ofWebColoring (u.colorEquiv s) = ofWebColoring s :=
  SignedColoring.ext (ColoredBoundary.ext rfl (u.leftBoundary s)) (ColoredBoundary.ext rfl
      (u.rightBoundary s)) (shadeSign_webIso ..)

def Parallel (t u : SignedColoring) := t.source = u.source ∧ t.target = u.target

theorem same (t : SignedColoring) : Parallel t t := ⟨rfl, rfl⟩

def ratio (t u : SignedColoring) := t.sign / u.sign

theorem ratio_self (t : SignedColoring) : ratio t t = 1 := div_self' _

theorem ratio_trans (t u v : SignedColoring) :
    ratio t u * ratio u v = ratio t v := div_mul_div_cancel ..

theorem eq_iff {t u : SignedColoring} :
    t = u ↔ Parallel t u ∧ ratio t u = 1 :=
  ⟨by rintro rfl; exact ⟨same _,ratio_self _⟩,
    fun ⟨⟨l, r⟩, h⟩ => SignedColoring.ext l r (div_eq_one.mp h)⟩

theorem parallel {y : Web a b} {s : x.BinaryColoring} {t : y.BinaryColoring}
    (h : Parallel (ofWebColoring s) (ofWebColoring t)) : SameEnds s t :=
  (WebSector.aligned_iff ..).mpr ⟨congrArg ColoredBoundary.colors h.1,
      congrArg ColoredBoundary.colors h.2⟩

inductive Chain : SignedColoring → SignedColoring → SignedColoring → Prop
| of {a b c : BoundaryDegree} {x : Web a b} {y : Web b c}
    (s : (x.stack y).BinaryColoring) : Chain (ofWebColoring (WebSector.leftColors s)) (ofWebColoring (WebSector.rightColors s)) (ofWebColoring s)

namespace Chain
variable {p q t : SignedColoring}

theorem seam (h : Chain p q t) : p.target = q.source := by
  cases h
  exact ColoredBoundary.ext rfl (WebSector.seam _)

theorem left (h : Chain p q t) : t.source = p.source := by
  cases h
  exact ColoredBoundary.ext rfl (leftBoundary_stack _)

theorem right (h : Chain p q t) : t.target = q.target := by
  cases h
  exact ColoredBoundary.ext rfl (rightBoundary_stack _)

theorem comp {u v r : SignedColoring} (h : Chain p q t) (j : Chain u v r)
    (i : Parallel p u) (k : Parallel q v) :
    ratio t r = ratio p u * ratio q v := by
  obtain @⟨a, b, c, x, y, s⟩ := h
  obtain @⟨a', b', c', x', y', t⟩ := j
  have : a = a' := congrArg ColoredBoundary.boundaryDegree i.1
  have : b = b' := congrArg ColoredBoundary.boundaryDegree i.2
  have : c = c' := congrArg ColoredBoundary.boundaryDegree k.2
  subst a' b' c'
  exact signRatio_stack s t (parallel i) (parallel k)

theorem glueColors {y : Web b c} (s : x.BinaryColoring) (t : y.BinaryColoring) (h) :
    Chain (ofWebColoring s) (ofWebColoring t) (ofWebColoring (WebSector.glueColors s t h)) := by simpa using of (WebSector.glueColors s t h)

theorem ex (h : p.target = q.source) : ∃ t, Chain p q t := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  obtain ⟨b', c, y, t, rfl⟩ := surj q
  have : b = b' := congrArg ColoredBoundary.boundaryDegree h
  subst b'
  exact ⟨_, Chain.glueColors s t (congrArg ColoredBoundary.colors h)⟩

end Chain

def seq (p q : SignedColoring) := if h : p.target = q.source then (Chain.ex h).choose else p
local infixr:60 " ⋆ " => seq

variable {p q r : SignedColoring}

theorem chain (h : p.target = q.source) : Chain p q (p ⋆ q) := by
  rw [seq, dite_eq_left h]
  exact (Chain.ex h).choose_spec

theorem L_seq (h : p.target = q.source) : (p ⋆ q).source = p.source := (chain h).left

theorem R_seq (h : p.target = q.source) : (p ⋆ q).target = q.target := (chain h).right

theorem Chain.seq_eq (h : Chain p q r) : p ⋆ q = r :=
  let j := chain h.seam
  eq_iff.mpr ⟨⟨j.left.trans h.left.symm, j.right.trans h.right.symm⟩, by
    rw [j.comp h (same _) (same _), ratio_self, ratio_self, mul_one]⟩

theorem ratio_seq {p' q'} (h : p.target = q.source) (i : Parallel p p') (j : Parallel q q') :
    ratio (p ⋆ q) (p' ⋆ q') = ratio p p' * ratio q q' :=
  (chain h).comp (chain (i.2.symm.trans (h.trans j.1))) i j

theorem of_stack {y : Web b c} (s : (x.stack y).BinaryColoring) :
    ofWebColoring s = ofWebColoring (WebSector.leftColors s) ⋆ ofWebColoring (WebSector.rightColors s) :=
      (Chain.of s).seq_eq.symm

theorem assoc (h : p.target = q.source) (i : q.target = r.source) :
    (p ⋆ q) ⋆ r = p ⋆ (q ⋆ r) := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  obtain ⟨b', c, y, t, rfl⟩ := surj q
  obtain ⟨c', d, z, u, rfl⟩ := surj r
  have : b = b' := congrArg ColoredBoundary.boundaryDegree h
  have : c = c' := congrArg ColoredBoundary.boundaryDegree i
  subst b' c'
  have e : rightBoundary t = leftBoundary u := congrArg ColoredBoundary.colors i
  have g := (webIso (stackAssoc x y z)
    (glueColors (glueColors s t (congrArg ColoredBoundary.colors h)) u (by simpa))).symm
  simp [of_stack] at g
  set_option backward.isDefEq.respectTransparency false in simpa using g

def unit (v : ColoredBoundary) := ofWebColoring (throughColors _ _ v.length_eq)

theorem L_unit (v : ColoredBoundary) : (SignedColoring.unit v).source = v :=
  ColoredBoundary.ext rfl (leftBoundary_throughColors ..)

theorem R_unit (v : ColoredBoundary) : (SignedColoring.unit v).target = v :=
  ColoredBoundary.ext rfl ((through_RightBoundary _).trans (leftBoundary_throughColors ..))

theorem through_unit (s : (WebSector.through a).BinaryColoring) :
    ofWebColoring s = SignedColoring.unit (ofWebColoring s).source :=
  congrArg ofWebColoring (throughColors_eta s).symm

theorem left (p : SignedColoring) : SignedColoring.unit p.source ⋆ p = p := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  simpa [of_stack] using! webIso (stackLeftUnitor x).symm s

theorem right (p : SignedColoring) : p ⋆ SignedColoring.unit p.target = p := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  simpa [of_stack] using! webIso (stackRightUnitor x).symm s

inductive Pair : SignedColoring → SignedColoring → SignedColoring → Prop
| of {a b c d e f : BoundaryDegree} {x : Web a b} {y : Web c d}
    {l : e = a+c} {r : f = b+d}
    (s : (x.side y l r).BinaryColoring) : Pair (ofWebColoring (lo s)) (ofWebColoring (hi s)) (ofWebColoring s)

namespace Pair

theorem left (h : Pair p q r) : r.source = p.source++q.source := by
  cases h
  exact ColoredBoundary.ext ‹_› (leftBoundary_side _)

theorem right (h : Pair p q r) : r.target = p.target++q.target := by
  cases h
  exact ColoredBoundary.ext ‹_› (rightBoundary_side _)

theorem comp {u v t : SignedColoring} (h : Pair p q r) (j : Pair u v t)
    (i : Parallel p u) (k : Parallel q v) :
    ratio r t = ratio p u * ratio q v := by
  obtain @⟨a, b, c, d, e, f, x, y, l, r, s⟩ := h
  obtain @⟨a', b', c', d', e', f', x', y', l', r', t⟩ := j
  have : a = a' := congrArg ColoredBoundary.boundaryDegree i.1
  have : b = b' := congrArg ColoredBoundary.boundaryDegree i.2
  have : c = c' := congrArg ColoredBoundary.boundaryDegree k.1
  have : d = d' := congrArg ColoredBoundary.boundaryDegree k.2
  subst a' b' c' d' e e' f f'
  exact signRatio_side s t (parallel i) (parallel k)

theorem ex (p q : SignedColoring) : ∃ t, Pair p q t := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  obtain ⟨c, d, y, t, rfl⟩ := surj q
  exact ⟨ofWebColoring (pairColors rfl rfl s t), by simpa using of (pairColors rfl rfl s t)⟩

end Pair

def beside (p q : SignedColoring) : SignedColoring := (Pair.ex p q).choose
local infixr:68 " ‖ₜ " => SignedColoring.beside

theorem pair (p q : SignedColoring) : Pair p q (p ‖ₜ q) := (Pair.ex p q).choose_spec

theorem Pair.beside_eq (h : Pair p q r) : (p ‖ₜ q) = r :=
  let j := SignedColoring.pair p q
  eq_iff.mpr ⟨⟨j.left.trans h.left.symm, j.right.trans h.right.symm⟩, by
    rw [j.comp h (same _) (same _), ratio_self, ratio_self, mul_one]⟩

theorem L_beside (p q) : (p ‖ₜ q).source = p.source++q.source := (SignedColoring.pair p q).left

theorem R_beside (p q) : (p ‖ₜ q).target = p.target++q.target := (SignedColoring.pair p q).right

theorem of_side {y : Web c d} {l : e = a+c} {r : f = b+d}
    (s : (x.side y l r).BinaryColoring) :
    ofWebColoring s = ofWebColoring (lo s) ‖ₜ ofWebColoring (hi s) := (Pair.of s).beside_eq.symm

theorem parallel_beside {p' q'} (i : Parallel p p') (j : Parallel q q') :
    Parallel (p ‖ₜ q) (p' ‖ₜ q') :=
  ⟨by rw [L_beside, L_beside, i.1, j.1], by rw [R_beside, R_beside, i.2, j.2]⟩

theorem ratio_beside {p' q'} (i : Parallel p p') (j : Parallel q q') :
    ratio (p ‖ₜ q) (p' ‖ₜ q') = ratio p p' * ratio q q' :=
  (SignedColoring.pair p q).comp (SignedColoring.pair p' q') i j

theorem beside_assoc (p q r : SignedColoring) : (p ‖ₜ q) ‖ₜ r = p ‖ₜ (q ‖ₜ r) := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  obtain ⟨c, d, y, t, rfl⟩ := surj q
  obtain ⟨e, f, z, u, rfl⟩ := surj r
  have h := webIso (sideAssoc ⟨_, _, rfl, rfl, rfl⟩ ⟨_, _, rfl, rfl, rfl⟩ x y z)
    (pairColors _ _ (pairColors _ _ s t) u)
  simp [of_side] at h
  simpa using h.symm

theorem beside_unit (u v : ColoredBoundary) :
    SignedColoring.unit u ‖ₜ SignedColoring.unit v = SignedColoring.unit (u++v) := by
  have h := webIso (throughY rfl)
    (pairColors rfl rfl (throughColors _ _ u.length_eq) (throughColors _ _ v.length_eq))
  rw [of_side, lo_pairColors, hi_pairColors] at h
  change _ = SignedColoring.unit u ‖ₜ SignedColoring.unit v at h
  rw [← h]
  rw [through_unit, h, L_beside, L_unit, L_unit]

theorem interchange {s} (h : p.target = q.source) (i : r.target = s.source) :
    (p ⋆ q) ‖ₜ (r ⋆ s) = (p ‖ₜ r) ⋆ (q ‖ₜ s) := by
  obtain ⟨_, ⟨t⟩⟩ := Chain.ex h
  obtain ⟨_, ⟨u⟩⟩ := Chain.ex i
  have j := (webIso (WebSector.interchange rfl rfl rfl _ _ _ _) (pairColors rfl rfl t u)).symm
  simp [of_side, of_stack] at j
  simpa using j

theorem seq_below (u) (h : p.target = q.source) :
    (SignedColoring.unit u ‖ₜ (p ⋆ q)) = (SignedColoring.unit u ‖ₜ p) ⋆
      (SignedColoring.unit u ‖ₜ q) := by
  simpa [right_unit] using SignedColoring.interchange (show (SignedColoring.unit u).target =
      (SignedColoring.unit u).source by rw [R_unit, L_unit]) h
where
  right_unit : SignedColoring.unit u ⋆ SignedColoring.unit u = SignedColoring.unit u := by simpa [R_unit] using SignedColoring.right (SignedColoring.unit u)

theorem seq_above (u) (h : p.target = q.source) :
    ((p ⋆ q) ‖ₜ SignedColoring.unit u) = (p ‖ₜ SignedColoring.unit u) ⋆
      (q ‖ₜ SignedColoring.unit u) := by
  simpa [right_unit] using SignedColoring.interchange h (show (SignedColoring.unit u).target =
      (SignedColoring.unit u).source by rw [R_unit, L_unit])
where
  right_unit : SignedColoring.unit u ⋆ SignedColoring.unit u = SignedColoring.unit u := by simpa [R_unit] using SignedColoring.right (SignedColoring.unit u)

theorem one_first (p q : SignedColoring) :
    (p ‖ₜ SignedColoring.unit q.source) ⋆ (SignedColoring.unit p.target ‖ₜ q) = p ‖ₜ q := by
  rw [← SignedColoring.interchange (L_unit _).symm (R_unit _), SignedColoring.right,
      SignedColoring.left]

end SignedColoring

end

end OAI.Geometry.Skein.SignedDisk.WebSector
