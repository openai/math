import OAI.Geometry.Skein.SignedDisk.WebSector.ColorSigns

/-!
The alternating sum of boundary directions determines the admissible orientations and their phases.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

section

def isEven (h : ℤ) : Bool := decide (h%2 = 0)

def changeShade (h : ℤ) : Bool → Bool := checkerboardColor (isEven h)

theorem changeShade_one : changeShade 1 = Bool.not := rfl

theorem changeShade_invol (h : ℤ) (b) : changeShade h (changeShade h b) = b :=
  checkerboardColor_involutive ..

theorem even_add (h k : ℤ) :
    isEven (h+k) = changeShade h (isEven k) := by
  unfold changeShade isEven checkerboardColor
  split <;> rw [Bool.eq_iff_iff] <;> simp_all <;> omega

theorem changeShade_add (h k : ℤ) :
    changeShade (h+k) = changeShade h ∘ changeShade k := by
  unfold changeShade
  rw [even_add]
  unfold changeShade
  funext b
  cases isEven h <;> cases isEven k <;> cases b <;> rfl

def direction (b : Bool) : ℤ := if b then 1 else -1

def signedColor (b : Bool) : SignedCount := .ofAdd (direction b)

def totalDirection (h : ℤ) (w : List Bool) :=
  (alternatingProd (isEven h) (w.map signedColor)).toAdd

theorem totalDirection_zero (w) : totalDirection 0 w =
    (alternatingProd true (w.map signedColor)).toAdd := rfl

theorem totalDirection_nil (h : ℤ) : totalDirection h [] = 0 := rfl

theorem even_succ (h) : isEven (h+1) = !(isEven h) := by
  rw [add_comm, even_add, changeShade_one]

theorem totalDirection_cons (h b w) :
    totalDirection h (b::w) = direction (changeShade h b) + totalDirection (h+1) w := by
  unfold totalDirection changeShade
  rw [even_succ, List.map_cons, alternatingProd]
  cases isEven h <;> cases b <;> rfl

theorem totalDirection_map (h k w) :
    totalDirection h (w.map (changeShade k)) = totalDirection (h+k) w := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, totalDirection_cons, ih, totalDirection_cons, changeShade_add,
        Function.comp_apply, add_right_comm]

theorem totalDirection_cancel (h w) :
    totalDirection h (w.map (changeShade h)) = totalDirection 0 w := by
  rw [totalDirection_map]
  unfold totalDirection
  rw [show isEven (h+h) = isEven 0 by simp [isEven]; omega]

theorem totalDirection_parity (h w) :
    (w.length : ℤ)%2 = totalDirection h w%2 := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, totalDirection_cons]
    specialize ih (h+1)
    unfold direction
    split <;> omega

theorem totalDirection_append (h u v) :
    totalDirection h (u++v) = totalDirection h u + totalDirection (h + totalDirection h u) v := by
  have i : (if (u.map signedColor).length%2 = 0 then isEven h else !(isEven h)) =
      isEven (h+totalDirection h u) := by
    have := totalDirection_parity h u
    split <;> rw [Bool.eq_iff_iff] <;> simp [isEven] <;> simp only [List.length_map] at * <;> omega
  conv_lhs =>
    rw [totalDirection, List.map_append, alternatingProd_append, i]
  rfl

theorem totalDirection_leftBoundary {m n : ℕ} {M : Diagram.Resolution m n} (h : ℤ) (s : M.State) :
    totalDirection h (leftBoundary s) = totalDirection h (rightBoundary s) :=
  congrArg Multiplicative.toAdd ((preservesAlternation_tally s).any ..)

theorem totalDirection_ofFn (n : ℕ) (x : Orientations n) :
    totalDirection 0 (List.ofFn x) = ∑ i, direction (orient n x i) := by
  rw [totalDirection_zero, List.map_ofFn, alternatingProd_ofFn, List.prod_ofFn, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if checkerboard i then signedColor (x i) else (signedColor (x i))⁻¹).toAdd =
    direction (checkerboardColor (checkerboard i) (x i))
  cases checkerboard i <;> cases x i <;> rfl

theorem totalDirection_degreeOfBoundary (A : OrientedBoundary) :
    totalDirection 0 (List.ofFn (orient A.n A.directions)) = (degreeOfBoundary A).charge := by
  rw [totalDirection_ofFn, orient_involutive]
  change _ = charge (SignedDisk.boundaryList A)
  rw [charge, SignedDisk.boundaryList, List.map_ofFn, List.sum_ofFn]
  rfl

def Consistent {a b : BoundaryDegree} {x : Web a b} (s : x.BinaryColoring) : Prop :=
  totalDirection 0 (leftBoundary s) = a.charge

theorem consistent_degreeOfBoundary (A : OrientedBoundary) {b} {x : Web (degreeOfBoundary A) b}
    {s : x.BinaryColoring}
    (h : leftBoundary s = List.ofFn (orient A.n A.directions)) : Consistent s := by
  rw [Consistent, h]
  exact totalDirection_degreeOfBoundary A

def coloredBoundary (h : ℤ) (w : List Bool) : ColoredBoundary where
  boundaryDegree := ⟨w.length, totalDirection h w, totalDirection_parity h w⟩
  colors := w
  length_eq := rfl

def Live (h : ℤ) (u : ColoredBoundary) : Prop := totalDirection h u.colors = u.boundaryDegree.charge

theorem live_coloredBoundary (h w) : Live h (coloredBoundary h w) := rfl

theorem Live.coloredBoundary_eq {h u} (l : Live h u) : coloredBoundary h u.colors = u :=
  ColoredBoundary.ext (BoundaryDegree.ext u.length_eq l) rfl

theorem Live.ext {h u v} (l : Live h u) (r : Live h v) (e : u.colors = v.colors) : u = v :=
  l.coloredBoundary_eq.symm.trans (by rw [e, r.coloredBoundary_eq])

theorem Live.append {h u v} (l : Live h u) (r : Live (h+u.boundaryDegree.charge) v) :
    Live h (u++v) := by
  change totalDirection h (u.colors++v.colors) = _
  rw [totalDirection_append, l, r]
  rfl

theorem coloredBoundary_append (h u v) :
    coloredBoundary h (u++v) = coloredBoundary h u ++ coloredBoundary (h+totalDirection h u) v :=
  Live.ext (live_coloredBoundary ..) ((live_coloredBoundary ..).append (live_coloredBoundary ..))
    rfl

theorem coloredBoundary_nil (h) : coloredBoundary h [] = 0 := rfl

theorem SignedColoring.height (p : SignedColoring) :
    p.source.boundaryDegree.charge = p.target.boundaryDegree.charge := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  exact x.balanced

theorem SignedColoring.live (p : SignedColoring) (h) : Live h p.source ↔ Live h p.target := by
  obtain ⟨a, b, x, s, rfl⟩ := surj p
  change totalDirection h (leftBoundary s) = a.charge ↔ totalDirection h (rightBoundary s) =
    b.charge
  rw [totalDirection_leftBoundary, x.balanced]

end

section

section
variable {A : Type} (a : A) (up down : ℤ → A → A)

/-- Start at zero and walk away. -/
def intRec : ℤ → A
| .ofNat n => Nat.rec a (fun i => up i) n
| .negSucc n => Nat.rec a (fun i => down (Int.negSucc i)) (n+1)

theorem intRec_step (k : ℤ) :
    intRec a up down (k+1) = up k (intRec a up down k) ∨
      intRec a up down k = down k (intRec a up down (k+1)) := by
  cases k with
  | ofNat n =>
    left
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) from (Int.natCast_succ _).symm]
    rfl
  | negSucc n =>
    right
    cases n with
    | zero => rfl
    | succ m =>
      rw [show Int.negSucc (m+1) + 1 = Int.negSucc m by omega]
      rfl

end

namespace SignedColoring
local infixr:60 " ⋆ " => seq
local infixr:68 " ‖ₜ " => SignedColoring.beside

def Connected (u v : ColoredBoundary) := ∃ p : SignedColoring, p.source = u ∧ p.target = v

theorem idle (v) : Connected v v := ⟨_, L_unit v, R_unit v⟩

private def two (b : Bool) : ColoredBoundary := ⟨⟨2, 0, rfl⟩,[b, b], rfl⟩

private theorem cap (b : Bool) : Connected (two b) 0 := by
  have k : BoundaryConstraint [(), ()] [] :=
    ⟨by intro f; simp [alternatingProd], by intro p _; simp [weightSum, two_mul]⟩
  obtain ⟨x, s, _, l, r, _⟩ := k.web (a := (two b).boundaryDegree) (b := 0)
    (by intro f; simp [alternatingProd]) rfl rfl rfl 1
  refine ⟨ofWebColoring (s.recolor (fun _ => b)), ColoredBoundary.ext rfl ?_,
      ColoredBoundary.ext rfl ?_⟩
  · change leftBoundary _ = [b, b]
    rw [leftBoundary_colorMap, l]; rfl
  · change rightBoundary _ = []
    rw [rightBoundary_colorMap, r]; rfl

private theorem cup (u : ColoredBoundary) (b : Bool) :
    Connected (u++two b) u :=
  let ⟨p, l, r⟩ := cap b
  ⟨SignedColoring.unit u ‖ₜ
      p, by rw [L_beside, L_unit, l], by rw [R_beside, R_unit, r, coloredBoundary_right]⟩

def plusFoot (h) := coloredBoundary h [isEven h]

def minusFoot (h) := coloredBoundary (h+1) [isEven h]

theorem totalDirection_plus (h) : totalDirection h [isEven h] = 1 := by
  rw [totalDirection_cons, totalDirection_nil]
  unfold changeShade
  cases isEven h <;> rfl

theorem totalDirection_minus (h) : totalDirection (h+1) [isEven h] = -1 := by
  rw [totalDirection_cons, totalDirection_nil, changeShade, even_succ]
  cases isEven h <;> rfl

def canonicalBoundary : ℤ → ColoredBoundary :=
  intRec 0 (fun h v => v ++ plusFoot h) (fun h v => v ++ minusFoot h)

private theorem adjacent (h) :
    Connected (canonicalBoundary h ++ plusFoot h) (canonicalBoundary (h+1)) ∧
    Connected (canonicalBoundary (h+1) ++ minusFoot h) (canonicalBoundary h) := by
  have hp : (plusFoot h).boundaryDegree.charge = 1 := totalDirection_plus h
  have hm : (minusFoot h).boundaryDegree.charge = -1 := totalDirection_minus h
  have :
      canonicalBoundary (h+1) = canonicalBoundary h ++ plusFoot h ∨ canonicalBoundary h =
        canonicalBoundary (h+1) ++ minusFoot h :=
    intRec_step ..
  rcases this with i|i
  · rw [i]
    have : plusFoot h ++ minusFoot h = two (isEven h) :=
      ColoredBoundary.ext (BoundaryDegree.ext rfl (show (plusFoot h).boundaryDegree.charge+(minusFoot h).boundaryDegree.charge = 0 by omega)) rfl
    exact ⟨idle _, by rw [coloredBoundary_assoc, this]; exact cup ..⟩
  · rw [i]
    have : minusFoot h ++ plusFoot h = two (isEven h) :=
      ColoredBoundary.ext (BoundaryDegree.ext rfl (show (minusFoot h).boundaryDegree.charge+(plusFoot h).boundaryDegree.charge = 0 by omega)) rfl
    exact ⟨by rw [coloredBoundary_assoc, this]; exact cup .., idle _⟩

private theorem existsStep (h b) :
    Connected (canonicalBoundary h ++ coloredBoundary h [b]) (canonicalBoundary
        (h+totalDirection h [b])) := by
  by_cases i : b = isEven h
  · rw [i, totalDirection_plus]
    exact (adjacent h).1
  · obtain ⟨k, rfl⟩ : ∃ k, h = k+1 := ⟨h-1, by omega⟩
    rw [even_succ] at i
    have e : b = isEven k := by cases b <;> simpa using i
    rw [e, totalDirection_minus, show k+1+-1 = k by omega]
    exact (adjacent k).2

private def oneStep (h b) := (existsStep h b).choose

private theorem oneStep_left (h b) :
    (oneStep h b).source = canonicalBoundary h ++ coloredBoundary h [b] :=
      (existsStep h b).choose_spec.1

private theorem oneStep_right (h b) :
    (oneStep h b).target = canonicalBoundary (h+totalDirection h [b]) :=
      (existsStep h b).choose_spec.2

def normalizeWord : ℤ → List Bool → SignedColoring
| h, [] => SignedColoring.unit (canonicalBoundary h)
| h, b :: w =>
  (oneStep h b ‖ₜ SignedColoring.unit (coloredBoundary (h+totalDirection h [b]) w)) ⋆ normalizeWord (h+totalDirection h [b]) w

private theorem normalizeWord_ends (h w) :
    (normalizeWord h w).source = canonicalBoundary h ++ coloredBoundary h w ∧
    (normalizeWord h w).target = canonicalBoundary (h+totalDirection h w) := by
  induction w generalizing h with
  | nil =>
    rw [normalizeWord, coloredBoundary_nil, coloredBoundary_right, totalDirection_nil, add_zero]
    exact ⟨L_unit _, R_unit _⟩
  | cons b w ih =>
    specialize ih (h+totalDirection h [b])
    have e :
        (oneStep h b ‖ₜ SignedColoring.unit (coloredBoundary (h+totalDirection h [b]) w)).target =
          (normalizeWord (h+totalDirection h [b]) w).source := by
      rw [R_beside, oneStep_right, R_unit, ih.1]
    rw [normalizeWord, L_seq e, L_beside, oneStep_left, L_unit, R_seq e, ih.2]
    constructor
    · rw [coloredBoundary_assoc, ← coloredBoundary_append]
      rfl
    · rw [add_assoc, ← totalDirection_append]
      rfl

private theorem normalizeWord_append (h u v) :
    normalizeWord h (u++v) =
      (normalizeWord h u ‖ₜ SignedColoring.unit (coloredBoundary (h+totalDirection h u) v)) ⋆
        normalizeWord (h+totalDirection h u) v := by
  induction u generalizing h with
  | nil =>
    rw [List.nil_append, totalDirection_nil, add_zero, normalizeWord, beside_unit,
      ← (normalizeWord_ends h v).1, SignedColoring.left]
  | cons b u ih =>
    have e :
        (oneStep h b ‖ₜ SignedColoring.unit (coloredBoundary (h+totalDirection h [b]) u)).target =
          (normalizeWord (h+totalDirection h [b]) u).source := by
      rw [R_beside, oneStep_right, R_unit, (normalizeWord_ends ..).1]
    have f :
        h+totalDirection h (b::u) = h+totalDirection h [b]+totalDirection
          (h+totalDirection h [b]) u := by
      rw [add_assoc, ← totalDirection_append]; rfl
    rw [List.cons_append, normalizeWord, ih, normalizeWord, f, seq_above _ e, assoc,
        beside_assoc, beside_unit, coloredBoundary_append]
    · rw [R_beside, L_beside, R_unit, L_unit, e]
    · rw [R_beside, (normalizeWord_ends ..).2, R_unit, (normalizeWord_ends ..).1]

def normalizeBoundary (h : ℤ) (u : ColoredBoundary) := normalizeWord h u.colors

variable {h : ℤ} {u v : ColoredBoundary}

theorem l_normalizeBoundary (i : Live h u) :
    (normalizeBoundary h u).source = canonicalBoundary h ++ u := by
  rw [normalizeBoundary, (normalizeWord_ends ..).1, i.coloredBoundary_eq]

theorem r_normalizeBoundary (i : Live h u) :
    (normalizeBoundary h u).target = canonicalBoundary (h+u.boundaryDegree.charge) := by
  rw [normalizeBoundary, (normalizeWord_ends ..).2, i]

theorem normalizeBoundary_append (i : Live h u) (j : Live (h+u.boundaryDegree.charge) v) :
    normalizeBoundary h (u++v) =
      (normalizeBoundary h u ‖ₜ SignedColoring.unit v) ⋆ normalizeBoundary
        (h+u.boundaryDegree.charge) v := by
  change normalizeWord _ (u.colors++v.colors) = _
  rw [normalizeWord_append, i, j.coloredBoundary_eq]
  rfl

end SignedColoring
end

section

namespace SignedColoring
local infixr:60 " ⋆ " => seq
local infixr:68 " ‖ₜ " => SignedColoring.beside

def normalizeTarget (h : ℤ) (p : SignedColoring) : SignedColoring :=
  (SignedColoring.unit (canonicalBoundary h) ‖ₜ p) ⋆ normalizeBoundary h p.target

def shadeRatio (h : ℤ) (p : SignedColoring) : ℂˣ :=
  ratio (normalizeBoundary h p.source) (normalizeTarget h p)

variable {h : ℤ} {u : ColoredBoundary} {p q : SignedColoring}

private theorem seam_normalizeTarget (i : Live h p.source) :
    (SignedColoring.unit (canonicalBoundary h) ‖ₜ p).target =
      (normalizeBoundary h p.target).source := by
  rw [R_beside, R_unit, l_normalizeBoundary ((p.live h).mp i)]

private theorem parallel_normalizeTarget (i : Live h p.source) :
    Parallel (normalizeBoundary h p.source) (normalizeTarget h p) := by
  constructor
  · rw [normalizeTarget, L_seq (seam_normalizeTarget i), l_normalizeBoundary i, L_beside, L_unit]
  · rw [normalizeTarget, R_seq (seam_normalizeTarget i), r_normalizeBoundary i,
        r_normalizeBoundary ((p.live h).mp i), p.height]

theorem shadeRatio_unit (i : Live h u) : shadeRatio h (SignedColoring.unit u) = 1 := by
  rw [shadeRatio, L_unit, normalizeTarget, R_unit, beside_unit, ← l_normalizeBoundary i,
      SignedColoring.left, ratio_self]

theorem shadeRatio_ratio (i : Live h p.source) (e : Parallel p q) :
    shadeRatio h q / shadeRatio h p = ratio p q := by
  have t : ratio (normalizeTarget h p) (normalizeTarget h q) = ratio p q := by

    rw [normalizeTarget, normalizeTarget, ← e.2, ratio_seq (seam_normalizeTarget i)
        (parallel_beside (same _) e) (same _),
      ratio_beside (same _) e, ratio_self, ratio_self, one_mul, mul_one]
  rw [div_eq_iff_eq_mul, shadeRatio, shadeRatio, ← e.1, mul_comm, ← t, ratio_trans]

theorem shadeRatio_seq (i : Live h p.source) (e : p.target = q.source) :
    shadeRatio h (p ⋆ q) = shadeRatio h p * shadeRatio h q := by
  have j : Live h q.source := e ▸ (p.live h).mp i
  have t :
      normalizeTarget h (p ⋆ q) = (SignedColoring.unit (canonicalBoundary h) ‖ₜ p) ⋆ normalizeTarget
        h q := by
    rw [normalizeTarget, seq_below _ e, R_seq e, assoc _ (seam_normalizeTarget j)]
    · rfl
    · rw [R_beside, L_beside, e, R_unit, L_unit]
  have m : ratio (normalizeTarget h p) (normalizeTarget h (p ⋆ q)) = shadeRatio h q := by
    have k := seam_normalizeTarget i
    rw [e] at k
    rw [t, normalizeTarget, e, ratio_seq k (same _) (parallel_normalizeTarget j), ratio_self,
        one_mul]
    rfl
  rw [shadeRatio, L_seq e, shadeRatio, ← m, ratio_trans]

theorem normalizeTarget_beside (i : Live h p.source)
    (j : Live (h+p.source.boundaryDegree.charge) q.source) :
    normalizeTarget h (p ‖ₜ q) = (normalizeTarget h p ‖ₜ SignedColoring.unit q.source) ⋆
      normalizeTarget (h+p.source.boundaryDegree.charge) q := by
  let k := h+p.source.boundaryDegree.charge
  have i' := (p.live h).mp i
  have j' : Live (h+p.target.boundaryDegree.charge) q.target := by rw [← p.height]; exact (q.live k).mp j
  have t :
      normalizeTarget h (p ‖ₜ q) = (normalizeTarget h p ‖ₜ q) ⋆ normalizeBoundary k q.target := by
    rw [normalizeTarget, R_beside, normalizeBoundary_append i' j',
      ← beside_assoc, ← assoc, ← SignedColoring.interchange (seam_normalizeTarget i) (L_unit _).symm, SignedColoring.right, ← p.height]
    · rfl
    · rw [R_beside, L_beside, seam_normalizeTarget i, L_unit]
    · rw [R_beside, r_normalizeBoundary i', l_normalizeBoundary j', R_unit]
  have endp : (normalizeTarget h p).target = canonicalBoundary k :=
    (parallel_normalizeTarget i).2.symm.trans (r_normalizeBoundary i)
  rw [t, ← one_first (normalizeTarget h p), endp, assoc _ (seam_normalizeTarget j)]
  · rfl
  · rw [R_beside, L_beside, endp, L_unit, R_unit]

theorem shadeRatio_beside (i : Live h p.source) (j : Live (h+p.source.boundaryDegree.charge)
      q.source) :
    shadeRatio h (p ‖ₜ q) = shadeRatio h p * shadeRatio (h+p.source.boundaryDegree.charge) q := by
  rw [shadeRatio, L_beside, normalizeBoundary_append i j, normalizeTarget_beside i j,
    ratio_seq _ (parallel_beside (parallel_normalizeTarget i) (same _)) (parallel_normalizeTarget j),
    ratio_beside (parallel_normalizeTarget i) (same _), ratio_self, mul_one]
  · rfl
  · rw [R_beside, r_normalizeBoundary i, l_normalizeBoundary j, R_unit]

end SignedColoring
end

private theorem constant_step {α : Type} (f : ℤ → α) (h : ∀ n, f (n+1) = f n)
    (k : ℤ) : f k = f 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h _).trans ih
  | pred n ih => rw [← h,sub_add_cancel,ih]

namespace PhaseProfile

def ratio (t : PhaseProfile) (h : ℤ) := t.atHeight (h+1) / t.atHeight h

theorem ratio_one (h) : (1 : PhaseProfile).ratio h = 1 := div_self' _

theorem ratio_mul (s t : PhaseProfile) (h) :
    (s*t).ratio h = s.ratio h * t.ratio h := mul_div_mul_comm ..

theorem ratio_lift (t : PhaseProfile) (k h) :
    (t.shiftBy k).ratio h = t.ratio (h+k) := by
  rw [ratio, lift_at, lift_at, ratio, ← add_assoc, add_comm h k]
  simp

def ofRatios (f : ℤ → ℂˣ) : PhaseProfile where
  atHeight := intRec 1 (fun h x => f h * x) (fun h x => x / f h)
  zero := rfl

theorem ratio_ofRatios (f : ℤ → ℂˣ) (h) : (ofRatios f).ratio h = f h := by
  have : (ofRatios f).atHeight (h+1) = f h * (ofRatios f).atHeight h ∨
    (ofRatios f).atHeight h = (ofRatios f).atHeight (h+1) / f h :=
      intRec_step 1 (fun h x => f h * x) (fun h x => x / f h) h
  rcases this with i|i <;> rw [ratio,i] <;> simp

theorem ratio_ext {s t : PhaseProfile} (i : ∀ h, s.ratio h = t.ratio h) : s = t := by
  apply PhaseProfile.ext
  funext h
  apply div_eq_one.mp
  have e (k) : s.atHeight (k+1) / t.atHeight (k+1) = s.atHeight k / t.atHeight k := by
    apply div_eq_one.mp
    rw [div_div_div_comm, ← ratio, ← ratio, i, div_self']
  rw [constant_step (fun h => s.atHeight h / t.atHeight h) e h, s.zero, t.zero, div_self']

end PhaseProfile

theorem phaseFactor_step (s t : PhaseProfile) (q h : ℤ) :
    phaseFactor s t q (h+1) =
      phaseFactor s t q h * (t.ratio h / s.ratio h / imagUnit^q) := by
  rw [← div_eq_iff_eq_mul', phaseFactor, phaseFactor, mul_div_mul_comm, div_eq_mul_inv, ← zpow_sub,
    show -q*(h+1)- -q*h = -q by ring,zpow_neg,
    div_div_div_comm, ← PhaseProfile.ratio, ← PhaseProfile.ratio, mul_comm, ← div_eq_mul_inv]

open scoped ColorSimp
variable {a b c d e f : BoundaryDegree} {x : Web a b}

def toggle (h : ℤ) (s : x.BinaryColoring) := s.recolor (changeShade h)

theorem toggle_zero (s : x.BinaryColoring) : toggle 0 s = s := rfl

theorem toggle_add (h k) (s : x.BinaryColoring) :
    toggle h (toggle k s) = toggle (h+k) s := by
  unfold toggle
  rw [changeShade_add]
  rfl

theorem toggle_invol (h) (s : x.BinaryColoring) : toggle h (toggle h s) = s := by
  ext <;> apply changeShade_invol

open SignedColoring

theorem live_toggle {s : x.BinaryColoring} (i : Consistent s) (h) :
    Live h (ofWebColoring (toggle h s)).source := by
  change totalDirection h (leftBoundary (toggle h s)) = a.charge
  rw [toggle, leftBoundary_colorMap, totalDirection_cancel]
  exact i

def orientationProfile (s : x.BinaryColoring) :=
  PhaseProfile.ofRatios (fun h => shadeRatio h (ofWebColoring (toggle h s)))

theorem orientationProfile_step (s : x.BinaryColoring) (h) :
    (orientationProfile s).ratio h = shadeRatio h (ofWebColoring (toggle h s)) :=
      PhaseProfile.ratio_ofRatios ..

def Oriented (s : x.BinaryColoring) : Prop := Consistent s ∧ x.phaseProfile = orientationProfile s

theorem WebIso.orientationProfile_eq {y : Web a b} (u : WebIso x y) (s : x.BinaryColoring) :
    orientationProfile (u.colorEquiv s) = orientationProfile s := by
  apply PhaseProfile.ratio_ext
  intro h
  rw [orientationProfile_step, orientationProfile_step, toggle, ← u.natural, SignedColoring.webIso]
  rfl

theorem WebIso.phaseProfile_eq {y : Web a b} (u : WebIso x y)
    {s : x.BinaryColoring} (i : Oriented s) (j : Oriented (u.colorEquiv s)) : x.phaseProfile =
      y.phaseProfile := by
  rw [i.2, j.2, u.orientationProfile_eq]

def Web.changePhase (x : Web a b) (t : PhaseProfile) := {x with phaseProfile := t}

def changePhaseIso (x : Web a b) (t : PhaseProfile) : WebIso x (x.changePhase t) :=
  ⟨.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem orientationProfile_through {s : (WebSector.through a).BinaryColoring} (i : Consistent s) :
    orientationProfile s = 1 := by
  apply PhaseProfile.ratio_ext
  intro h
  rw [orientationProfile_step, through_unit, shadeRatio_unit (live_toggle i h),
      PhaseProfile.ratio_one]

theorem oriented_through {s : (WebSector.through a).BinaryColoring} (i : Consistent s) :
    Oriented s := ⟨i, (orientationProfile_through i).symm⟩

section
variable {y : Web b c}

theorem consistent_leftColors (s : (x.stack y).BinaryColoring) :
    Consistent (WebSector.leftColors s) ↔ Consistent s := by rw [Consistent,Consistent,leftBoundary_stack s]

theorem orientationProfile_stack {s : (x.stack y).BinaryColoring} (i : Consistent s) :
    orientationProfile s = orientationProfile (WebSector.leftColors s) * orientationProfile
      (WebSector.rightColors s) := by
  apply PhaseProfile.ratio_ext
  intro h
  have i := live_toggle ((consistent_leftColors s).mpr i) h
  rw [orientationProfile_step, of_stack, PhaseProfile.ratio_mul, orientationProfile_step,
      orientationProfile_step]
  have j := (SignedColoring.Chain.of (toggle h s)).seam
  unfold toggle at *
  rw [leftColors_colorMap, rightColors_colorMap] at *
  exact shadeRatio_seq i j

theorem oriented_stack {s : (x.stack y).BinaryColoring}
    (l : Oriented (WebSector.leftColors s)) (r : Oriented (WebSector.rightColors s)) : Oriented s :=
  let i := (consistent_leftColors s).mp l.1
  ⟨i, by rw [orientationProfile_stack i, phaseProfile_stack, l.2, r.2]⟩

end

section

variable {y : Web c d} {l : e = a+c} {r : f = b+d}

theorem consistent_side {s : (x.side y l r).BinaryColoring}
    (i : Consistent (lo s)) (j : Consistent (toggle a.charge (hi s))) :
    Consistent s := by
  rw [Consistent, toggle, leftBoundary_colorMap, totalDirection_map, zero_add] at j
  rw [Consistent, leftBoundary_side, totalDirection_append, i, zero_add, j]
  exact congrArg BoundaryDegree.charge l.symm

private theorem toggle_hi (s : (x.side y l r).BinaryColoring) (h) :
    toggle (h+a.charge) (toggle a.charge (hi s)) = hi (toggle h s) := by
  rw [← toggle_add, toggle_invol]
  simp [toggle]

theorem orientationProfile_side {s : (x.side y l r).BinaryColoring}
    (i : Consistent (lo s)) (j : Consistent (toggle a.charge (hi s))) :
    orientationProfile s =
      orientationProfile (lo s) * (orientationProfile (toggle a.charge (hi s))).shiftBy
        a.charge := by
  apply PhaseProfile.ratio_ext
  intro h
  have k := live_toggle j (h+a.charge)
  rw [toggle_hi] at k
  have e : lo (toggle h s) = toggle h (lo s) := lo_colorMap ..
  rw [orientationProfile_step, of_side, e, PhaseProfile.ratio_mul, PhaseProfile.ratio_lift,
      orientationProfile_step, orientationProfile_step,
    toggle_hi]
  exact shadeRatio_beside (live_toggle i h) k

theorem oriented_side {s : (x.side y l r).BinaryColoring}
    (i : Oriented (lo s)) (j : Oriented (toggle a.charge (hi s))) :
    Oriented s :=
  ⟨consistent_side i.1 j.1, by rw [orientationProfile_side i.1 j.1, phaseProfile_side, i.2, j.2]⟩

end

variable {y : Web a b} {s : x.BinaryColoring} {t : y.BinaryColoring}
    {q : ℤ} {F : x.Matrix y}

theorem Oriented.ratio_step (i : Oriented s) (j : Oriented t) {h}
    (u : SameEnds (toggle h s) (toggle h t)) :
    y.phaseProfile.ratio h / x.phaseProfile.ratio h =
      signRatio (toggle h s) (toggle h t) := by
  rw [i.2, j.2, orientationProfile_step, orientationProfile_step]
  obtain ⟨l, r⟩ := (WebSector.aligned_iff ..).mp u
  exact shadeRatio_ratio (live_toggle i.1 h) ⟨ColoredBoundary.ext rfl l, ColoredBoundary.ext rfl r⟩

theorem Oriented.evalAt (i : Oriented s) (j : Oriented t)
    (w : IsPolynomialAt q F) (h : ℤ) :
    WebSector.evalAt h q F (toggle h t) (toggle h s) = F t s := by
  refine (constant_step
    (fun h => WebSector.evalAt h q F (toggle h t) (toggle h s)) ?_ h).trans ?_
  · intro k
    let s' := toggle k s
    let t' := toggle k t
    have p := shade_step w s' t'
    rw [WebSector.evalAt, WebSector.evalAt, phaseFactor_step, Units.val_mul, mul_assoc]
    congr 1
    rw [add_comm k 1, ← toggle_add, ← toggle_add]
    change _ * F (t'.recolor Bool.not) (s'.recolor Bool.not) = F t' s'
    by_cases u : SameEnds s' t'
    · rw [Oriented.ratio_step i j u, Units.val_div_eq_div_val, div_mul_eq_mul_div]
      rw [p, mul_div_cancel_left₀ _ (Units.ne_zero _)]
    · rw [w.1 _ _ u, mul_zero] at p
      rw [w.1 _ _ u, (mul_eq_zero.mp p).resolve_left (Units.ne_zero _), mul_zero]
  · rw [toggle_zero, toggle_zero, evalAt_zero]

end

end OAI.Geometry.Skein.SignedDisk.WebSector
