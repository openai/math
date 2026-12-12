import OAI.Algebra.Graded.KoszulDuality.PathSplitting

/-!
Relations between cups and caps in a Temperley–Lieb action give a dimension bound in terms of the
span of cups.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

/-- Sites are zero-based. -/
structure TemperleyLiebAction (s : ℕ) (G : ℕ → BasedComplex) where
  cupMap : ∀ n, ℕ → (G n).H →ₗ[ℂ] (G (n+1)).H
  capMap : ∀ n, ℕ → (G (n+1)).H →ₗ[ℂ] (G n).H
  cupMap_gr : ∀ {n i w}, s ≤ i → i ≤ 2*n → ∀ {x}, Morita.Homogeneous w x → Morita.Homogeneous w (cupMap n i x)
  capMap_gr : ∀ {n i w}, s ≤ i → i ≤ 2*n → ∀ {x}, Morita.Homogeneous w x → Morita.Homogeneous w (capMap n i x)
  loop : ∀ n i, s ≤ i → i ≤ 2*n → ∀ x, capMap n i (cupMap n i x) = x+x
  left : ∀ n i, s ≤ i → i < 2*n → ∀ x, capMap n i (cupMap n (i+1) x) = x
  right : ∀ n i, s ≤ i → i < 2*n → ∀ x, capMap n (i+1) (cupMap n i x) = x
  pair : ∀ n i j, s ≤ i → i ≤ j → j ≤ 2*n → ∀ x,
    cupMap (n+1) i (cupMap n j x) = cupMap (n+1) (j+2) (cupMap n i x)
  cap_cup_left : ∀ n i j, s ≤ i → i ≤ j → j ≤ 2*n → ∀ x,
    capMap (n+1) i (cupMap (n+1) (j+2) x) = cupMap n j (capMap n i x)
  cap_cup_right : ∀ n i j, s ≤ i → i ≤ j → j ≤ 2*n → ∀ x,
    capMap (n+1) (j+2) (cupMap (n+1) i x) = cupMap n i (capMap n j x)

namespace TemperleyLiebAction
variable {s n i j b : ℕ} {G : ℕ → BasedComplex} (R : TemperleyLiebAction s G)
variable {w : Degree}

inductive CupSums (w : Degree) (b : ℕ) {n} : (G (n+1)).H → Prop
  | zero : CupSums w b 0
  | add : ∀ {x y}, CupSums w b x → CupSums w b y → CupSums w b (x+y)
  | cup : ∀ {i}, b ≤ i → i ≤ 2*n → ∀ {x}, Morita.Homogeneous w x → CupSums w b (R.cupMap n i x)

/-- Cup span on slots from b (b ≥ s). -/
def CupSpan (w : Degree) (b : ℕ) : ∀ {n}, (G n).H → Prop
  | 0, x => x=0
  | _+1, x => R.CupSums w b x

variable {R}

namespace CupSpan

lemma zero : R.CupSpan w b (0 : (G n).H) := by
  cases n
  · rfl
  · exact CupSums.zero

lemma add {x y : (G n).H} (h : R.CupSpan w b x) (g : R.CupSpan w b y) :
    R.CupSpan w b (x+y) := by
  cases n
  · simp [CupSpan] at *; simp [h, g]
  · exact CupSums.add h g

lemma cup (l : b ≤ i) (r : i ≤ 2*n) {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w b (R.cupMap n i x) := CupSums.cup l r g

@[elab_as_elim] lemma span {motive : (G (n+1)).H → Prop}
    {x} (h : R.CupSpan w b x)
    (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (cup : ∀ i, b ≤ i → i ≤ 2*n → ∀ y, Morita.Homogeneous w y → motive (R.cupMap n i y)) :
    motive x := by
  change R.CupSums w b x at h
  induction h with
  | zero => assumption
  | add => apply add <;> assumption
  | cup l r h => exact cup _ l r _ h

lemma smul (z : ℂ) {x : (G n).H} (h : R.CupSpan w b x) : R.CupSpan w b (z • x) := by
  cases n
  · simp [CupSpan] at *; simp [h]
  refine h.span (by rw [smul_zero]; exact zero)
    (fun _ _ p q => by rw [smul_add]; exact p.add q) ?_
  intro i l r y g
  rw [←map_smul]
  exact cup l r (g.smul _)

lemma neg {x : (G n).H} (h : R.CupSpan w b x) : R.CupSpan w b (-x) := by
  simpa using h.smul (-1)

lemma sub {x y : (G n).H} (h : R.CupSpan w b x) (g : R.CupSpan w b y) :
    R.CupSpan w b (x-y) := by simpa [sub_eq_add_neg] using h.add g.neg

lemma gr {x : (G n).H} (h : R.CupSpan w b x) (sb : s ≤ b) : Morita.Homogeneous w x := by
  cases n
  · rw [show x = 0 from h]; exact Morita.Homogeneous.zero
  exact h.span Morita.Homogeneous.zero (fun _ _ => Morita.Homogeneous.add)
    (fun _ l r _ g => R.cupMap_gr (sb.trans l) r g)

lemma mono {x : (G n).H} (h : R.CupSpan w b x) (ib : i ≤ b) : R.CupSpan w i x := by
  cases n
  · exact h
  exact h.span zero (fun _ _ => add) (fun _ l r _ g => cup (ib.trans l) r g)

lemma vanish {x : (G (n+1)).H} (h : R.CupSpan w b x) (empty : 2*n < b) :
    x = 0 :=
  h.span rfl (fun _ _ l r => by rw [l, r, zero_add]) (fun _ l r => by omega)

lemma insert {x : (G n).H} (h : R.CupSpan w b x) (sb : s ≤ b) :
    R.CupSpan w (b+1) (R.cupMap n b x) := by
  cases n
  · rw [show x = 0 from h, map_zero]; exact zero
  refine h.span (by rw [map_zero]; exact zero)
    (fun _ _ p q => by rw [map_add]; exact p.add q) ?_
  intro i l r y g
  rw [R.pair _ _ _ sb l r]
  exact cup (by omega) (by omega) (R.cupMap_gr sb (l.trans r) g)

end CupSpan

variable (R)

private lemma capMap_early (si : s ≤ i) (ij : i+2 ≤ j) (last : j ≤ 2*n)
    {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w i (R.capMap n i (R.cupMap n j x)) := by
  cases n; · omega
  obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
  rw [R.cap_cup_left _ _ _ si (by omega) (by omega)]
  exact CupSpan.cup (by omega) (by omega) (R.capMap_gr si (by omega) g)

private lemma capMap_late (si : s ≤ i) (ij : i+2 ≤ j) (last : j ≤ 2*n)
    {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w i (R.capMap n j (R.cupMap n i x)) := by
  cases n; · omega
  obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
  rw [R.cap_cup_right _ _ _ si (by omega) (by omega)]
  exact CupSpan.cup le_rfl (by omega) (R.capMap_gr (by omega) (by omega) g)

private def count (n b : ℕ) : ℂ := ↑(2*n+1-b)

private lemma count_succ (last : b ≤ 2*n) : count n (b+1) + 1 = count n b := by
  unfold count; norm_cast; omega

private lemma initial (n b : ℕ) : count n b + 1 ≠ 0 := by unfold count; norm_cast

def capSum (n b : ℕ) : (G (n+1)).H →ₗ[ℂ] (G n).H :=
  if b ≤ 2*n then count n b • R.capMap n b - capSum n (b+1) else 0
termination_by 2*n+1-b

private lemma capSum_adjacentPair (last : b ≤ 2*n) (x : (G (n+1)).H) :
    R.capSum n b x = count n b • R.capMap n b x - R.capSum n (b+1) x := by
  rw [capSum, ite_eq_left last]; rfl

lemma capSum_gr {b : ℕ} (sb : s ≤ b) {x : (G (n+1)).H} (g : Morita.Homogeneous w x) :
    Morita.Homogeneous w (R.capSum n b x) := by
  by_cases last : b ≤ 2*n
  · rw [capSum_adjacentPair _ last]
    exact ((R.capMap_gr sb last g).smul _).sub (capSum_gr (by omega) g)
  rw [capSum, ite_eq_right last]; exact Morita.Homogeneous.zero
termination_by 2*n+1-b

private lemma capSum_far {j : ℕ} (si : s ≤ i) (ij : i+2 ≤ j) {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w i (R.capSum n j (R.cupMap n i x)) := by
  by_cases last : j ≤ 2*n
  · rw [capSum_adjacentPair _ last]
    exact ((R.capMap_late si ij last g).smul _).sub (capSum_far si (by omega) g)
  rw [capSum, ite_eq_right last]; exact CupSpan.zero
termination_by 2*n+1-j

private lemma capSum_tail (si : s ≤ i) {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w i (count n (i+1) • x - R.capSum n (i+1) (R.cupMap n i x)) := by
  by_cases last : i+1 ≤ 2*n
  · rw [capSum_adjacentPair _ last, R.right _ _ si last, sub_sub_cancel]
    exact R.capSum_far si le_rfl g
  rw [capSum, ite_eq_right last, count, Nat.sub_eq_zero_of_le (by omega),
    Nat.cast_zero, zero_smul, LinearMap.zero_apply, sub_self]
  exact CupSpan.zero

lemma capSum_cup (si : s ≤ i) (last : i ≤ 2*n) {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w i (R.capSum n i (R.cupMap n i x) - (count n i+1) • x) := by
  rw [capSum_adjacentPair _ last, R.loop _ _ si last, ← count_succ last]
  simp only [smul_add, add_smul, one_smul]
  convert R.capSum_tail si g using 1
  abel

lemma capSum_later {i : ℕ} (si : s ≤ i) (ij : i < j) (last : j ≤ 2*n)
    {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w i (R.capSum n i (R.cupMap n j x)) := by
  rw [capSum_adjacentPair _ (by omega)]
  by_cases e : j = i+1
  · subst j
    rw [R.left _ _ si last, ← count_succ (n := n) (b := i) (by omega), ← neg_sub]
    exact ((R.capSum_cup (by omega) last g).mono (by omega)).neg
  exact ((R.capMap_early si (by omega) last g).smul _).sub
    ((capSum_later (i := i+1) (by omega) (by omega) last g).mono (by omega))
termination_by 2*n+1-i

def normalizedCapSum (n b : ℕ) : (G (n+1)).H →ₗ[ℂ] (G n).H :=
  (count n b+1)⁻¹ • R.capSum n b

lemma normalizedCapSum_gr (sb : s ≤ b) {x} (g : Morita.Homogeneous w x) :
    Morita.Homogeneous w (R.normalizedCapSum n b x) := (R.capSum_gr sb g).smul _

lemma normalizedCapSum_cup (sb : s ≤ b) (last : b ≤ 2*n) {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w b (x - R.normalizedCapSum n b (R.cupMap n b x)) := by
  have h := ((R.capSum_cup sb last g).smul ((count n b+1)⁻¹)).neg
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (initial n b), one_smul, neg_sub] at h
  exact h

lemma normalizedCapSum_later (sb : s ≤ b) (bj : b < j) (last : j ≤ 2*n)
    {x} (g : Morita.Homogeneous w x) :
    R.CupSpan w b (R.normalizedCapSum n b (R.cupMap n j x)) :=
  (R.capSum_later sb bj last g).smul _

variable {R}

namespace CupSpan

lemma subtract_cup {x} (h : R.CupSpan w b x) (sb : s ≤ b) :
    R.CupSpan w (b+1) (x - R.cupMap n b (R.normalizedCapSum n b x)) := by
  refine h.span (by rw [map_zero, map_zero, sub_self]; exact zero) ?_ ?_
  · intro _ _ l r
    rw [map_add, map_add, add_sub_add_comm]
    exact l.add r
  · intro j l r y g
    by_cases e : b = j
    · subst j; rw [←map_sub]
      exact (R.normalizedCapSum_cup sb r g).insert sb
    exact (cup (by omega) r g).sub ((R.normalizedCapSum_later sb (by omega) r g).insert sb)

lemma extend {x} (h : R.CupSpan w b x) (sb : s ≤ b)
    (l : R.CupSpan w b (R.normalizedCapSum n b x)) : R.CupSpan w (b+1) x := by
  rw [← sub_add_cancel x (R.cupMap n b (R.normalizedCapSum n b x))]
  exact (h.subtract_cup sb).add (l.insert sb)

lemma vanishes_capSum {b : ℕ} {x} (h : ∀ i, b ≤ i → i ≤ 2*n → R.capMap n i x = 0) :
    R.capSum n b x = 0 := by
  by_cases last : b ≤ 2*n
  · rw [capSum_adjacentPair _ last, h b le_rfl last,
      vanishes_capSum (b:=b+1) (fun i g => h i (by omega)),smul_zero,sub_self]
  rw [capSum, ite_eq_right last]; rfl
termination_by 2*n+1-b

/-- Joint detection on the cup span. -/
lemma detect {b : ℕ} {x} (h : R.CupSpan w b x) (sb : s ≤ b)
    (z : ∀ i, b ≤ i → i ≤ 2*n → R.capMap n i x = 0) : x = 0 := by
  by_cases last : b ≤ 2*n
  · have c := h.extend sb (by
      rw [normalizedCapSum, LinearMap.smul_apply, vanishes_capSum z, smul_zero]; exact zero)
    exact detect c (by omega) (fun i g => z i (by omega))
  exact h.vanish (by omega)
termination_by 2*n+1-b

end CupSpan
variable {s' : ℕ} {G' : ℕ → BasedComplex} {R' : TemperleyLiebAction s' G'}
variable (f : (G (n+1)).H →ₗ[ℂ] (G' (n+1)).H)
variable (g : (G n).H →ₗ[ℂ] (G' n).H)

lemma capSum_comm {b}
    (cap : ∀ i, b ≤ i → i ≤ 2*n → ∀ x, g (R.capMap n i x) = R'.capMap n i (f x))
    (x : (G (n+1)).H) :
    g (R.capSum n b x) = R'.capSum n b (f x) := by
  by_cases last : b ≤ 2*n
  · rw [capSum_adjacentPair _ last, capSum_adjacentPair R' last, map_sub, map_smul,
        cap b le_rfl last,
      capSum_comm (fun i hi => cap i (by omega))]
  rw [capSum, ite_eq_right last, capSum, ite_eq_right last]
  simp
termination_by 2*n+1-b

lemma CupSpan.preimage {b}
    (sb : s ≤ b) (sb' : s' ≤ b)
    (cup : ∀ i, b ≤ i → i ≤ 2*n → ∀ x, f (R.cupMap n i x) = R'.cupMap n i (g x))
    (cap : ∀ i, b ≤ i → i ≤ 2*n → ∀ x, g (R.capMap n i x) = R'.capMap n i (f x))
    {x} (hx : Morita.Homogeneous w x)
    (h : R'.CupSpan w b (f x)) :
    ∃ y, R.CupSpan w b y ∧ f y = f x := by
  by_cases last : b ≤ 2*n
  · have c : R.CupSpan w b (R.cupMap n b (R.normalizedCapSum n b x)) :=
      CupSpan.cup le_rfl last (R.normalizedCapSum_gr sb hx)
    have e : R'.CupSpan w (b+1) (f (x - R.cupMap n b (R.normalizedCapSum n b x))) := by
      rw [map_sub, cup b le_rfl last, normalizedCapSum, LinearMap.smul_apply, map_smul,
          capSum_comm f g cap]
      exact h.subtract_cup sb'
    obtain ⟨y, hy, eq⟩ := CupSpan.preimage (by omega) (by omega)
      (fun i hi => cup i (by omega)) (fun i hi => cap i (by omega))
      (hx.sub (c.gr sb)) e
    exact ⟨_, (hy.mono (by omega)).add c, by rw [map_add, eq, ←map_add, sub_add_cancel]⟩
  exact ⟨0, CupSpan.zero, by rw [map_zero, h.vanish (by omega)]⟩
termination_by 2*n+1-b

end TemperleyLiebAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

/-- A rank bound at a grade, as coordinates. -/
def DimensionLE (G : BasedComplex) (w : Degree) (r : ℕ) : Prop :=
  ∃ f : G.H →ₗ[ℂ] (Fin r → ℂ), ∀ x, Morita.Homogeneous w x → f x = 0 → x = 0

def VanishesAt (G : BasedComplex) (w : Degree) := ∀ x : G.H, Morita.Homogeneous w x → x = 0

namespace TemperleyLiebAction
variable {n b : ℕ} {G : ℕ → BasedComplex} (R : TemperleyLiebAction 0 G) {w : Degree}

def GeneratedByCups (w : Degree) (n : ℕ) : Prop :=
  ∀ x : (G n).H, Morita.Homogeneous w x → R.CupSpan w 0 x

lemma GeneratedByCups.vanishes (h : R.GeneratedByCups w (n+1)) (small : VanishesAt (G n) w) :
    VanishesAt (G (n+1)) w :=
  fun x g => (h x g).span rfl (fun _ _ l r => by rw [l, r, zero_add])
    (fun _ _ _ y c => by rw [small y c, map_zero])

private def upper : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => b.choose n

private lemma differential_upper :
    upper (n+1) (b+1) = upper n b + upper (n+1) b := by
  cases n
  · simp [upper]
  · exact Nat.choose_succ_succ ..

private lemma edge : upper n (2*n+1) = (2*n+1).choose (n+2) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [←Nat.choose_symm (by omega),
      show 2*(n+1)+1-(n+1+2)=n by omega]
    rfl

private lemma upper_eq_choose : upper n (2*n) = (2*n).choose (n+1) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [←Nat.choose_symm (by omega),
      show 2*(n+1)-(n+1+1)=n by omega]
    rfl

private def QuotientBound (w : Degree) (n b : ℕ) : Prop :=
  ∃ d, d + b.choose (n+2) = upper n b ∧
    ∃ f : (G n).H →ₗ[ℂ] (Fin d → ℂ),
      ∀ x, Morita.Homogeneous w x → f x = 0 → R.CupSpan w b x

private lemma adjacentPair
    (h : R.QuotientBound w (n+1) b) (h' : R.QuotientBound w n b) :
    R.QuotientBound w (n+1) (b+1) := by
  obtain ⟨d, hd, f, read⟩ := h
  obtain ⟨d', hd', f', read'⟩ := h'
  let p : ((Fin d → ℂ) × (Fin d' → ℂ)) ≃ₗ[ℂ] (Fin (d+d') → ℂ) :=
    (LinearEquiv.sumArrowLequivProdArrow ..).symm.trans
      (LinearEquiv.funCongrLeft _ _ finSumFinEquiv.symm)
  refine ⟨d+d', ?_, p.toLinearMap ∘ₗ (f.prod (f' ∘ₗ R.normalizedCapSum n b)), ?_⟩
  · rw [Nat.choose_succ_succ, differential_upper, ←hd, ←hd']
    abel
  · intro x g e
    have eq : (f x, f' (R.normalizedCapSum n b x)) = 0 := p.injective (by rw [map_zero]; exact e)
    exact (read x g (congrArg Prod.fst eq)).extend (Nat.zero_le _)
      (read' _ (R.normalizedCapSum_gr (Nat.zero_le _) g) (congrArg Prod.snd eq))

private lemma endDifferential (h : R.QuotientBound w (n+1) (2*n+1)) :
    R.QuotientBound w (n+1) (2*n+2) := by
  obtain ⟨d, hd, f, read⟩ := h
  refine ⟨d, ?_, f, ?_⟩
  · rw [Nat.choose_succ_succ, differential_upper, edge, ←hd]
    abel
  · intro x g e
    rw [(read x g e).vanish (by omega)]
    exact CupSpan.zero

lemma firstDiagonalBound (dark : VanishesAt (G 0) w) (small : DimensionLE (G 1) w 1)
    (span : ∀ n, R.GeneratedByCups w (n+2)) (n : ℕ) :
    DimensionLE (G n) w ((2*n).choose (n+1) - (2*n).choose (n+2)) := by
  have base (n : ℕ) : R.QuotientBound w n 0 := by
    match n with
    | 0 => exact ⟨0,rfl,0,fun x g _ => dark x g⟩
    | 1 =>
      obtain ⟨f, read⟩ := small
      exact ⟨1, rfl, f, fun x g e => by rw [read x g e]; exact CupSpan.zero⟩
    | n+2 =>
      refine ⟨0, ?_, 0, fun x g _ => span n x g⟩
      simp [upper]
  have room (b n : ℕ) (l : b ≤ 2*n) : R.QuotientBound w n b := by
    induction b generalizing n with
    | zero => exact base n
    | succ b ih =>
      cases n with
      | zero => omega
      | succ n =>
        by_cases e : b ≤ 2*n
        · exact R.adjacentPair (ih _ (by omega)) (ih _ e)
        obtain rfl : b = 2*n+1 := by omega
        exact R.endDifferential (ih _ (by omega))
  obtain ⟨d, hd, f, read⟩ := room (2*n) n le_rfl
  rw [upper_eq_choose] at hd
  rw [show (2*n).choose (n+1) - (2*n).choose (n+2) = d by omega]
  refine ⟨f, ?_⟩
  intro x g e
  have h := read x g e
  cases n
  · exact h
  · exact h.vanish (by omega)

end TemperleyLiebAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
