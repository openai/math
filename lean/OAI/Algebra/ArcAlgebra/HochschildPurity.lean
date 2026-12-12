import OAI.Algebra.ArcAlgebra.LinearResolution

/-!
The area filtration splits a cyclic word at a vertex of low area. Induction on the filtration proves
exactness for normalized Hochschild cycles of nonzero bidegree.
-/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Graded.KoszulDuality
open scoped Classical

/-- All normalized cycles of given weight and support bound are boundaries. -/
def ExactOnSupport (G : BasedComplex) (g : Degree) (N P : G → Prop) :=
  ∀ a : Coefficients G, G.IsHomogeneous g a → extend a G.d = 0 → SupportedOn a N → SupportedOn a P →
    ∃ b : Coefficients G, extend b G.d = a

lemma exactOnSupport {G : BasedComplex} {g : Degree} {N P Q : G → Prop}
    (old : ExactOnSupport G g N P)
    (U : G → Prop)
    (stable : ∀ x, P x → SupportedOn (G.d x) U)
    (normal : ∀ x, N x → SupportedOn (G.d x) N)
    (f : G → G) (s : ℂ) (sq : s * s = 1)
    (pair : ∀ x, Q x → ¬ U x → SupportedOn (⌜x⌝ - s • G.d (f x)) U)
    (lift : ∀ x, Q x → ¬ U x → N x → N (f x))
    (cover : ∀ y, G.degree y = g → N y → U y → ¬ P y →
      ∃ x, Q x ∧ ¬ U x ∧ f x = y) :
    ExactOnSupport G g N Q := by
  have gr (x) (hx : Q x) (hn : ¬ U x) : G.degree x = G.degree (f x) + homShift := by
    apply G.degreeD (f x) x
    intro e
    exact hn (pair x hx hn x (by simp [e]))
  let jump (x) : Coefficients G := if U x then 0 else s • ⌜f x⌝
  have miss {a : Coefficients G} (u : SupportedOn a U) : extend a jump = 0 :=
    (extend_congr (g := fun _ => 0) (fun x hx => ite_eq_left (u x hx))).trans (extend_const_zero a)
  have reclaim (y) (gy : G.degree y = g) (ny : N y) (uy : U y) :
      SupportedOn (⌜y⌝ - extend (G.d y) jump) P := by
    by_cases p : P y
    · rw [miss (stable y p), sub_zero]; exact .basisVec p
    obtain ⟨x, hx, hn, rfl⟩ := cover y gy ny uy p
    have e := miss (pair x hx hn)
    rw [extend_sub, extend_basisVec, extend_smul, sub_eq_zero] at e
    have v : jump x = s • ⌜f x⌝ := ite_eq_right hn
    rw [v] at e
    have e' := congrArg (s • ·) e
    simp only [smul_smul, sq, one_smul] at e'
    rw [←e', sub_self]
    exact .zero
  intro a ga cyc na qa
  let h := extend a jump
  let b := a - extend h G.d
  have bu : SupportedOn b U := by
    unfold b h
    rw [extend_extend]
    nth_rw 1 [←extend_id a]
    rw [←extend_fsub]
    refine SupportedOn.extend (fun x hx => ?_)
    unfold jump; split
    next u => rw [extend_zero, sub_zero]; exact .basisVec u
    next n => rw [extend_smul, extend_basisVec]; exact pair x (qa x hx) n
  have bn : SupportedOn b N := by
    have nh : SupportedOn h N := by
      refine SupportedOn.extend (fun x hx => ?_)
      unfold jump; split
      · exact .zero
      · exact .smul _ (.basisVec (lift x (qa x hx) (by assumption) (na x hx)))
    exact na.sub (.extend fun x hx => normal x (nh x hx))
  have gb : G.IsHomogeneous g b := by
    have gh : G.IsHomogeneous (g-homShift) h := by
      refine SupportedOn.extend (fun x hx => ?_)
      unfold jump; split
      · exact .zero
      · refine .smul _ (.basisVec ?_)
        rw [←ga x hx, gr x (qa x hx) (by assumption), add_sub_cancel_right]
    exact SupportedOn.sub ga (by simpa [BasedComplex.IsHomogeneous] using G.at_d gh)
  have cb : extend b G.d = 0 := by simp only [b,extend_sub,G.dd',cyc,sub_self]
  have pb : SupportedOn b P := by
    rw [← sub_zero b, ← extend_zero jump, ←cb, extend_extend]
    nth_rw 1 [←extend_id b]
    rw [←extend_fsub]
    exact .extend fun y hy => reclaim y (gb y hy) (bn y hy) (bu y hy)
  obtain ⟨c, hc⟩ := old b gb cb bn pb
  exact ⟨c+h, by rw [extend_add, hc]; exact sub_add_cancel ..⟩

end

end OAI.Algebra.ArcAlgebra

/-! Pairing on bar paths by splitting through the first cell of minimal area. -/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Graded.KoszulDuality Graded.KoszulDuality.Path

variable [HasMultiplicativeFiltration] {n : ℕ} {x y z : BalancedWord n}

abbrev ArcPath (x y : BalancedWord n) := Path (balancedCategory n) x y

abbrev ArcArrow (x y : BalancedWord n) := (balancedCategory n).A x y

def arrowArea (a : ArcArrow x y) := area n a.p

lemma arrowArea_left (a : ArcArrow x y) : arrowArea a ≤ areaRank x := a.commonLabel.1.dominates.le

lemma arrowArea_right (a : ArcArrow x y) : arrowArea a ≤ areaRank y := a.commonLabel.2.dominates.le

lemma arrowArea_comp {a : ArcArrow x y} {b : ArcArrow y z} {c}
    (ne : (balancedCategory n).comp a b c ≠ 0) :
    arrowArea c ≤ arrowArea a ∧ arrowArea c ≤ arrowArea b :=
  ⟨(composeBasis_below ne).1.le, (composeBasis_below ne).2.le⟩

def BelowLevel (m : ℤ) : ℕ → {x y : BalancedWord n} → ArcPath x y → Prop
| _, _, _, nil => False
| 0, _, _, cons a p => arrowArea a < m ∨ BelowLevel m 0 p
| i+1, _, _, cons a p => arrowArea a ≤ m ∨ BelowLevel m i p

/-- Slot i ends at a low vertex (in written order). -/
def LowVertex (m : ℤ) : ℕ → {x y : BalancedWord n} → ArcPath x y → Prop
| _, _, _, nil => False
| 0, _, _, @cons _ _ _ y _ _ _ => areaRank y ≤ m
| i+1, _, _, cons _ p => LowVertex m i p

def LowerOrLow (m : ℤ) (i : ℕ) (p : ArcPath x y) := BelowLevel m i p ∨ LowVertex m i p

/-- At level, lower side of pairing. -/
def LowerPartner (m : ℤ) (i : ℕ) (p : ArcPath x y) :=
  BelowLevel m (i+1) p ∧ ¬ LowerOrLow m i p

variable {m : ℤ} {i : ℕ} {p : ArcPath y z} {a : ArcArrow x y}

lemma belowLevel_nil : ¬ BelowLevel m i (nil : ArcPath x x) := by cases i <;> simp [BelowLevel]

lemma lowVertex_nil : ¬ LowVertex m i (nil : ArcPath x x) := by cases i <;> simp [LowVertex]

lemma BelowLevel.succ (h : BelowLevel m i p) : BelowLevel m (i+1) p := by
  induction p generalizing i with
  | nil => exact (belowLevel_nil h).elim
  | cons a _ ih =>
    cases i <;> rw [BelowLevel] at *
    · exact h.imp_left le_of_lt
    · exact h.imp_right ih

lemma lowerOrLow_succ : LowerOrLow m (i+1) (cons a p) ↔ arrowArea a ≤ m ∨ LowerOrLow m i p := by
  rw [LowerOrLow, BelowLevel, LowVertex, or_assoc, LowerOrLow]

lemma lowerPartner_succ :
    LowerPartner m (i+1) (cons a p) ↔ m < arrowArea a ∧ LowerPartner m i p := by
  rw [LowerPartner, BelowLevel, lowerOrLow_succ, not_or, ←not_le, LowerPartner]
  tauto

lemma lowerPartner_zero :
    LowerPartner m 0 (cons a p) ↔ arrowArea a = m ∧ m < areaRank y ∧ ¬ BelowLevel m 0 p := by
  by_cases h : BelowLevel m 0 p <;> simp [LowerPartner, LowerOrLow, BelowLevel, LowVertex, h]; omega

lemma belowLevel_cons :
    BelowLevel m i (cons a p) ↔ arrowArea a < (if i = 0 then m else m+1) ∨
      BelowLevel m (i-1) p := by
  cases i <;> simp [BelowLevel, Int.lt_add_one_iff]

lemma BelowLevel.front₂ (h : BelowLevel m i p) : SupportedOn (front a p) (BelowLevel m i) := by
  cases p with
  | nil => exact .zero
  | cons b p =>
    exact .extend fun _ ne => .basisVec (belowLevel_cons.mpr ((belowLevel_cons.mp h).imp_left
      (fun lt => (arrowArea_comp ne).2.trans_lt lt)))

lemma BelowLevel.front (h : BelowLevel m i (cons a p)) :
    SupportedOn (front a p) (BelowLevel m i) := by
  rcases belowLevel_cons.mp h with k|k
  · cases p with
    | nil => exact .zero
    | cons b p =>
      exact .extend fun _ ne => .basisVec (belowLevel_cons.mpr
          (.inl ((arrowArea_comp ne).1.trans_lt k)))
  · apply BelowLevel.front₂
    cases i
    · exact k
    · exact k.succ

lemma BelowLevel.preserved_by_innerDiff (h : BelowLevel m i p) :
    SupportedOn p.μ (BelowLevel m i) := by
  induction p generalizing i with
  | nil => rw [μ]; exact .zero
  | cons a p ih =>
    rw [μ]
    exact .sub h.front.neg (.extend fun t ne => .basisVec
      (belowLevel_cons.mpr ((belowLevel_cons.mp h).imp_right (fun d => ih d t ne))))

lemma BelowLevel.no_deeper (h : BelowLevel (m+1) 0 p) (hi : p.len ≤ i) : BelowLevel m i p := by
  induction p generalizing i with
  | nil => exact (belowLevel_nil h).elim
  | cons a p ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [BelowLevel] at h
      rw [BelowLevel]
      exact h.imp (by omega) (fun h' => ih h' (by simpa using hi))

lemma BelowLevel.bottom (all : ∀ v : BalancedWord n, m ≤ areaRank v) : ¬ BelowLevel m 0 p := by
  induction p with
  | nil => exact belowLevel_nil
  | cons a p ih =>
    rw [BelowLevel, not_or, not_lt]
    exact ⟨all ⟨_, a.commonLabel.1.balanced⟩, ih⟩

lemma LowVertex.belowLevel_succ (h : LowVertex m i p) : BelowLevel m (i+1) p := by
  induction p generalizing i with
  | nil => exact (lowVertex_nil h).elim
  | cons a p ih =>
    cases i <;> rw [LowVertex] at h <;> rw [BelowLevel]
    · exact .inl ((arrowArea_right a).trans h)
    · exact .inr (ih h)

/-- Split an arrow through its cell. -/
def middleVertex (a : ArcArrow x y) : BalancedWord n := ⟨a.p, a.commonLabel.1.balanced⟩

def firstFactor (a : ArcArrow x y) : ArcArrow x (middleVertex a) := incidentArrow a.commonLabel.1

def lastFactor (a : ArcArrow x y) : ArcArrow (middleVertex a) y :=
  (incidentArrow a.commonLabel.2).swap

def splitAt : ℕ → {x y : BalancedWord n} → ArcPath x y → ArcPath x y
| _, _, _, nil => nil
| 0, _, _, cons a p => cons (firstFactor a) (cons (lastFactor a) p)
| i+1, _, _, cons a p => cons a (splitAt i p)

lemma LowerPartner.lowVertex_split (h : LowerPartner m i p) : LowVertex m i (splitAt i p) := by
  induction p generalizing i with
  | nil => exact (belowLevel_nil h.1).elim
  | cons a p ih =>
    cases i <;> rw [splitAt, LowVertex]
    · exact (lowerPartner_zero.mp h).1.le
    · exact ih (lowerPartner_succ.mp h).2

/-- Pivot coefficient for minus the internal differential. In the cyclic bar it gives all faces
except the end face. -/
lemma LowerPartner.face (h : LowerPartner m i p) :
    SupportedOn (⌜p⌝ + Graded.KoszulDuality.sign i • (splitAt i p).μ) (LowerOrLow m i) := by
  induction p generalizing i with
  | nil => exact (belowLevel_nil h.1).elim
  | cons a p ih =>
    cases i with
    | zero =>
      have pair : (balancedCategory n).comp (firstFactor a) (lastFactor a) = ⌜a⌝ :=
        composeBasis_split a
      rw [splitAt, Nat.cast_zero, sign_zero, one_smul, μ,
        front_cons, pair, extend_basisVec, ←add_sub_assoc, add_neg_cancel, zero_sub]
      exact .neg (.extend fun _ _ => .basisVec (.inr (show areaRank (middleVertex a) ≤ m
        from (lowerPartner_zero.mp h).1.le)))
    | succ i =>
      have hb := (lowerPartner_succ.mp h).2
      have fr : SupportedOn (front a (splitAt i p)) (LowerOrLow m (i+1)) :=
        hb.lowVertex_split.belowLevel_succ.front₂.mono fun _ => Or.inl
      have next :
          SupportedOn (⨍ₘ t ← ⌜p⌝ + Graded.KoszulDuality.sign i • (splitAt i p).μ, ⌜cons a t⌝)
          (LowerOrLow m (i+1)) :=
        .extend fun _ ne => .basisVec (lowerOrLow_succ.mpr (.inr (ih hb _ ne)))
      rw [extend_add, extend_basisVec, extend_smul] at next
      rw [splitAt, μ, Nat.cast_add, Nat.cast_one, sign_add, sign_one,
        mul_neg_one, neg_smul, smul_sub, smul_neg]
      rw [neg_sub, sub_neg_eq_add, ←add_assoc]
      exact next.add (fr.smul _)

def PositiveTail : {x y : BalancedWord n} → ArcPath x y → Prop
| _, _, nil => True
| _, _, cons _ p => p.Positive

lemma degree_pos_of_area_ne (a : ArcArrow x y) (ne : areaRank x ≠ areaRank y) :
    0 < (balancedCategory n).q a :=
  lt_of_le_of_ne ((balancedCategory n).nonneg a)
    (fun e => ne (congrArg areaRank ((balancedCategory n).homologyIso a e.symm)))

lemma lastFactor_pos (a : ArcArrow x y) (lt : arrowArea a < areaRank y) :
    0 < (balancedCategory n).q (lastFactor a) :=
  degree_pos_of_area_ne _ lt.ne

lemma LowerPartner.clean (h : LowerPartner m i p) (high : m < areaRank y) (hp : p.Positive) :
    (splitAt i p).Positive := by
  induction p generalizing i with
  | nil => exact (belowLevel_nil h.1).elim
  | cons a p ih =>
    cases i <;> rw [splitAt]
    · obtain ⟨r, t, _⟩ := lowerPartner_zero.mp h
      exact ⟨degree_pos_of_area_ne _ (r.trans_lt high).ne', lastFactor_pos a (r.trans_lt t), hp.2⟩
    · obtain ⟨lt, h'⟩ := lowerPartner_succ.mp h
      exact ⟨hp.1, ih h' (lt.trans_le (arrowArea_right _)) hp.2⟩

lemma LowerPartner.positiveTail (h : LowerPartner m i p) (hp : PositiveTail p) :
    PositiveTail (splitAt i p) := by
  cases p with
  | nil => exact (belowLevel_nil h.1).elim
  | cons a p =>
    cases i <;> rw [splitAt]
    · obtain ⟨r, t, _⟩ := lowerPartner_zero.mp h
      exact ⟨lastFactor_pos a (r.trans_lt t), hp⟩
    · obtain ⟨lt, h'⟩ := lowerPartner_succ.mp h
      exact h'.clean (lt.trans_le (arrowArea_right _)) hp

private lemma reverse_pair (a : ArcArrow x y) (b : ArcArrow y z)
    {w : BalancedWord n} (p : ArcPath z w)
    (lo : areaRank y ≤ m) (ns : ¬ BelowLevel m 0 (cons a (cons b p)))
    (hb : 0 < (balancedCategory n).q b) :
    ∃ q, LowerPartner m 0 q ∧ splitAt 0 q = cons a (cons b p) := by
  simp only [BelowLevel, not_or, not_lt] at ns
  have ea : a.p = y.val := not_not.mp fun ne =>
    (a.commonLabel.2.lt ne).not_ge (lo.trans ns.1)
  have eb : b.p = y.val := not_not.mp fun ne =>
    (b.commonLabel.1.lt ne).not_ge (lo.trans ns.2.1)
  have rank : areaRank y = m := lo.antisymm (ns.1.trans (arrowArea_right a))
  have lt : m < areaRank z := by
    apply ns.2.1.trans_lt
    refine b.commonLabel.2.lt (fun e => hb.ne' ?_)
    change flips n y.val b.p + flips n z.val b.p = 0
    rw [eb, eb.symm.trans e, flips_self, add_zero]
  let c : ArcArrow x z := ⟨y.val, ea ▸ a.commonLabel.1, eb ▸ b.commonLabel.2⟩
  refine ⟨cons c p, lowerPartner_zero.mpr ⟨rank, lt, ns.2.2⟩, ?_⟩
  have e1 : a = firstFactor c := BasisArrow.ext ea
  have e2 : b = lastFactor c := BasisArrow.ext eb
  rw [e1, e2, splitAt]
  rfl

lemma LowVertex.cover (h : LowVertex m i p) (ns : ¬ BelowLevel m i p)
    (hp : PositiveTail p) (endcap : m < areaRank z ∨ (i = 0 ∧ 1 < p.len)) :
    ∃ q, LowerPartner m i q ∧ splitAt i q = p := by
  induction p generalizing i with
  | nil => exact (lowVertex_nil h).elim
  | cons a p ih =>
    cases i with
    | zero =>
      rw [LowVertex] at h
      cases p with
      | nil =>
        rcases endcap with lt|⟨_,lt⟩
        · exact (lt.not_ge h).elim
        simp at lt
      | cons b p => exact reverse_pair a b p h ns hp.1
    | succ i =>
      rw [LowVertex] at h
      rw [BelowLevel, not_or, not_le] at ns
      have trim : PositiveTail p := by cases p with
        | nil => trivial
        | cons => exact hp.2
      obtain ⟨q, hq, rfl⟩ := ih h ns.2 trim (.inl (by simpa using endcap))
      exact ⟨cons a q, lowerPartner_succ.mpr ⟨ns.1, hq⟩, by rw [splitAt]⟩

lemma BelowLevel.of_snoc (p : ArcPath x y) (b : ArcArrow y z)
    (h : BelowLevel m i (p.snoc b)) :
    BelowLevel m i p ∨ arrowArea b < (if i = 0 then m else m+1) := by
  induction p generalizing i z with
  | nil =>
    rcases belowLevel_cons.mp h with k|k
    · exact .inr k
    · exact (belowLevel_nil k).elim
  | cons a p ih =>
    rcases belowLevel_cons.mp h with k|k
    · exact .inl (belowLevel_cons.mpr (.inl k))
    · rcases ih b k with e|e
      · exact .inl (belowLevel_cons.mpr (.inr e))
      · right
        split_ifs at * <;> omega

lemma LowVertex.of_snoc (p : ArcPath x y) (b : ArcArrow y z)
    (h : LowVertex m i (p.snoc b)) :
    LowVertex m i p ∨ areaRank z ≤ m := by
  induction p generalizing i z with
  | nil =>
    change LowVertex m i (cons b nil) at h
    cases i <;> rw [LowVertex] at h
    · exact .inr h
    · exact (lowVertex_nil h).elim
  | cons a p ih =>
    cases i <;> rw [cons_snoc, LowVertex] at h <;> rw [LowVertex]
    · exact .inl h
    · exact ih b h

lemma BelowLevel.cyclic {p : ArcPath y z} {b : ArcArrow z x} {c}
    (h : BelowLevel m i (cons a (p.snoc b))) (ne : (balancedCategory n).comp b a c ≠ 0) :
    BelowLevel m i (cons c p) := by
  rcases BelowLevel.of_snoc (cons a p) b h with k|k
  · exact belowLevel_cons.mpr ((belowLevel_cons.mp k).imp_left
      (fun le => (arrowArea_comp ne).2.trans_lt le))
  · exact belowLevel_cons.mpr (.inl ((arrowArea_comp ne).1.trans_lt k))

lemma LowerOrLow.cyclic {b : ArcArrow z x} {c}
    (h : LowerOrLow m i (cons a (p.snoc b))) (ne : (balancedCategory n).comp b a c ≠ 0) :
    LowerOrLow m i (cons c p) := by
  rcases h with s|e
  · exact .inl (s.cyclic ne)
  cases i with
  | zero =>
    right; rw [LowVertex]; rwa [LowVertex] at e
  | succ i =>
    rw [LowVertex] at e
    rcases LowVertex.of_snoc _ _ e with h|lo
    · right; rwa [LowVertex]
    · left; rw [BelowLevel]
      exact .inl (((arrowArea_comp ne).2.trans (arrowArea_left _)).trans lo)

end

end OAI.Algebra.ArcAlgebra

/-! Cyclic bar pairing for the basin. -/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Graded.KoszulDuality Graded.KoszulDuality.Path Graded.KoszulDuality.Hochschild

variable [HasMultiplicativeFiltration] {n : ℕ} {x y : BalancedWord n}

abbrev CyclicBasis (n : ℕ) := Hochschild.CyclicBasis (balancedCategory n).delta

def basepoint : ArcAlgebra.CyclicBasis n → BalancedWord n
| @CyclicBasis.w _ _ _ x _ _ _ => x

def cyclePath : (v : ArcAlgebra.CyclicBasis n) → ArcPath (basepoint v) (basepoint v)
| w a p => cons a p

def ofCyclePath : ArcPath x x → ArcAlgebra.CyclicBasis n
| nil => w ((balancedCategory n).one x) nil
| cons a p => w a p

lemma cyclePath_ofCyclePath (v : ArcAlgebra.CyclicBasis n) : ofCyclePath (cyclePath v) = v := by
  cases v; rfl

lemma cyclePath_positiveTail (v : ArcAlgebra.CyclicBasis n) :
    PositiveTail (cyclePath v) ↔ v.Positive := by
  cases v; rfl

lemma cyclePath_len (v : ArcAlgebra.CyclicBasis n) :
    (Hochschild.degree v).1 + (cyclePath v).len = 1 := by
  cases v with
  | w a p =>
    change 0 + -(p.len : ℤ) + ((p.len+1 : ℕ) : ℤ) = 1
    omega

lemma cyclicBasis_dv (v : ArcAlgebra.CyclicBasis n) : verticalDiff v = 0 := by
  cases v
  rw [verticalDiff]
  change _ • extend 0 _ = 0
  rw [extend_zero, smul_zero]

lemma cyclicBasis_d (p : ArcPath x x) :
    d (ofCyclePath p) =
      -(⨍ₘ q ← p.μ, ⌜ofCyclePath q⌝) + right (ofCyclePath p) := by
  rw [d, cyclicBasis_dv, zero_add]
  congr 1
  cases p with
  | nil => simp [ofCyclePath,innerDiff,left_nil,μ]
  | cons a p =>
    rw [μ, extend_sub, extend_neg, neg_sub, sub_neg_eq_add, ofCyclePath, innerDiff]
    congr 1
    · simp [ofCyclePath]
    · cases p
      · simp [left_nil]
      · simp only [left_cons, front_cons, extend_extend, extend_basisVec, ofCyclePath]

def belowCycleLevel (m : ℤ) (i : ℕ) (v : ArcAlgebra.CyclicBasis n) : Prop :=
  BelowLevel m i (cyclePath v)

def atLevel (m : ℤ) (i : ℕ) (v : ArcAlgebra.CyclicBasis n) : Prop :=
  LowerOrLow m i (cyclePath v)

def splitCycle (i : ℕ) (v : ArcAlgebra.CyclicBasis n) : ArcAlgebra.CyclicBasis n :=
  ofCyclePath (splitAt i (cyclePath v))

variable {m : ℤ} {i : ℕ}

lemma atLevel_ofCyclePath {p : ArcPath x x} (h : LowerOrLow m i p) :
    atLevel m i (ofCyclePath p) := by
  cases p with
  | nil => exact h.elim (fun s => (belowLevel_nil s).elim) (fun k => (lowVertex_nil k).elim)
  | cons => exact h

lemma atLevel_right (v : ArcAlgebra.CyclicBasis n) (h : atLevel m i v) :
    SupportedOn (right v) (atLevel m i) := by
  cases v with
  | w a p =>
    induction p using casesSnoc with
    | nil => rw [right_nil]; exact .zero
    | snoc p b =>
      rw [right_snoc]
      exact .neg (.smul _ (.extend fun _ ne => .basisVec (LowerOrLow.cyclic h ne)))

lemma stable (v : ArcAlgebra.CyclicBasis n) (h : belowCycleLevel m i v) :
    SupportedOn (d v) (atLevel m i) := by
  rw [← cyclePath_ofCyclePath v, cyclicBasis_d, cyclePath_ofCyclePath]
  exact .add
    (.neg (.extend fun _ ne => .basisVec (atLevel_ofCyclePath (.inl (BelowLevel.preserved_by_innerDiff h _ ne)) )))
    (atLevel_right v (.inl h))

lemma splitCycle_d {v : ArcAlgebra.CyclicBasis n} (h : LowerPartner m i (cyclePath v)) :
    SupportedOn (⌜v⌝ - Graded.KoszulDuality.sign i • d (splitCycle i v)) (atLevel m i) := by
  have main :
      SupportedOn (⨍ₘ q ← ⌜cyclePath v⌝ + Graded.KoszulDuality.sign i • (splitAt i (cyclePath v)).μ,
          ⌜ofCyclePath q⌝)
      (atLevel m i) :=
    .extend fun _ ne => .basisVec (atLevel_ofCyclePath (h.face _ ne))
  rw [extend_add, extend_basisVec, cyclePath_ofCyclePath, extend_smul] at main
  rw [splitCycle, cyclicBasis_d, smul_add, smul_neg, ←sub_sub, sub_neg_eq_add]
  exact main.sub (.smul _ (atLevel_right _ (atLevel_ofCyclePath (.inr h.lowVertex_split))))

lemma ofCyclePath_plus {p : ArcPath x x} (h : PositiveTail p) : (ofCyclePath p).Positive := by
  cases p
  · trivial
  · exact h

lemma cyclePath_endcap {v : ArcAlgebra.CyclicBasis n} (ne : Hochschild.degree v ≠ 0)
    (ns : ¬ BelowLevel m i (cyclePath v)) :
    m < areaRank (basepoint v) ∨ (i = 0 ∧ 1 < (cyclePath v).len) := by
  cases v with
  | @w x y a p =>
    cases i with
    | succ i =>
      change ¬ BelowLevel m (i+1) (cons a p) at ns
      rw [BelowLevel, not_or, not_le] at ns
      exact .inl (ns.1.trans_le (arrowArea_left _))
    | zero =>
      cases p with
      | cons => exact .inr ⟨rfl,by simp [cyclePath]⟩
      | nil =>
        change ¬ BelowLevel m 0 (cons a nil) at ns
        rw [BelowLevel, not_or, not_lt] at ns
        left; apply ns.1.trans_lt
        apply a.commonLabel.1.lt
        intro e
        apply ne
        change intShift (flips n _ a.p + flips n _ a.p) + _ = _
        rw [e, flips_self, add_zero]
        rfl

lemma splitCycle_coverage (v : ArcAlgebra.CyclicBasis n) (ne : Hochschild.degree v ≠ 0)
    (hv : v.Positive)
    (h : atLevel m i v) (ns : ¬ belowCycleLevel m i v) :
    ∃ z, belowCycleLevel m (i+1) z ∧ ¬ atLevel m i z ∧ splitCycle i z = v := by
  obtain ⟨q, b, eq⟩ := LowVertex.cover (h.resolve_left ns) ns ((cyclePath_positiveTail _).mpr hv)
    (cyclePath_endcap ne ns)
  have enc := congrArg ofCyclePath eq
  rw [cyclePath_ofCyclePath] at enc

  cases q with
  | nil => exact (belowLevel_nil b.1).elim
  | cons a p => exact ⟨w a p,b.1,b.2,enc⟩

abbrev ExactAtLevel (n : ℕ) (g : Degree) (m : ℤ) (i : ℕ) :=
  ExactOnSupport (bar (balancedCategory n).delta) g CyclicBasis.Positive (belowCycleLevel m i)

lemma exactAtLevel_splitCycle {g : Degree} (ne : g ≠ 0) (base : ExactAtLevel n g m 0)
    (j : ℕ) : ExactAtLevel n g m j := by
  induction j with
  | zero => exact base
  | succ j ih =>
    exact exactOnSupport ih (atLevel m j) stable normalized_d (splitCycle j)
      (Graded.KoszulDuality.sign j) (Graded.KoszulDuality.sign_sq _)
      (fun _ s u => splitCycle_d ⟨s, u⟩)
      (fun _ s u hp => ofCyclePath_plus (LowerPartner.positiveTail ⟨s, u⟩ ((cyclePath_positiveTail _).mpr hp)))
      (fun v gv => splitCycle_coverage v (gv.trans_ne ne))

lemma exactAtLevel_tiers {g : Degree} (ne : g ≠ 0) (lo : ∀ v : BalancedWord n, m ≤ areaRank v)
    (k : ℕ) : ExactAtLevel n g (m+k) 0 := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    intro a _ _ _ s
    exact ⟨0, by rw [SupportedOn.empty (fun v hv => BelowLevel.bottom lo (s v hv)), extend_zero]⟩
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ←add_assoc]
    intro a ga ca na sa
    refine exactAtLevel_splitCycle ne ih (1-g.1).toNat a ga ca na (fun v hv => ?_)
    apply BelowLevel.no_deeper (sa v hv)
    have len := cyclePath_len v
    have : Hochschild.degree v = g := ga v hv
    rw [this] at len
    omega

lemma cyclicBasis_clean {g : Degree} (ne : g ≠ 0)
    (a : Coefficients (ArcAlgebra.CyclicBasis n)) (ga : SupportedOn a
        (fun v => Hochschild.degree v = g))
    (cyc : extend a d = 0) (norm : SupportedOn a CyclicBasis.Positive) :
    ∃ b, extend b d = a := by
  obtain ⟨lo, hl⟩ := (Set.finite_range (areaRank (n := n))).bddBelow
  obtain ⟨hi, hh⟩ := (Set.finite_range (areaRank (n := n))).bddAbove
  refine exactAtLevel_tiers ne (fun v => hl (Set.mem_range_self v)) (hi-lo+1).toNat
    a ga cyc norm (fun v _ => ?_)
  cases v with
  | w e p =>
    unfold belowCycleLevel
    rw [cyclePath]; unfold BelowLevel
    left
    apply (arrowArea_left e).trans_lt
    apply (hh (Set.mem_range_self _)).trans_lt
    omega

end

end OAI.Algebra.ArcAlgebra
