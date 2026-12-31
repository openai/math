module

public import OAI.NumberTheory.Langlands.KitFun.FromFinite
public import OAI.NumberTheory.Langlands.LabelScale
public import OAI.NumberTheory.Langlands.RateJoin
public import OAI.Combinatorics.Langlands.RateSlots
public import OAI.NumberTheory.Langlands.UltraBasic
public import OAI.NumberTheory.Langlands.KitFun.Powers

/-!
# A physical rate atlas from repetition counts
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open Lab Filter Topology

variable {I : Type} {s : LabScale I}

/-- Repetition counts with asymptotic normalization and exact (eventual)
additivity. -/
structure RateCounts (s : LabScale I) where
  count : PosReal → I → ℕ
  tends (w) : Tendsto (fun i => (count w i : ℝ) / s.R i) s.U.f (𝓝 (w : ℝ))
  adds {a b w} (h : a + b = w) : ∀ᶠ i in s.U.f, count a i + count b i = count w i

namespace RateCounts

open Combinatorics.Langlands

variable (c : RateCounts s) {a b w : PosReal} {k m : ℕ}

theorem copies (h : RateCopies k a w) :
    ∀ᶠ i in s.U.f, k * c.count a i = c.count w i := by
  induction h with
  | one => exact .of_forall fun _ => one_mul _
  | step h g ih =>
    filter_upwards [ih, c.adds g] with i h₁ h₂
    exact RateSlots.step h₁ h₂

abbrev part (w : PosReal) (i : I) : KitFun finiteKit finiteKit :=
  KitFun.power (Fin (c.count w i))

theorem tendsto_rate (w) (A : Lab finiteKit) :
    Tendsto (fun i => logCard (c.part w i A) / s.R i) s.U.f (𝓝 ((w : ℝ) * logCard A)) := by
  refine ((c.tends w).mul_const (logCard A)).congr (fun i => ?_)
  change _ = logCard (Fin (c.count w i) → A) / s.R i
  rw [div_mul_eq_mul_div, logCard, logCard, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]

lemma ok (w) (A) : s.family.ok (fun i => c.part w i A) :=
  LabScale.regular_of_tendsto (c.tendsto_rate w A)

/-- Repetition at the given rate. -/
def rep (w : PosReal) : KitFun finiteKit s.kit :=
  .fromFinite s.family (c.part w) (c.ok w)

lemma rate (w) (A) : s.rate (c.rep w A) = (w : ℝ) * logCard A :=
  tendsto_nhds_unique (s.tendsto_rate _) (c.tendsto_rate w A)

lemma reps_map (w) {A B} (f : Map A B) :
    (c.rep w A).Reps (c.rep w B) ((c.rep w).map f) (fun i => (c.part w i).map f) :=
  KitFun.fromFinite_map s.family _ (c.ok w) f

lemma reps_gate (w) {A B} (f : Gate A B) :
    (c.rep w A).Reps (c.rep w B) ((c.rep w).gate f) (fun i => (c.part w i).gate f) :=
  c.reps_map w f.toMap

lemma reps_mul (w) (A B) :
    ((c.rep w A).prod (c.rep w B)).Reps (c.rep w (A.prod B))
      ((c.rep w).mul A B) (fun i => (c.part w i).mul A B) :=
  KitFun.fromFinite_mul s.family _ (c.ok w) A B

/-- Sequence representing the joining gate. -/
def j (a b w) (A) (i) :
    (c.part a i A) × (c.part b i A) → c.part w i A :=
  if h : _ then RateSlots.join h A else fun _ => Classical.ofNonempty

lemma j_eq {i} (h : c.count a i + c.count b i = c.count w i) (A) :
    c.j a b w A i = (RateSlots.join h A : _ → _) := dite_eq_left h

abbrev jMap (a b w) (A) :
    Map ((c.rep a A).prod (c.rep b A)) (c.rep w A) :=
  .ultra _ _ (fun i => ⟨c.j a b w A i, trivial⟩)

lemma reps_jMap (a b w) (A) :
    ((c.rep a A).prod (c.rep b A)).Reps (c.rep w A) (c.jMap a b w A) (c.j a b w A) :=
  Lab.reps_rawUltra _ _ _

/-- Joining gate. -/
def join (h : a + b = w) (A) : Gate ((c.rep a A).prod (c.rep b A)) (c.rep w A) :=
  ⟨Equiv.ofBijective (c.jMap a b w A) (by
    apply (c.reps_jMap a b w A).bijective_iff.mpr
    filter_upwards [c.adds h] with i hi
    rw [c.j_eq hi]
    exact Equiv.bijective _
  ), (c.jMap a b w A).isMap⟩

lemma reps_join (h : a + b = w) (A) :
    ((c.rep a A).prod (c.rep b A)).Reps (c.rep w A) (c.join h A) (c.j a b w A) :=
  c.reps_jMap a b w A

lemma map_join (h : a + b = w) {A B} (f : Map A B) (x) :
    (c.rep w).map f (c.join h A x) =
      c.join h B ((c.rep a).map f x.1, (c.rep b).map f x.2) := by
  refine congrFun (((c.reps_map w f).comp (c.reps_join h A)).eq_iff
    ((c.reps_join h B).comp ((c.reps_map a f).prod (c.reps_map b f))) |>.mpr ?_) x
  filter_upwards [c.adds h] with i hi
  rw [c.j_eq hi, c.j_eq hi]
  funext y
  exact RateSlots.map_join hi f y

def p (a w) (j : Fin k) (A) (i) : c.part w i A → c.part a i A :=
  if h : _ then RateSlots.pick h j else fun _ => Classical.ofNonempty

lemma p_eq {i} (h : k * c.count a i = c.count w i) (j) (A) :
    c.p a w j A i = RateSlots.pick h j := dite_eq_left h

/-- Picking map. -/
def pick (_ : RateCopies k a w) (j : Fin k) (A) :
    Map (c.rep w A) (c.rep a A) :=
  .ultra _ _ (fun i => ⟨c.p a w j A i, trivial⟩)

lemma reps_pick (h : RateCopies k a w) (j : Fin k) (A) :
    (c.rep w A).Reps (c.rep a A) (c.pick h j A) (c.p a w j A) :=
  Lab.reps_rawUltra _ _ _

/-- Concrete rate atlas. -/
def atlas : RateAtlas s.kit where
  rep := c.rep
  join := c.join
  pick := c.pick
  map_join := c.map_join
  pick_one a A x := by
    refine congrFun (((c.reps_pick (.refl a) 0 A).eq_iff (.id _)).mpr ?_) x
    refine .of_forall fun i => ?_
    rw [c.p_eq (one_mul _)]
    funext y
    exact RateSlots.pick_one y
  pick_zero h g A x := by
    refine congrFun (((c.reps_pick (h.step g) 0 A).comp (c.reps_join g A)).eq_iff
      (.fst _ _) |>.mpr ?_) x
    filter_upwards [c.copies h, c.adds g] with i hi gi
    rw [c.p_eq (RateSlots.step hi gi), c.j_eq gi]
    funext y
    exact RateSlots.pick_zero hi gi y
  pick_succ h g j A x := by
    refine congrFun (((c.reps_pick (h.step g) j.succ A).comp (c.reps_join g A)).eq_iff
      ((c.reps_pick h j A).comp (.snd _ _)) |>.mpr ?_) x
    filter_upwards [c.copies h, c.adds g] with i hi gi
    rw [c.p_eq (RateSlots.step hi gi), c.p_eq hi, c.j_eq gi]
    funext y
    exact RateSlots.pick_succ hi gi j y
  pick_pick h g j r A x := by
    refine congrFun (((c.reps_pick h j A).comp (c.reps_pick g r A)).eq_iff
      (c.reps_pick (h.trans g) _ A) |>.mpr ?_) x
    filter_upwards [c.copies h, c.copies g] with i hi gi
    rw [c.p_eq (RateSlots.trans hi gi), c.p_eq hi, c.p_eq gi]
    funext y
    exact RateSlots.pick_pick hi gi j r y

end RateCounts

end OAI.ArithmeticGeometry.Langlands
