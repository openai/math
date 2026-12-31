module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Budget

/-!
# Pin as unit twist
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections Arith Filter

def pinLineRaw (B : Base) (F : LField) (p : Pin) : B.R.Twist :=
  ∑ v ∈ (p.down F).support, (B.place F v).twist (p.down F v)

/-- Associated unit twist. -/
def pinLine (B : Base) (p : Pin) : B.R.Twist :=
  pinLineRaw B p.eventually_through.exists.choose p

variable {F E : LField} {p : Pin} (B : Base)

private lemma raw_nonneg (hp : 0 ≤ p) : 0 ≤ pinLineRaw B F p :=
  Finset.sum_nonneg fun _ _ => Place.twist_nonneg _ (hp _)

private lemma raw_add (F : LField) (p q : Pin) :
    pinLineRaw B F (p+q) = pinLineRaw B F p + pinLineRaw B F q := by
  have e : (p+q).down F = p.down F + q.down F := by ext; rfl
  unfold pinLineRaw
  rw [e]
  exact Finsupp.sum_add_index' (by simp [Place.twist_zero]) (fun _ => Place.twist_add _)


lemma raw_term (F : LField) (v : Place F) (hp : 0 ≤ p) :
    (B.place F v).twist (p.down F v) ≤ pinLineRaw B F p := by
  by_cases h : p.down F v = 0
  · rw [h,Place.twist_zero]; exact raw_nonneg B hp
  · exact Finset.single_le_sum (f := fun w => (B.place F w).twist (p.down F w))
      (fun _ _ => Place.twist_nonneg _ (hp _)) (Finsupp.mem_support_iff.mpr h)

variable [B.Regular]

lemma Pin.width_sum (h : p.Through F) :
    width p = ∑ v ∈ (p.down F).support, v.weight * p.down F v := by
  rw [h.width,charge,Finsupp.linearCombination_apply]
  simp [Finsupp.sum,mul_comm]

private lemma raw_deg (h : p.Through F) :
    (pinLineRaw B F p).deg = Pin.width p := by
  simp [pinLineRaw,Base.Regular.weight,Pin.width_sum h]

private lemma raw_pos (h : p.Through F) (le : F ≤ E) (hp : 0 ≤ p) :
    pinLineRaw B E p = pinLineRaw B F p := by
  have k : pinLineRaw B E p ≤ pinLineRaw B F p := by
    apply Torch.ID.sum_le (Base.Regular.coprime ..) _ (fun i _ => hp _) (raw_nonneg B hp)
    intro v _
    obtain ⟨x, rfl⟩ := PinPoint.place_surjective E v
    have t := Base.Regular.under (B := B) le (x.place E)
    rw [PinPoint.restrict_place] at t
    change (B.place E (x.place E)).twist (p.down E (x.place E)) ≤ _
    rw [(h.mono le).down, ← h.down x]
    exact (show (B.place E _).twist _ ≤ (B.place F _).twist _ from t _ (hp _)).trans
      (raw_term B _ _ hp)

  by_contra ne
  have lt : (pinLineRaw B E p).deg < (pinLineRaw B F p).deg :=
    Form.deg_lt_of_lt (show _ < pinLineRaw B F p from lt_of_le_of_ne k ne)
  rw [raw_deg B h,raw_deg B (h.mono le)] at lt
  exact lt_irrefl _ lt

private lemma raw_through (h : p.Through F) (le : F ≤ E) :
    pinLineRaw B E p = pinLineRaw B F p := by
  let q := p ⊔ 0
  have k : q.Through F := h.sup Pin.through_zero
  have m := raw_pos B (k.sub h) le (sub_nonneg.mpr le_sup_left)
  have n := raw_pos B k le le_sup_right
  apply add_right_cancel (b := pinLineRaw B E (q-p))
  rw [← raw_add,m,← raw_add,add_sub_cancel,n]

lemma pinLine_through (h : p.Through F) : pinLine B p = pinLineRaw B F p := by
  unfold pinLine
  generalize_proofs k
  exact (raw_through B k.choose_spec (le_sup_left (b := F))).symm.trans
    (raw_through B h le_sup_right)

lemma pinLine_sum (h : p.Through F) :
    pinLine B p = ∑ v ∈ (p.down F).support, (B.place F v).twist (p.down F v) :=
  pinLine_through B h

lemma pinLine_deg (p : Pin) : (pinLine B p).deg = Pin.width p :=
  raw_deg B p.eventually_through.exists.choose_spec

lemma pinLine_add (p q : Pin) : pinLine B (p+q) = pinLine B p + pinLine B q := by
  obtain ⟨F,h,k⟩ := (p.eventually_through.and q.eventually_through).exists
  rw [pinLine_through B h,pinLine_through B k,pinLine_through B (h.add k),raw_add]

lemma pinLine_zero : pinLine B 0 = 0 := by simpa using pinLine_add B 0 0

def pinLineHom : Pin →+ B.R.Twist where
  toFun := pinLine B
  map_zero' := pinLine_zero B
  map_add' := pinLine_add B

lemma pinLine_neg (p : Pin) : pinLine B (-p) = -pinLine B p := map_neg (pinLineHom B) p

lemma pinLine_sub (p q : Pin) : pinLine B (p-q) = pinLine B p - pinLine B q :=
  map_sub (pinLineHom B) p q


omit [B.Regular] in
lemma pinLine_nonneg (hp : 0 ≤ p) : 0 ≤ pinLine B p := raw_nonneg B hp

lemma pinLine_mono : Monotone (pinLine B) := fun _ _ h => by
  rw [← sub_nonneg,← pinLine_sub]
  exact pinLine_nonneg B (sub_nonneg.mpr h)

lemma pinLine_stud (F : LField) (v : Place F) (d : ℝ) :
    pinLine B (d • Pin.stud F v) = (B.place F v).twist d := by
  rw [Pin.stud,← map_smul, Finsupp.smul_single, smul_eq_mul,mul_one,
    pinLine_sum B (Pin.through_up _ _),Pin.down_up]
  by_cases h : d = 0
  · simp [h,Place.twist_zero]
  · simp [h]


open scoped Ac

lemma budget_pinLine (h : p.Through F) (hp : 0 ≤ p)
    (X Y : B.R.Bundle) (f : Mor X.obj Y.obj) :
    X.Budget Y (X.map Y f) (-pinLine B p) ↔
    ∀ v ∈ (p.down F).support, ((B.place F v).reduce (-(p.down F v)) 0).map f = 0 := by
  rw [pinLine_through B h]
  have m (v) : 0 ≤ p.down F v := hp _
  constructor
  · intro h v _
    apply (Torch.ID.vanishes (A := X) (B := Y) _ (m v) _).mpr
    exact h.mono (neg_le_neg (raw_term B F v hp))
  · exact Torch.ID.vanishes_many (Base.Regular.coprime ..) f _ (fun v _ => m v)

end OAI.NumberTheory.Langlands.BlochKato.TP
