module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSession

/-!
# Reading the payments

Properties of the payment chit (`Session.pay`). In particular:
on the ray, two payers with same cell are indistinguishable
iff their public parameters and all tag digits visible on that ray
agree (`Session.cap_pay_eq`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
variable (s : Session a) (n : Node b.page) (t : Tags b)

theorem ext {s s' : Session a} (cell : s.cell = s'.cell)
    (cash : s.cash = s'.cash) (parent : s.parent = s'.parent) :
    s = s' :=
  Prod.ext cell (Prod.ext (Subtype.ext (J.Zed.ext cash))
    (funext fun i => Subtype.ext (J.Zed.ext (congrFun parent i))))

theorem pay_head : s.pay n t (n.date, .head) = 1 := by simp [pay, fill]

theorem pay_cash : s.pay n t (n.date, .cash) = s.cash := by simp [pay, fill]

theorem pay_foil (k) : s.pay n t (n.date, .foil k) = (t k).val.val := by simp [pay, fill]

theorem pay_other {i : Index b.page} (hi : i.1 ≠ n.date) : s.pay n t i = s.parent i :=
  ite_eq_right hi

theorem int_cash : IntK s.cash := s.2.1.val.int

theorem int_parent (i) : IntK (s.parent i) := (s.2.2 i).val.int

theorem int_pay (i) : IntK (s.pay n t i) := by
  unfold pay fill
  split
  · split
    · exact .one
    · exact s.int_cash
    · exact J.Zed.int _
    · exact .zero
  exact s.int_parent _

section
variable {s n}

theorem Fits.parent_late (h : s.Fits n) {i : Index b.page}
    (hi : n.date ≤ i.1) : s.parent i = 0 := by
  cases hp : n.prev? with
  | none => rw [h.loom hp]; rfl
  | some pair =>
    exact (h.pair hp).2.dated i (not_le.mpr ((Node.prior_lt hp).trans_le hi))

theorem Fits.dated (h : s.Fits n) : n.Dated (s.pay n t) := by
  intro i hi
  have lt : n.date < i.1 := lt_of_not_ge hi
  exact (s.pay_other n t lt.ne').trans (h.parent_late lt.le)

theorem Fits.pays_parent (h : s.Fits n) {r arm} (hr : n.prev? = some (r, arm)) :
    r.cap (s.pay n t) = s.parent := by
  funext i
  rw [Ray.cap_at]
  split
  · rename_i hs
    have lt : i.1 < n.date := lt_of_le_of_lt hs.1 (Node.prior_lt hr)
    exact s.pay_other n t lt.ne
  · rename_i hs
    exact ((h.pair hr).2 i hs).symm
end

variable {n} {r : Ray b.page}

theorem cap_at (x : Chit b.page K) {i} (hi : r.Sees i) :
    (r.cap x) i = x i := by rw [Ray.cap_at, ite_eq_left hi]

theorem cap_pay_head (hr : r.node = n) :
    (r.cap (s.pay n t)) (n.date, .head) = 1 := by
  subst n
  rw [cap_at, pay_head]
  exact ⟨show r.node.date ≤ _ from le_rfl, trivial⟩

theorem cap_pay_cash (hr : r.node = n) :
    (r.cap (s.pay n t)) (n.date, .cash) = s.cash := by
  subst n
  rw [cap_at, pay_cash]
  exact ⟨show r.node.date ≤ _ from le_rfl, trivial⟩

theorem cap_pay_foil (hr : r.node = n) {k} (h : dims.sees r.part k) :
    (r.cap (s.pay n t)) (n.date, .foil k) = (t k).val.val := by
  subst n
  rw [cap_at _ ((Ray.sees_foil ..).mpr h), pay_foil]

theorem cap_pay_ne (hr : r.node = n) :
    r.cap (s.pay n t) ≠ 0 :=
  fun eq => one_ne_zero ((cap_pay_head s t hr).symm.trans (congrFun eq _))

variable {s t} {t' : Tags b} {s' : Session a}

theorem pay_congr {i} (h : ∀ k, tagAt n.date i = some k → t k = t' k) :
    s.pay n t i = s.pay n t' i := by
  rcases i with ⟨j, d⟩
  unfold pay fill
  split
  · rename_i e
    change j = n.date at e
    subst j
    cases d <;> try rfl
    rename_i k
    exact congrArg (fun z : b.cup.set => z.val.val) (h k (tagAt_foil ..))
  rfl

theorem cap_pay_congr (hr : r.node = n)
    (h : ∀ k, dims.sees r.part k → t k = t' k) :
    r.cap (s.pay n t) = r.cap (s.pay n t') := by
  subst n
  funext i
  rw [Ray.cap_at, Ray.cap_at]
  split
  · rename_i hi
    apply pay_congr
    intro k hk
    exact h _ (by have h := hi.2; rw [hk] at h; exact h)
  rfl

/-- Agreement on overlapping views implies agreement on the public part. -/
theorem public_of_overlap {r' : Ray b.page}
    (h : s.Fits n) (h' : s'.Fits n)
    (hr : r.node = n) (hr' : r'.node = n)
    (cell : s.cell = s'.cell)
    (agree : ∀ i, r.Sees i → r'.Sees i → s.pay n t i = s'.pay n t' i) :
    s = s' := by
  refine ext cell ?_ (funext fun i => ?_)
  · rw [← pay_cash s n t, ← pay_cash s' n t']
    apply agree <;>
      simp [Ray.Sees, Node.Live, hr, hr', tagAt, held]
  rcases lt_or_ge i.1 n.date with lt|le
  · rw [← pay_other s n t lt.ne, ← pay_other s' n t' lt.ne]
    exact agree _ (Ray.sees_earlier (by rwa [hr]))
      (Ray.sees_earlier (by rwa [hr']))
  · rw [h.parent_late le, h'.parent_late le]

theorem cap_pay_eq
    (h : s.Fits n) (h' : s'.Fits n)
    (hr : r.node = n)
    (cell : s.cell = s'.cell) :
    r.cap (s.pay n t) = r.cap (s'.pay n t') ↔
      s = s' ∧ ∀ k, dims.sees r.part k → t k = t' k := by
  constructor
  · intro eq
    constructor
    · refine public_of_overlap (t := t) (t' := t') h h' hr hr cell fun i hi _ => ?_
      rw [← cap_at (s.pay n t) hi, eq, cap_at _ hi]
    intro k hk
    apply Subtype.ext
    apply J.Zed.ext
    rw [← cap_pay_foil s t hr hk, ← cap_pay_foil s' t' hr hk, eq]
  · rintro ⟨rfl,hk⟩
    exact cap_pay_congr hr hk

open scoped ZoomCalc.Tablet
variable {A R : Type} [Reps A R] {U : Set A} {S : A → Session a} {T : A → Tags b}

theorem lifts_cell (h : LiftsOn S U) : LiftsOn (fun z => (S z).cell) U := h.fst

theorem lifts_cash (h : LiftsOn S U) : LiftsOn (fun z => (S z).cash) U :=
  J.Zed.lifts_val_iff.mpr h.snd.fst.val

theorem lifts_parent (h : LiftsOn S U) : LiftsOn (fun z => (S z).parent) U :=
  .pi fun i => J.Zed.lifts_val_iff.mpr (h.snd.snd.apply i).val

theorem lifts_pay (n) (h : LiftsOn S U) (k : LiftsOn T U) :
    LiftsOn (fun z => (S z).pay n (T z)) U := by
  apply LiftsOn.pi
  intro i
  by_cases hi : i.1 = n.date
  · simp only [pay, fill, ite_eq_left hi]
    cases i.2 <;> try exact .const _
    · exact lifts_cash h
    · rename_i tag
      exact J.Zed.lifts_val_iff.mpr (k.apply tag).val
  · simp only [pay_other _ _ _ hi]
    exact (lifts_parent h).apply i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session
