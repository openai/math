module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceGuard

/-!
# Paying by guards

Transfer of a root pole (to a switched root) can use any sharp guard.
Poles, so transfer of a depth gap d → t in depth convention
means pole x = −d → y = −t.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Spoke

open P2 P2.Rx

/-- Output pole y buys input pole x. -/
structure Buys (w : Spoke) (v : Place ℚ) (x y : ℝ) : Prop where
  pos : Guards (ofSeam w.seam)
    (ofX (max x 0 • Pole.atBase v)) (max y 0 • Pole.atBase v)
  neg : Guards (ofSeam w.seam.transpose)
    (ofX (max (-y) 0 • Pole.atBase v)) (max (-x) 0 • Pole.atBase v)

variable {w : Spoke} {v : Place ℚ} {x y x' y' : ℝ}

private lemma weaker {P : Rx}
    (h : Guards P (ofX (x • Pole.atBase v)) (y • Pole.atBase v))
    (hx : x' ≤ x) (hy : y ≤ y') :
    Guards P (ofX (x' • Pole.atBase v)) (y' • Pole.atBase v) :=
  (h.mono (smul_le_smul_of_nonneg_right hy (Pole.atBase_nonneg v))
      ((Pole.isPin_atBase v).smul _)).weaken le_rfl
    ((ofX_le_ofX ..).mpr (smul_le_smul_of_nonneg_right hx (Pole.atBase_nonneg v)))

lemma Buys.mono (h : w.Buys v x y) (hx : x' ≤ x) (hy : y ≤ y') :
    w.Buys v x' y' :=
  ⟨weaker h.pos (by gcongr) (by gcongr), weaker h.neg (by gcongr) (by gcongr)⟩

@[simp] lemma buys_zero (w : Spoke) (v) : w.Buys v 0 0 := by constructor <;> simp

lemma Buys.below (hx : x ≤ 0) (hy : 0 ≤ y) : w.Buys v x y := (buys_zero ..).mono hx hy

lemma buys_pos (hx : 0 ≤ x) (hy : 0 ≤ y) :
    w.Buys v x y ↔ Guards (ofSeam w.seam)
      (ofX (x • Pole.atBase v)) (y • Pole.atBase v) := by
  constructor
  · intro h; simpa [hx,hy] using h.pos
  intro g; constructor <;> simp [hx,hy] at *
  exact g

lemma buys_neg (hx : 0 ≤ x) (hy : 0 ≤ y) :
    w.Buys v (-x) (-y) ↔ Guards (ofSeam w.seam.transpose)
      (ofX (y • Pole.atBase v)) (x • Pole.atBase v) := by
  constructor
  · intro h; simpa [hx,hy] using h.neg
  intro g; constructor <;> simp [hx,hy] at *
  exact g

lemma buys_shiftFee (w : Spoke) (v x) : w.Buys v x (w.shiftFee v x) := by
  rcases le_or_gt x 0 with hx|hx
  · rcases (w.shiftFee_nonpos v hx).eq_or_lt with eq|neg
    · exact .below hx eq.ge
    simpa using (buys_neg (neg_nonneg.mpr hx) (neg_nonneg.mpr neg.le)).mpr
      (weaker (w.guards_revPrice v (neg_nonneg.mpr neg.le)) le_rfl (w.shiftFee_rev v neg le_rfl))
  exact (buys_pos hx.le (w.shiftFee_nonneg v hx.le)).mpr
    (weaker (w.guards_price v hx.le) le_rfl (w.price_le_shiftFee v hx))

lemma Buys.shift (h : w.shiftFee v x ≤ y) : w.Buys v x y :=
  (buys_shiftFee ..).mono le_rfl h

variable {a b : Wide.Pole (Place ℚ)}

lemma guardsBuys_pos (h : ∀ v, w.Buys v (a v) (b v)) :
    Guards (ofSeam w.seam) (ofX (Pole.uniform (a ⊔ 0))) (Pole.uniform (b ⊔ 0)) :=
  Guards.pin_uniform le_sup_right fun v _ => (h v).pos

lemma guardsBuys_neg (h : ∀ v, w.Buys v (a v) (b v)) :
    Guards (ofSeam w.seam.transpose) (ofX (Pole.uniform (-b ⊔ 0))) (Pole.uniform (-a ⊔ 0)) :=
  Guards.pin_uniform le_sup_right fun v _ => (h v).neg

end BSD.P4.Spoke

namespace BSD.P3.Stars.Aster

open P4 P2

variable {ι : Type} {A B : Aster ι GQ} {v : Place ℚ} {x y x' y' : ℝ}

structure Buys (A B : Aster ι GQ) (v : Place ℚ) (x y : ℝ) : Prop where
  same : A.root = B.root → x ≤ y
  move : A.root ≠ B.root → (B.spoke A.root).Buys v x y

lemma buys_same (e : A.root = B.root) : A.Buys B v x y ↔ x ≤ y :=
  ⟨(·.same e), fun h => ⟨fun _ => h, fun n => (n e).elim⟩⟩

lemma buys_move (n : A.root ≠ B.root) :
    A.Buys B v x y ↔ (B.spoke A.root).Buys v x y :=
  ⟨(·.move n), fun h => ⟨fun e => (n e).elim, fun _ => h⟩⟩

lemma Buys.mono (h : A.Buys B v x y) (hx : x' ≤ x) (hy : y ≤ y') :
    A.Buys B v x' y' :=
  ⟨fun e => hx.trans ((h.same e).trans hy), fun n => (h.move n).mono hx hy⟩

lemma Buys.shift (h : A.shiftFee B v x ≤ y) : A.Buys B v x y where
  same e := by rwa [shiftFee_same e] at h
  move n := by rw [shiftFee_move n] at h; exact .shift h

lemma buys_shiftFee (A B : Aster ι GQ) (v x) : A.Buys B v x (A.shiftFee B v x) :=
  .shift le_rfl

@[simp] lemma buys_zero (A B : Aster ι GQ) (v) : A.Buys B v 0 0 :=
  ⟨fun _ => le_rfl, fun _ => Spoke.buys_zero ..⟩

end BSD.P3.Stars.Aster

namespace BSD.P4.Wide

def Toll.dip (f : Toll) (x y : ℝ) : Toll where
  cost z := if z ≤ x then min (f z) y else f z
  monotone' := by
    intro a b e
    dsimp
    by_cases h : b ≤ x
    · simp only [_root_.ite_eq_left h, _root_.ite_eq_left (e.trans h)]
      exact min_le_min (f.mono e) le_rfl
    rw [_root_.ite_eq_right h]; split
    · exact min_le_of_left_le (f.mono e)
    · exact f.mono e
  unbdd_below' := by
    intro s; obtain ⟨t,ht⟩ := f.low s
    exact ⟨t,by split; exact min_le_of_left_le ht; exact ht⟩
  unbdd_above' := by
    intro s; obtain ⟨t,ht⟩ := f.high s
    obtain ⟨u,hu⟩ := exists_gt (max t x)
    exact ⟨u,by rw [_root_.ite_eq_right (not_le.mpr (lt_of_le_of_lt (le_max_right ..) hu))]
                exact ht.trans (f.mono ((le_max_left ..).trans hu.le))⟩

lemma Toll.dip_apply (f : Toll) (x y z) :
    f.dip x y z = if z ≤ x then min (f z) y else f z := rfl

namespace Fee

variable {V : Type} (f : Fee V) (a b : Pole V)

def dip : Fee V where
  get v := (f v).dip (a v) (b v)
  finite := finite_combo f.finite b.hasFiniteSupport (by
    intro v h k
    change f v 0 = 0 at h
    simp [Toll.dip_apply,h,k])

lemma dip_apply (v x) :
    f.dip a b v x = if x ≤ a v then min (f v x) (b v) else f v x := rfl

lemma dip_pay : (f.dip a b).pay a ≤ b := by intro v; simp [dip_apply]

lemma dip_cases (v x) :
    f.dip a b v x = f v x ∨ x ≤ a v ∧ f.dip a b v x = b v := by
  rw [dip_apply]
  split
  · next h =>
      rcases le_total (f v x) (b v) with k|k
      · exact .inl (min_eq_left k)
      · exact .inr ⟨h,min_eq_right k⟩
  · exact .inl rfl

end Fee

end BSD.P4.Wide

namespace BSD.P3.Stars.Aster

open P4 P2

variable {ι : Type}

def Pays (A B : Aster ι GQ) (d : Wide.Pole (Place ℚ))
    (f : Wide.Fee (Place ℚ)) : Prop :=
  ∀ v x, A.Buys B v x (f v x - d v)

lemma pays_shift (A B : Aster ι GQ) (d) :
    A.Pays B d (Wide.Fee.shift d * A.shiftFee B) := by
  intro v x
  simp only [Wide.Fee.mul_apply, Wide.Toll.mul_apply, Wide.Fee.shift_apply, Wide.Toll.shift_apply,
    add_sub_cancel_right]; exact buys_shiftFee ..

variable {A B : Aster ι GQ} {a b d : Wide.Pole (Place ℚ)} {f : Wide.Fee (Place ℚ)}

lemma Pays.dip (h : A.Pays B d f) (k : ∀ v, A.Buys B v (a v) (b v - d v)) :
    A.Pays B d (f.dip a b) := by
  intro v x
  rcases f.dip_cases a b v x with e|⟨l,e⟩
  · rw [e]; exact h v x
  · rw [e]; exact (k v).mono l le_rfl

lemma Buys.exists_pays {d : Wide.Pole (Place ℚ)} {v : Place ℚ} {x y : ℝ}
    (h : A.Buys B v x (y - d v)) :
    ∃ f, A.Pays B d f ∧ f v x ≤ y := by
  classical
  refine ⟨_, (pays_shift A B d).dip (a := Finsupp.single v x) (b := d.update v y) ?_, ?_⟩
  · intro u
    rw [Finsupp.update_apply]
    by_cases e : u = v
    · subst u; simpa
    simp [e,Finsupp.single_eq_of_ne e]
  · simp [Wide.Fee.dip_apply,Finsupp.update_apply]

end BSD.P3.Stars.Aster

end OAI.NumberTheory.BirchSwinnertonDyer
