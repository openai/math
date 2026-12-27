module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-! # Relations between shifts at different places -/

public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith

variable (A : Arith.{u}) [Shifts A] {F E : Level} {P Q : Pole} {a : ℝ}

lemma depth_mono (p : 0 ≤ P) (hp : P.IsPin) (hq : Q.IsPin) (h : P ≤ Q) :
    A.depth P ≤ A.depth Q := by
  have e := A.depth_inf p hp (p.trans h) hq
  rw [inf_eq_left.mpr h] at e
  exact (Depth.le_def ..).mpr (sup_eq_left.mp e.symm)

lemma depth_le_depth (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) :
    A.depth P ≤ A.depth Q ↔ P ≤ Q := by
  refine ⟨fun h => ?_, A.depth_mono p hp hq⟩
  have e : A.depth (P ⊓ Q) = A.depth P := by
    apply Depth.ext
    rw [A.depth_inf p hp q hq, sup_eq_left.mpr ((Depth.le_def ..).mp h)]
  refine inf_eq_left.mp (Pole.eq_of_le_of_width_ge inf_le_left ?_)
  rw [← A.depth_cost p hp, ← A.depth_cost (le_inf p q) (hp.inf hq), e]

lemma depth_coprm (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) (h : P ⊓ Q = 0) :
    (A.depth P).Coprm (A.depth Q) := by
  rw [Depth.Coprm, ← A.depth_inf p hp q hq, h, depth_zero, Depth.zero_sub]

lemma depth_sum {ι : Type*} {s : Finset ι} {f : ι → Pole}
    (p : ∀ i ∈ s, 0 ≤ f i) (hp : ∀ i ∈ s, (f i).IsPin) :
    A.depth (∑ i ∈ s, f i) = ∑ i ∈ s, A.depth (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.forall_mem_insert] at p hp
    rw [Finset.sum_insert h, Finset.sum_insert h,
        A.depth_add p.1 hp.1 (Finset.sum_nonneg p.2) (Pole.IsPin.sum hp.2), ih p.2 hp.2]

private lemma le_iff (hp : P.IsPin) (hp' : P.AtLevel F)
    (hq : Q.IsPin) (hq' : Q.AtLevel F) :
    P ≤ Q ↔ ∀ v, P.down F v ≤ Q.down F v := by
  refine ⟨fun h v => by rw [Pole.down_eq, Pole.down_eq]; exact h _, fun h => ?_⟩
  rintro (x|z)
  · simpa only [hp'.down_res, hq'.down_res] using h (x.res F)
  · exact le_of_eq ((hp z).trans (hq z).symm)

lemma shiftAt_le_depth (p : 0 ≤ P) (hp : P.IsPin) (hp' : P.AtLevel F) (v : Place F) (s : ℝ) :
    A.shiftAt F v s ≤ A.depth P ↔ s ≤ P.down F v := by
  rcases le_total s 0 with h|h
  · rw [Shift.of_nonpos _ h]
    exact iff_of_true (Depth.nonneg _) (h.trans (Pole.down_nonneg p _))
  have hq := (Cell.isPin_place F v).smul s
  rw [← A.depth_place F v h,
      A.depth_le_depth (smul_nonneg h (Cell.pole_nonneg _)) hq p hp,
      le_iff (F := F) hq ((Cell.atLevel _).smul _) hp hp']
  simp only [Pole.down_smul, Pole.down_place]
  constructor
  · intro hf; simpa using hf v
  · intro hf w
    split_ifs with hw
    · simpa [hw] using hf
    · simpa using Pole.down_nonneg p w

lemma shiftAt_coprm_depth (p : 0 ≤ P) (hp : P.IsPin) (hp' : P.AtLevel F)
    {v : Place F} (h : P.down F v = 0) (s : ℝ) :
    (A.shiftAt F v s).Coprm (A.depth P) := by
  rcases le_total s 0 with hs|hs
  · rw [Shift.of_nonpos _ hs]; simp
  have q := smul_nonneg hs (Cell.pole_nonneg (Cell.place F v))
  have hq := (Cell.isPin_place F v).smul s
  have hq' : (s • (Cell.place F v).pole).AtLevel F := (Cell.atLevel _).smul _
  rw [← A.depth_place F v hs]
  refine A.depth_coprm q hq p hp (le_antisymm ?_ (le_inf q p))
  rw [le_iff (hq.inf hp) (hq'.inf hp') Pole.IsPin.zero (Pole.AtLevel.zero _)]
  intro w
  rw [Pole.down_inf, Pole.down_smul, Pole.down_place, Pole.down_zero]
  split_ifs with hw
  · exact inf_le_of_right_le (le_of_eq (hw ▸ h))
  · rw [mul_zero]; exact inf_le_left

lemma shiftAt_le (h : F ≤ E) (v : Place E) (s : ℝ) :
    A.shiftAt E v s ≤ A.shiftAt F (Level.below h v) s := by
  rcases le_total s 0 with hs|hs
  · rw [Shift.of_nonpos _ hs]; exact Depth.nonneg _
  let w := Level.below h v
  have hp' : (Cell.place F w).pole.AtLevel F := Cell.atLevel _
  rw [← A.depth_place F w hs,
      A.shiftAt_le_depth (smul_nonneg hs (Cell.pole_nonneg _)) ((Cell.isPin_place F w).smul _)
        ((hp'.mono h).smul _), Pole.down_smul, hp'.down_of_le h, Pole.down_place]
  simp [w]

lemma shiftAt_le_shiftBase (F : Level) (v : Place F) (s : ℝ) :
    A.shiftAt F v s ≤ A.shiftBase (v.below ℚ) s := by
  rcases le_total s 0 with hs|hs
  · rw [Shift.of_nonpos _ hs]; exact Depth.nonneg _
  rw [← A.depth_base _ hs,
      A.shiftAt_le_depth (smul_nonneg hs (Pole.atBase_nonneg _)) ((Pole.isPin_atBase _).smul _)
        ((Pole.atLevel_atBase _ _).smul _), Pole.down_smul, Pole.down_atBase]
  simp

lemma shiftAt_le_shiftP (F : Level) (v : FPlace F) (s : ℝ) :
    A.shiftAt F (.finite v) s ≤ A.shiftP v.p s := by
  have h : (Place.finite v).below ℚ = Place.finite (ratPlace v.p) :=
    congrArg Place.finite v.below_rat
  unfold shiftP
  rw [← h]
  exact A.shiftAt_le_shiftBase ..

lemma shiftAt_coprm (F : Level) {v w : Place F} (h : v ≠ w) :
    (A.shiftAt F v).Coprm (A.shiftAt F w) := by
  intro s t
  rcases le_total t 0 with ht|ht
  · rw [Shift.of_nonpos _ ht]; simp
  rw [← A.depth_place F w ht]
  apply A.shiftAt_coprm_depth (smul_nonneg ht (Cell.pole_nonneg _))
      ((Cell.isPin_place F w).smul _) (F := F) ((Cell.atLevel _).smul _)
  simp [Pole.down_place, h]

lemma shiftAt_finite_coprm (F : Level) {v w : FPlace F} (h : v ≠ w) :
    (A.shiftAt F (.finite v)).Coprm (A.shiftAt F (.finite w)) :=
  A.shiftAt_coprm F (mt Place.finite.inj h)

lemma shiftBase_coprm {v w : Place ℚ} (h : v ≠ w) :
    (A.shiftBase v).Coprm (A.shiftBase w) := by
  intro s t
  rcases le_total s 0 with hs|hs
  · rw [Shift.of_nonpos _ hs]; simp
  rcases le_total t 0 with ht|ht
  · rw [Shift.of_nonpos _ ht]; simp
  have p := smul_nonneg hs (Pole.atBase_nonneg v)
  have q := smul_nonneg ht (Pole.atBase_nonneg w)
  rw [← A.depth_base _ hs, ← A.depth_base _ ht]
  refine A.depth_coprm p ((Pole.isPin_atBase _).smul _) q ((Pole.isPin_atBase _).smul _)
      (le_antisymm ?_ (le_inf p q))
  rintro (x|z)
  · simp only [Pole.inf_apply, Pole.smul_apply, Pole.atBase_inl, Pole.zero_apply]
    by_cases hx : x.base = v
    · simp [hx, h]
    · rw [_root_.ite_eq_right hx, mul_zero]; exact inf_le_left
  · simp

lemma shiftP_coprm {p q : Nat.Primes} (h : p ≠ q) :
    (A.shiftP p).Coprm (A.shiftP q) :=
  A.shiftBase_coprm (fun e => h (Place.finite.inj e))

lemma shiftAt_coprm_shiftP (F : Level) {v : FPlace F} {p : Nat.Primes} (h : v.p ≠ p) :
    (A.shiftAt F (.finite v)).Coprm (A.shiftP p) :=
  fun s t => (A.shiftP_coprm h s t).of_le_left (A.shiftAt_le_shiftP F v s)

lemma depth_eq_sum (p : 0 ≤ P) (hp : P.IsPin) (hp' : P.AtLevel F)
    (S : Finset (Place F)) (hS : ∀ v, v ∉ S → P.down F v = 0) :
    A.depth P = ∑ v ∈ S, A.shiftAt F v (P.down F v) := by
  classical
  let f := fun v => P.down F v • (Cell.place F v).pole
  have pf : ∀ v ∈ S, 0 ≤ f v := fun v _ => smul_nonneg (Pole.down_nonneg p v) (Cell.pole_nonneg _)
  have hf : ∀ v ∈ S, (f v).IsPin := fun v _ => (Cell.isPin_place F v).smul _
  have hQ := Pole.IsPin.sum hf
  have hQ' : (∑ v ∈ S, f v).AtLevel F := Pole.AtLevel.sum fun _ _ => (Cell.atLevel _).smul _
  have e (w) : (∑ v ∈ S, f v).down F w = P.down F w := by
    simp [f, Pole.down_place, Finset.sum_ite_eq]
    exact fun h => (hS w h).symm
  have eq : P = ∑ v ∈ S, f v := by
    rw [le_antisymm_iff, le_iff hp hp' hQ hQ', le_iff hQ hQ' hp hp']
    simp [e]
  calc
    _ = A.depth (∑ v ∈ S, f v) := congrArg A.depth eq
    _ = _ := by
      rw [A.depth_sum pf hf]
      exact Finset.sum_congr rfl fun v _ => A.depth_place F v (Pole.down_nonneg p v)

open scoped Classical in
private lemma split {u : Shift A} (S : Finset (Place F)) (hP : P.IsPin) (hP' : P.AtLevel F)
    (hS : ∀ v, P.down F v = if v ∈ S then 1 else 0)
    (hu : ∀ s : ℝ, 0 ≤ s → A.depth (s • P) = u s) (s : ℝ) :
    ∑ v ∈ S, A.shiftAt F v s = u s := by
  classical
  rcases le_total s 0 with hs|hs
  · simp [Shift.of_nonpos _ hs]
  have hp : 0 ≤ P := by
    rw [le_iff Pole.IsPin.zero (Pole.AtLevel.zero _) hP hP']
    simp only [Pole.down_zero, hS]
    intro
    split <;> simp
  rw [← hu s hs, A.depth_eq_sum (smul_nonneg hs hp) (hP.smul s) (hP'.smul s) S]
  · refine Finset.sum_congr rfl fun v hv => ?_
    simp [hS, hv]
  · intro v hv; simp [hS, hv]

lemma sum_shiftAt (h : F ≤ E) (v : Place F) (S : Finset (Place E))
    (hS : ∀ w, w ∈ S ↔ Level.below h w = v) (s : ℝ) :
    ∑ w ∈ S, A.shiftAt E w s = A.shiftAt F v s := by
  have hp' : (Cell.place F v).pole.AtLevel F := Cell.atLevel _
  apply split A S (Cell.isPin_place F v) (hp'.mono h) _ (fun _ => A.depth_place F v)
  intro w; rw [hp'.down_of_le h]
  rw [Pole.down_place]
  classical
  exact if_congr (hS w).symm rfl rfl

lemma sum_shiftAt_eq_shiftBase (F : Level) (v : Place ℚ) (S : Finset (Place F))
    (hS : ∀ w, w ∈ S ↔ w.below ℚ = v) (s : ℝ) :
    ∑ w ∈ S, A.shiftAt F w s = A.shiftBase v s := by
  classical
  apply split A S (Pole.isPin_atBase v) (Pole.atLevel_atBase ..) _ (fun _ => A.depth_base v)
  intro w; rw [Pole.down_atBase]
  exact if_congr (hS w).symm rfl rfl

lemma sum_shiftAt_eq_shiftP (F : Level) (p : Nat.Primes) (S : Finset (FPlace F))
    (hS : ∀ v, v ∈ S ↔ v.p = p) (s : ℝ) :
    ∑ v ∈ S, A.shiftAt F (.finite v) s = A.shiftP p s := by
  classical
  rw [shiftP, ← A.sum_shiftAt_eq_shiftBase F _ (S.image Place.finite), Finset.sum_image]
  · exact fun _ _ _ _ => Place.finite.inj
  · rintro (v|v)
    · change _ ↔ Place.finite (v.below ℚ) = _
      rw [v.below_rat]
      simp [hS]
    · change _ ↔ Place.infinite _ = _
      simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith
