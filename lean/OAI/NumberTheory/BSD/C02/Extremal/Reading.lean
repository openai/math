module

public import OAI.NumberTheory.HeckeWeil.G.Probe
public import OAI.NumberTheory.HeckeWeil.AR.Reval
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
import OAI.NumberTheory.HeckeWeil.G.Lens

/-!
# Probe readings

To test trivial center it suffices to rule out nontrivial length
variation between two probe readings averaging out to the original.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Extremal

open HeckeWeil HeckeWeil.AR HeckeWeil.G HeckeWeil.G.Optics
open MeasureTheory Set

variable {F : Frame}

@[expose] public section

/-- A reading in another web with calls dominated up to factor two. -/
structure Reading (W : Web F) [Lat W] where
  Y : Web F
  [lat : Lat Y]
  [tight : AllTight Y]
  f {A : F} : W A → Y A
  continuous (A : F) : Continuous (f (A := A))
  map_ten {A B : F} (x : W A) (y : W B) : f (x ⊗ᵍ y) = f x ⊗ᵍ f y
  map_zero (A : F) : f (0 : W A) = 0
  map_shift {A : F} (x : W A) (t : ℝ) : f (shift x t) = shift (f x) t
  map_inf {A : F} (x y : W A) : f (x ⊓ y) = f x ⊓ f y
  map_sup {A : F} (x y : W A) : f (x ⊔ y) = f x ⊔ f y
  call_le {A : F} (x y : W A) (s : ℝ) : call (f x) (f y) s ≤ 2 * call x y s

attribute [instance] Reading.lat Reading.tight

variable {W : Web F} [Lat W]

def Reading.Probed (R : Reading W) : Prop :=
  ∃ (A : F) (y z : W A) (M : ℝ), 0 < M ∧
    ∀ {B : F} (x : W B), M * len (R.f x) = probe y z x

def Reading.id (W : Web F) [Lat W] [AllTight W] : Reading W where
  Y := W
  f x := x
  continuous _ := continuous_id
  map_ten _ _ := rfl
  map_zero _ := rfl
  map_shift _ _ := rfl
  map_inf _ _ := rfl
  map_sup _ _ := rfl
  call_le x y s := by linarith [call_nonneg x y s]

lemma Reading.mono (R : Reading W) {A : F} : Monotone (R.f (A := A)) :=
  fun _ _ h => inf_eq_left.mp ((R.map_inf ..).symm.trans (congrArg R.f (inf_eq_left.mpr h)))

end

section Combine

def budget {X : Type*} [BT X] (x y : X) (s : ℝ) : ℝ :=
  2 * (call x y s + call y x s)

lemma budget_int {X : Type*} [BT X] [LawTheory X] (x y : X) :
    Integrable (budget x y) (volume.restrict (Ioi 0)) :=
  ((integrableOn_call ..).integrable.add (integrableOn_call ..).integrable).const_mul _

lemma dist_budget {X : Type*} [BT X] [LawTheory X] (x y : X) :
    dist x y ^ 2 = ∫ s in Ioi 0, budget x y s := by
  rw [← area_bt, area]
  exact (integral_const_mul _ _).symm


public lemma dist_combine
    {X : Type*} [BT X] [LawTheory X]
    {Y : Type*} [BT Y] [LawTheory Y]
    {Z : Type*} [BT Z] [LawTheory Z]
    {p q r : ℝ} {x x' : X} {y y' : Y} {z z' : Z}
    (h : ∀ s, p * call x x' s + q * call y y' s ≤ r * call z z' s)
    (h' : ∀ s, p * call x' x s + q * call y' y s ≤ r * call z' z s) :
    p * dist x x' ^ 2 + q * dist y y' ^ 2 ≤ r * dist z z' ^ 2 := by
  rw [dist_budget, dist_budget, dist_budget, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  have ix := (budget_int x x').const_mul p
  have iy := (budget_int y y').const_mul q
  rw [← integral_add ix iy]
  refine integral_mono (ix.add iy) ((budget_int ..).const_mul _) ?_
  intro s
  simp only [budget]
  linarith [h s, h' s]

end Combine

variable {W : Web F} [Lat W]

lemma bnd_dense [AllTight W] (A : F) : DenseRange (fun x : Bnd (W A) => x.val) := by
  intro z
  refine closure_mono (s := cappedSet _) ?_ (bt_tight z)
  exact fun x hx => ⟨⟨x, hx⟩, rfl⟩

variable [RevalAPI.{1}] [DisplAPI.{1}] [AllTight W]

lemma reading_node (p : prism W)
    (h : ∀ {A : F} (x y : Bnd (W A)) s,
      call (see p x) (see p y) s ≤ 2 * call x.val y.val s) :
    ∃ R : Reading W, ∀ {A : F} (x : Bnd (W A)), len (R.f x.val) = p.val A x := by
  have lip {A : F} (x y : Bnd (W A)) :
      dist (see p x) (see p y) ≤ (2 : NNReal) * dist x.val y.val := by
    rw [NNReal.coe_ofNat]
    have H : 1 * dist (see p x) (see p y) ^ 2 + 0 * dist x.val y.val ^ 2 ≤
        2 * dist x.val y.val ^ 2 :=
      dist_combine (fun s => by simpa using h x y s) (fun s => by simpa using h y x s)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  choose f _ e using fun A => Optics.extend (bnd_dense A) (see p) 2 lip
  refine ⟨{ Y := web p
            f := fun {A} => f A
            continuous := fun A => (f A).continuous
            map_ten := ?_
            map_zero := ?_
            map_shift := ?_
            map_inf := ?_
            map_sup := ?_
            call_le := ?_ }, ?_⟩
  · intro A B x y
    induction x using (bnd_dense (W := W) A).induction_on
    · apply isClosed_eq <;> fun_prop
    rename_i x
    induction y using (bnd_dense (W := W) B).induction_on
    · apply isClosed_eq <;> fun_prop
    rename_i y
    rw [e, e, ← seeTen]
    exact e _ (cappedTen x y)
  · exact fun A => (e A 0).trans (seeZero p)
  · intro A x t
    induction x using (bnd_dense (W := W) A).induction_on
    · apply isClosed_eq <;> fun_prop
    rename_i x
    rw [e, ← seeShift]
    exact e A (shift x t)
  · intro A x y
    induction x, y using (bnd_dense (W := W) A).induction_on₂
    · apply isClosed_eq <;> fun_prop
    rename_i x y
    rw [e, e, ← seeInf]
    exact e A (x ⊓ y)
  · intro A x y
    induction x, y using (bnd_dense (W := W) A).induction_on₂
    · apply isClosed_eq <;> fun_prop
    rename_i x y
    rw [e, e, ← seeSup]
    exact e A (x ⊔ y)
  · intro A x y s
    induction x, y using (bnd_dense (W := W) A).induction_on₂
    · apply isClosed_le <;> fun_prop
    rw [e, e]
    exact h ..
  · exact fun x => (congrArg len (e _ x)).trans (seeLen p x)

lemma reading_probe {A : F} {y z y' z' : W A} {M : ℝ}
    (hM : 0 < M) (h : y ≤ z) (h' : y' ≤ z') (m : len z - len y = M)
    (avg : ∀ {B : F} (x : W B), probe y z x + probe y' z' x = 2 * M * len x) :
    ∃ R : Reading W, ∀ {B : F} (x : W B), M * len (R.f x) = probe y z x := by
  let φ : Hue W := fun _ x => probe y z x.val
  have n : Node φ (len z - len y) :=
    { mono := fun _ _ _ g => probe_mono h g
      modular := fun x u => probe_modular y z x.val u.val
      zero := fun _ => probe_zero y z
      shift := fun x => probe_shift y z x.val
      act := fun g x => probe_act y z g x.val
      ten := fun x u => probe_ten y z x.val u.val }
  let p : prism W := ⟨M⁻¹ • φ, by
    simpa [prism, m, hM.ne'] using n.smul (inv_nonneg.mpr hM.le)⟩
  have e {B : F} (x : Bnd (W B)) : M * p.val B x = probe y z x.val :=
    mul_inv_cancel_left₀ hM.ne' _
  have pc {B : F} (x u : Bnd (W B)) (s : ℝ) :
      call (see p x) (see p u) s ≤ 2 * call x.val u.val s := by
    let w := u ⊓ shift x s
    have g : probe y' z' w.val ≤ probe y' z' u.val := probe_mono h' inf_le_left
    rw [show call (see p x) (see p u) s = _ from readCall p x u s]
    change p.val B u - p.val B w ≤ 2 * (len u.val - len w.val)
    apply (mul_le_mul_iff_right₀ hM).mp
    linarith [e u, e w, avg u.val, avg w.val]
  obtain ⟨R, r⟩ := reading_node p pc
  refine ⟨R, ?_⟩
  intro B x
  induction x using (bnd_dense (W := W) B).induction_on
  · have := R.continuous B
    unfold probe coupling
    apply isClosed_eq <;> fun_prop
  rename_i x
  rw [r x, e]

/-- Use the two normalized probes of PureLens.probe_product.
If paired probe readings always preserve lengths, centering follows. -/
public lemma center_by_readings
    (h : ∀ R S : Reading W, R.Probed → S.Probed →
      (∀ {A : F} (x : W A), len (R.f x) + len (S.f x) = 2 * len x) →
      ∀ {A : F} (x : W A), len (R.f x) = len x) :
    TrivialCenter W := by
  constructor
  intro A
  suffices H : ∀ x : W A, probe 0 x x = len x ^ 2 by
    intro x hx
    have p := H x
    rw [probe, coupling, Web.ten_zero, dist_origin_left, dist_origin_left, hx] at p
    unfold Center
    linarith
  intro x
  suffices bnd : ∀ y : W A, Capped y → probe 0 y y = len y ^ 2 by
    induction x using (bnd_dense (W := W) A).induction_on
    · unfold probe coupling
      apply isClosed_eq <;> fun_prop
    · exact bnd _ (Bnd.capped _)
  rintro y ⟨a, b, ha, hb⟩
  obtain ⟨M, m⟩ := exists_gt (max 0 (max (len y - a) (b - len y)))
  rw [max_lt_iff, max_lt_iff] at m
  have f : 0 ≤ shift y (M - len y) :=
    le_shift_iff.mpr ((anchor_mono (by linarith : -(M - len y) ≤ a)).trans ha)
  have g : y ≤ shift 0 (M + len y) := hb.trans (anchor_mono (by linarith))
  have avg {B : F} (z : W B) :
      probe 0 (shift y (M - len y)) z + probe y (shift 0 (M + len y)) z =
      2 * M * len z := by
    rw [probe_end, probe_end, probe_swap 0]
    ring
  obtain ⟨R, r⟩ := reading_probe m.1 f g (by simp [len_shift, Lat.rate_one]) avg
  obtain ⟨S, s⟩ := reading_probe m.1 g f (by simp [len_shift, Lat.rate_one])
    (fun z => (add_comm ..).trans (avg z))
  have e := h R S ⟨_, _, _, _, m.1, r⟩ ⟨_, _, _, _, m.1, s⟩ (by
    intro B z
    apply mul_left_cancel₀ m.1.ne'
    rw [mul_add, r, s, avg]
    ring) y
  have u := r y
  rw [probe_end, e] at u
  linarith

end OAI.NumberTheory.BSD.C02.Extremal
