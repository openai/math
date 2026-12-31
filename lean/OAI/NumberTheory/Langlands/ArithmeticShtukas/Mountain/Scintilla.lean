module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Terms
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Blends
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Approximate brilliance and fee drift at a task

Visibility may initially not cover an entire fee reading (e.g.
weight not confined to a fixed compact). We can instead use visibility
on arbitrarily good approximations, negotiating the task only
after the desired accuracy is declared.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications.Sweep Filter UpperHalfPlane

/-- `Adjacent X ε f g`: difference in dual fee norm at most ε. -/
def Adjacent (X : Dial) (ε : ℝ) (f g : X.C.Obj → ℝ) : Prop :=
  ∀ v, |f v - g v| ≤ ε * (X.price I).mass v

variable {M : Type} {X Y : Dial}

structure Scintilla (u : Parcel M X Y) (G : Detect.Signal.Grid) (bx by' : ℚ)
    (τ : Task M) (ε : ℝ) (x : X.C.Obj → ℝ) (y : Y.C.Obj → ℝ) : Prop where
  driftX {op} : op ∈ (u τ).T (τ.label + bx*τ.a) →
    Adjacent X ε (fun v => (u τ).rate * x (op.tgt.ob v)) x
  driftY {op} : op ∈ (u τ).S (τ.label + by'*τ.a) →
    Adjacent X ε (fun v => (u τ).rate * y (op.tgt.ob v)) x
  close : ∃ f, u.Flare G τ f ∧ IsCharge (C := X.C.triCat) f ∧ Adjacent X ε f x

def Scintillates (u : Parcel M X Y) (G : Detect.Signal.Grid) (bx by' : ℚ)
    (L : Filter (Task M)) (x : X.C.Obj → ℝ) (y : Y.C.Obj → ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ τ in L, Scintilla u G bx by' τ ε x y

namespace Adjacent

variable {ε δ : ℝ} {f g h k : X.C.Obj → ℝ}

lemma refl (f : X.C.Obj → ℝ) : Adjacent X 0 f f :=
  fun _ => by simp

lemma symm (p : Adjacent X ε f g) : Adjacent X ε g f :=
  fun v => by rw [abs_sub_comm]; exact p v

lemma mono (p : Adjacent X ε f g) (le : ε ≤ δ) : Adjacent X δ f g :=
  fun v => (p v).trans (mul_le_mul_of_nonneg_right le (Price.mass_nonneg ..))

lemma trans (p : Adjacent X ε f g) (q : Adjacent X δ g h) :
    Adjacent X (ε+δ) f h := by
  intro v
  rw [add_mul]
  exact (abs_sub_le _ (g v) _).trans (add_le_add (p v) (q v))

lemma add (p : Adjacent X ε f g) (q : Adjacent X δ h k) :
    Adjacent X (ε+δ) (f+h) (g+k) := by
  intro v
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (p v) (q v))

lemma smul (p : Adjacent X ε f g) (c : ℝ) :
    Adjacent X (|c| * ε) (c • f) (c • g) := by
  intro v
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (p v) (abs_nonneg _)

lemma to_zero_iff :
    Adjacent X ε f 0 ↔ ∀ v, |f v| ≤ ε * (X.price I).mass v := by
  simp [Adjacent]

end Adjacent

variable {ε δ : ℝ} {u : Parcel M X Y} {G : Detect.Signal.Grid} {bx by' : ℚ}
  {τ : Task M} {L : Filter (Task M)}
  {x x' : X.C.Obj → ℝ} {y y' : Y.C.Obj → ℝ}

namespace Scintilla

lemma mono (p : Scintilla u G bx by' τ ε x y) (le : ε ≤ δ) :
    Scintilla u G bx by' τ δ x y where
  driftX h := (p.driftX h).mono le
  driftY h := (p.driftY h).mono le
  close := by
    obtain ⟨f, flare, charge, err⟩ := p.close
    exact ⟨f, flare, charge, err.mono le⟩

lemma add (p : Scintilla u G bx by' τ ε x y)
    (q : Scintilla u G bx by' τ δ x' y') :
    Scintilla u G bx by' τ (ε+δ) (x+x') (y+y') where
  driftX h v := by
    simp only [Pi.add_apply, mul_add]
    exact ((p.driftX h).add (q.driftX h)) v
  driftY h v := by
    simp only [Pi.add_apply, mul_add]
    exact ((p.driftY h).add (q.driftY h)) v
  close := by
    obtain ⟨f, a, b, c⟩ := p.close
    obtain ⟨f', a', b', c'⟩ := q.close
    refine ⟨_, a.add a', ?_, c.add c'⟩
    intro _ _ _ e
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, b e, b' e, add_add_add_comm]

lemma charge_smul (hy : IsCharge (C := Y.C.triCat) y) (c : ℝ) :
    IsCharge (C := Y.C.triCat) (c • y) := by
  intro _ _ _ e
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hy e, smul_add]

lemma smul (p : Scintilla u G bx by' τ ε x y) (c : ℝ) :
    Scintilla u G bx by' τ (|c| * ε) (c • x) (c • y) where
  driftX h v := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact ((p.driftX h).smul c) v
  driftY h v := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact ((p.driftY h).smul c) v
  close := by
    obtain ⟨f, a, b, e⟩ := p.close
    exact ⟨_, a.smul c, charge_smul b c, e.smul c⟩

lemma zero : Scintilla u G bx by' τ 0 0 0 where
  driftX _ _ := by simp
  driftY _ _ := by simp
  close := ⟨0, Parcel.Flare.zero, fun _ _ _ _ => by simp, Adjacent.refl _⟩

end Scintilla


namespace Scintillates

lemma add (p : Scintillates u G bx by' L x y) (q : Scintillates u G bx by' L x' y') :
    Scintillates u G bx by' L (x+x') (y+y') := by
  intro ε hε
  filter_upwards [p _ (half_pos hε), q _ (half_pos hε)] with i small tiny
  exact (small.add tiny).mono (add_halves ε).le

lemma zero : Scintillates u G bx by' L 0 0 :=
  fun _ hε => .of_forall fun _ => Scintilla.zero.mono hε.le

lemma smul (p : Scintillates u G bx by' L x y) (c : ℝ) :
    Scintillates u G bx by' L (c • x) (c • y) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_smul]
    exact zero
  intro ε hε
  filter_upwards [p _ (div_pos hε (abs_pos.mpr hc))] with i tiny
  exact (tiny.smul c).mono (mul_div_cancel₀ _ (abs_pos.mpr hc).ne').le

lemma sum {ι : Type*} (s : Finset ι)
    {f : ι → X.C.Obj → ℝ} {g : ι → Y.C.Obj → ℝ}
    (h : ∀ i ∈ s, Scintillates u G bx by' L (f i) (g i)) :
    Scintillates u G bx by' L (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s h' ih =>
    rw [Finset.sum_insert h', Finset.sum_insert h']
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Scintillates

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
