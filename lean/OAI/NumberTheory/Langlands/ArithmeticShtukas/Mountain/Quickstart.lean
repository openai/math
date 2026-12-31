module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scintilla
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Powered
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Illation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.EngineRun
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Blends
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Beacon
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Quick reseeding from scintillation
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open CategoryTheory LatticeModifications.Sweep UpperHalfPlane

variable {X Y : Dial}

namespace Adjacent

variable {ε : ℝ} {x f : X.C.Obj → ℝ}

/-- Adjust an approximation to fit the same unit bound. -/
lemma cool (p : Adjacent X ε f x) (q : Adjacent X 1 x 0) (e : 0 ≤ ε) :
    Adjacent X 1 ((ε+1)⁻¹ • f) 0 ∧ Adjacent X (ε+ε) ((ε+1)⁻¹ • f) x := by
  let g := (ε+1)⁻¹ • f
  have a := (p.trans q).smul ((ε+1)⁻¹)
  rw [abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity), smul_zero] at a
  refine ⟨a, Adjacent.trans ?_ p⟩
  intro v
  have b : f v = (ε+1)*g v := by
    unfold g
    rw [Pi.smul_apply, smul_eq_mul, ←mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [abs_sub_comm]
  change |f v - g v| ≤ _
  rw [b, add_mul, one_mul, add_sub_cancel_right, abs_mul, abs_of_nonneg e]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using to_zero_iff.mp a v) e

end Adjacent


lemma Scalary.unit_fee {F : X.C.triCat ⥤ X.C.triCat} {r : ℝ} (s : Scalary (heights X) F r)
    {x : X.C.Obj → ℝ} (charge : IsCharge (C := X.C.triCat) x)
    {k} (bound : Adjacent X k x 0) (v) :
    x (F.obj v) = r * x v := by
  apply s.charge charge
  rw [heights_one]
  exact Adjacent.to_zero_iff.mp bound

namespace Scintilla

variable {M : Type} {ε : ℝ} {x : X.C.Obj → ℝ} {y : Y.C.Obj → ℝ}
  {u : Parcel M X Y} {τ : Task M} {G : Detect.Signal.Grid} {bx by' : ℚ}

lemma save
    (h : Scintilla u G bx by' τ ε x y)
    (unit : Adjacent X 1 x 0) (e : 0 ≤ ε) :
    ∃ f, u.Flare G τ f ∧ IsCharge (C := X.C.triCat) f ∧
      Adjacent X 1 f 0 ∧ Adjacent X (ε+ε) f x := by
  obtain ⟨f, lit, cash, close⟩ := h.close
  exact ⟨_, lit.smul _, charge_smul cash _, close.cool unit e⟩

open Detect.Signal

/-- On a small calibrated T, get Quick visibility on an approximation
to the desideratum. -/
lemma quick
    (h : Scintilla u G bx by' τ ε x y)
    (unit : Adjacent X 1 x 0) (charge : IsCharge (C := X.C.triCat) x)
    {δ c : ℝ} {k : ℕ} (e : 0 ≤ ε) (ok : 8*ε ≤ δ) (cost : cost G.s ≤ c)
    (ready : G.ready (heights X)) {op} (act : op ∈ (u τ).T (τ.label + bx*τ.a))
    {m : Meter} {a b s : ℝ}
    (eng : Engine X (cashBow τ.mask op) m (u τ).rate a b s)
    (exponent : m.g ≤ G.g)
    (tiny : thresholdCost m a b ≤ 1)
    (long : thresholdCost m a b * (256 * k)^G.g ≤ 1)
    {F : X.C.triCat ⥤ X.C.triCat} (dressage : Scalary (heights X) F (u τ).rate) :
    ∃ f, Adjacent X δ f x ∧
      Quick (X.price I) (dress (cashBow τ.mask op) F dressage.exact) δ c k f := by
  obtain ⟨f, lit, cash, powered, close⟩ := h.save unit e
  refine ⟨f, close.mono (by linarith), ?_⟩
  rw [←heights_one]
  have bank := Adjacent.to_zero_iff.mp powered
  have lamp := eng.lamp dressage cash bank (lit _ _ act)
  refine lamp.quick ready (eng.socket dressage exponent) (by simpa using bank) cost long ?_
  rw [heights_one]
  let T := (dress (cashBow τ.mask op) F dressage.exact).T.obj
  have first : Adjacent X ((ε+ε)*(1+1)) (f ∘ T) (x ∘ T) := by
    intro v
    rw [mul_assoc]
    apply (close (T v)).trans
    apply mul_le_mul_of_nonneg_left _ (add_nonneg e e)
    have d := eng.drift dressage exponent (u := 1) le_rfl zero_lt_one le_rfl (by simpa) v
    rw [heights_one] at d
    simpa only [one_mul] using d.mass
  have second : Adjacent X ε (x ∘ T) x := by
    intro v
    change |x (F.obj _) - x v| ≤ _
    rw [dressage.unit_fee charge unit]
    exact h.driftX act v
  exact ((first.trans second).trans close.symm).mono (by linarith)

end Scintilla

/-! ## Getting scintillation out of cargo -/

namespace Cargo

variable {M V : Type} {X Y : Dial} {u : Parcel M X Y} {t : Terms M V}
  {x : V → X.C.Obj → ℝ} {y : V → Y.C.Obj → ℝ}

lemma scintilla (cargo : Cargo u t x y) {ε k : ℝ} (e : 0 < ε)
    {τ : Task M} (mem : τ ∈ t.domain)
    {U bx by'}
    (dx : u.XDrops U (t.slice τ.mask τ.label) bx)
    (dy : u.YDrops U (t.slice τ.mask τ.label) by')
    (hk : 0 ≤ k)
    (tiny : Quench t.deg U (fun _ => k*2) (ε/2) τ.a)
    {w} (ok : w ∈ t.ok) (xb : Adjacent X k (x w) 0) (yb : Adjacent Y k (y w) 0)
    (average : ∃ v ∈ t.ok, t.avg τ.mask w v ∧ Adjacent X (ε/2) (x v) (x w))
    (light : ∃ v ∈ t.ok, v ∈ t.light ∧ IsCharge (C := X.C.triCat) (x v) ∧
      Adjacent X ε (x v) (x w)) :
    Scintilla u t.grid bx by' τ ε (x w) (y w) where
  driftX h :=
    Adjacent.mono
      ((cargo.xSpire _ _ _ ok).drift dx hk (Adjacent.to_zero_iff.mp xb)
        ⟨mem, rfl, rfl⟩ tiny h) (half_le_self e.le)
  driftY h := by
    obtain ⟨v, ov, avg, near⟩ := average
    refine Adjacent.mono (Adjacent.trans ?_ near) (add_halves ε).le
    exact (cargo.ySpire _ _ _ ok ov avg).drift dy hk (Adjacent.to_zero_iff.mp yb)
      ⟨mem, rfl, rfl⟩ tiny h
  close := by
    obtain ⟨v, ov, ol, cash, near⟩ := light
    exact ⟨_, cargo.flare mem ov ol, cash, near⟩

end Cargo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
