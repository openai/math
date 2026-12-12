module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Tier
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth

/-!
# Arithmetic of tiers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

variable [M : World] [Arith M]
variable {p : ★ ℝ → Prop} {x y u H : ★ ℝ} {l : Tier}

structure HeightRange (p : ★ ℝ → Prop) : Prop where
  one : p 1
  add {x y : ★ ℝ} : p x → p y → p (x+y)
  lower {x y : ★ ℝ} : p y → 0 ≤ x → x ≤ y → p x

/-- For scalar algebra. -/
structure Sound (l : Tier) : Prop where
  wide : HeightRange l.wide
  high : HeightRange l.high
  mul {x y : ★ ℝ} : l.wide x → l.wide y → 0 ≤ x → l.wide (x*y)

/-- For polynomial estimates and geometry. -/
structure Strong (l : Tier) : Prop extends Sound l where
  mix {x y : ★ ℝ} : l.wide x → l.high y → 0 ≤ x → l.high (x*y)

namespace HeightRange

theorem zero (g : HeightRange p) : p 0 := g.lower g.one le_rfl zero_le_one

theorem max (_g : HeightRange p) (hx : p x) (hy : p y) : p (max x y) := by
  cases le_total x y with
  | inl h => rwa [max_eq_right h]
  | inr h => rwa [max_eq_left h]

theorem natCast (g : HeightRange p) (n : ℕ) : p n := by
  induction n with
  | zero => simpa using g.zero
  | succ n ih => rw [Nat.cast_succ]; exact g.add ih g.one

theorem limited (g : HeightRange p) (hx : Limited x) (hx0 : 0 ≤ x) : p x := by
  obtain ⟨n,hn⟩ := hx
  exact g.lower (g.natCast n) hx0 ((le_abs_self _).trans hn)

theorem natCast_mul (g : HeightRange p) (hx : p x) (n : ℕ) : p (n * x) := by
  induction n with
  | zero => simpa using g.zero
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact g.add ih hx

theorem limited_mul (g : HeightRange p) (hx : Limited x) (hy : p y)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) : p (x*y) := by
  obtain ⟨n,hn⟩ := hx
  exact g.lower (g.natCast_mul hy n) (mul_nonneg hx0 hy0)
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hn) hy0)

end HeightRange

theorem Sound.pow (g : Sound l) (hx : l.wide x) (hx0 : 0 ≤ x) (n : ℕ) : l.wide (x^n) := by
  induction n with
  | zero => simpa using g.wide.one
  | succ n ih => rw [pow_succ']; exact g.mul hx ih hx0

theorem Strong.lift (g : Strong l) (hx : l.wide x) (hx0 : 0 ≤ x) : l.high x := by
  simpa using g.mix hx g.high.one hx0

theorem Band.of_le (hy : Band H y) (h : x ≤ y) : Band H x := by
  obtain ⟨n,hn⟩ := hy
  exact ⟨n,h.trans hn⟩

theorem Band.self : Band H H := ⟨1,by simp⟩

theorem Band.add (hx : Band H x) (hy : Band H y) : Band H (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m+n,by rw [Nat.cast_add, add_mul]; exact add_le_add hm hn⟩

theorem Band.mul_left (hy : Band H y) (hx : Limited x) (hx0 : 0 ≤ x) (hH : 0 ≤ H) :
    Band H (x*y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m*n,?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hn hx0).trans <| mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans hm) (mul_nonneg (Nat.cast_nonneg _) hH)

theorem grantBand (h : 1 ≤ H) : HeightRange (Band H) :=
  ⟨Band.self.of_le h, Band.add, fun hy _ h => hy.of_le h⟩

theorem Band.subpower (hx : Band H x) (hH : Subpower u H) (hu : Huge u) :
    Subpower u x := by
  obtain ⟨n,hn⟩ := hx
  exact ((Subpower.natCast hu n).mul hH (Nat.cast_nonneg _) hu).of_le hn

theorem grantSmall : HeightRange Limited := ⟨Limited.one, Limited.add, Limited.of_le⟩

theorem grantLow (hu : Huge u) : HeightRange (Subpower u) :=
  ⟨Subpower.one hu, fun hx hy => hx.add hy hu, fun hy _ h => hy.of_le h⟩

theorem grantPoly (hu : Huge u) : HeightRange (Poly u) :=
  ⟨Poly.one hu, fun hx hy => hx.add hy hu, fun hy _ h => hy.of_le h⟩

omit [Arith M] in
private theorem strongSame (gp : HeightRange p)
    (gm : ∀ {x y : ★ ℝ}, p x → p y → 0 ≤ x → p (x*y)) : Strong ⟨p,p⟩ :=
  ⟨⟨gp, gp, gm⟩, gm⟩

theorem strongSmall : Strong Tier.small := strongSame grantSmall (fun hx hy _ => hx.mul hy)
theorem strongPoly (hu : Huge u) : Strong (.poly u) :=
  strongSame (grantPoly hu) (fun hx hy h => hx.mul hy h hu)
theorem strongLow (hu : Huge u) : Strong (.low u) :=
  strongSame (grantLow hu) (fun hx hy h => hx.mul hy h hu)

theorem strongTiny (hu : Huge u) : Strong (.tiny u) where
  wide := grantSmall
  high := grantBand hu.log.one_le
  mul hx hy _ := hx.mul hy
  mix hx hy h := hy.mul_left hx h hu.log.nonneg

theorem soundSmall : Sound Tier.small := strongSmall.toSound
theorem soundPoly (hu : Huge u) : Sound (.poly u) := (strongPoly hu).toSound
theorem soundLow (hu : Huge u) : Sound (.low u) := (strongLow hu).toSound
theorem soundTiny (hu : Huge u) : Sound (.tiny u) := (strongTiny hu).toSound

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
