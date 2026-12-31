module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement.Shared
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement.Theta
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts.ScalarLinear.BaseChange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraClosure

/-!
# Spectral projections on digit rings

Measurements W:projection, via the one-root result and digit algebra.
Uses the free-extension convention (local surjectivity at noncentral cells).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement

open Vertical Assembly Model

variable {p : ℕ} [Fact p.Prime] {N L : Type} {d : Data p N L}
  {M : Model d} {w v : d.W} {t : ℝ}

open DigitRing BaseLaw

variable [Law d]

public section

variable [M.Good] [Nontrivial (M.A w t)]

local instance normOne : NormOneClass (M.A w t) :=
  ⟨le_antisymm (SpectrumLaw.norm_one_le w t) (one_le_norm_one _)⟩

local instance normPower : NormPowClass (M.A w t) :=
  ⟨fun x n => by
    rcases eq_or_ne n 0 with (rfl|hn)
    · simp only [pow_zero, norm_one]
    · exact SpectrumLaw.spectral x hn⟩

omit [Nontrivial (M.A w t)] in
abbrev data (M : Model d) [M.Good] (w t) (a : Apt N) : DigitCutData p Plane (M.A w t) where
  cuts := M.cuts w t a
  proj_smul := SpectrumLaw.proj_smul a
  norm_proj_le := SpectrumLaw.norm_proj_le a
  glue := SpectrumLaw.glue

/-- The projections. -/
abbrev cuts (M : Model d) [M.Good] (w t) [Nontrivial (M.A w t)] (a) :=
  (data M w t a).digitCuts

/-- Transport on a world extension. -/
abbrev push [Nontrivial (M.A v t)] (k : w ≤ v) :
    DigitRing p (M.A w t) →+* DigitRing p (M.A v t) :=
  along p (M.map k).toRingHom (Good.norm_map_le k)

/-- Projection laws at a world and time with nontrivial algebra. -/
structure Projection (M : Model d) [M.Good] (w t) [Nontrivial (M.A w t)] : Prop where
  -- Cell calculus. See also ScalarLinear.baseChange (e.g., localization, mod p^k).
  linear (a) : (cuts M w t a).ScalarLinear (AinfC p)
  ghost_proj (a c x) (i : ℤ) :
    ghost i ((cuts M w t a).proj c x) =
      (M.cuts w t a).proj (c.dilate ((p : ℝ)^i)) (ghost i x)
  phi_proj (a c x) (i : ℤ) :
    (phi ^ i) ((cuts M w t a).proj c x) =
      (cuts M w t a).proj (c.dilate ((p : ℝ)^i)) ((phi ^ i) x)
  depth_proj (a c x k) :
    depth k x ≤ depth k ((cuts M w t a).proj c x)
  common {a a' c c'} (hc : Shared a a' c c') (x) :
    (cuts M w t a).On c x ↔ (cuts M w t a').On c' x
  -- Local isomorphism modulo ξ on noncentral cells.
  theta_mem {a c x} (hx : (cuts M w t a).On c x) : IntegralOn a c (theta x)
  theta_smul (r : AinfC p) (x : DigitRing p (M.A w t)) :
    theta (r • x) = (Ainf.theta p (Cp p) r : Cp p) • theta x
  kernel {a c x} (hx : (cuts M w t a).On c x) :
    theta x = 0 ↔ ∃ y, (cuts M w t a).On c y ∧ kernelXi p • y = x
  lift {a c} (hc : ¬Cell.IsCentral c) (x : M.A w t) (hx : IntegralOn a c x) :
    ∃ v, ∃ k : d.Free w v, ∃ _ : Nontrivial (M.A v t),
      ∃ y, (cuts M v t a).On c y ∧ theta y = M.map (cost_le k) x
  -- Naturality. (Functoriality also immediate via ghosts.)
  unique {x y : DigitRing p (M.A w t)} : (∀ i, ghost i x = ghost i y) → x = y
  ghost_push {v : d.W} [Nontrivial (M.A v t)] (k : w ≤ v) (i) (x : DigitRing p (M.A w t)) :
    ghost i (push k x) = M.map k (ghost i x)
  push_smul {v : d.W} [Nontrivial (M.A v t)] (k : w ≤ v) (r : AinfC p)
      (x : DigitRing p (M.A w t)) :
    push k (r • x) = r • push k x
  push_proj {v : d.W} [Nontrivial (M.A v t)] (k : w ≤ v) (a c x) :
    push k ((cuts M w t a).proj c x) = (cuts M v t a).proj c (push k x)

theorem nontrivial_free (k : d.Free w v) : Nontrivial (M.A v t) :=
  ⟨1,0,fun h => by
    have e := Good.norm_map_free k (1 : M.A w t)
    rw [map_one, h, norm_zero, norm_one] at e
    exact zero_ne_one e⟩

end

attribute [local instance] normOne normPower

/-! Chain of successive roots. -/

private structure Point (M : Model d) (t : ℝ) (a : Apt N) where
  u : d.W
  c : Cell Plane
  away : ¬c.IsCentral
  x : M.A u t
  hx : IntegralOn a c x

variable {a : Apt N}

private lemma step [Parapet.Split M] (X : Point M t a) :
    ∃ Y : Point M t a, ∃ k : d.Free X.u Y.u, Y.x ^ p = M.map (cost_le k) X.x := by
  let c := X.c.dilate (p : ℝ)⁻¹
  have away : ¬c.IsCentral := mt (Cell.isCentral_dilate _).mp X.away
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  let z (i : ℕ) := if i = 0 then -X.x else 0
  have h (i : ℕ) : IntegralOn a (c.dilate (p - (i : ℝ))) (z i) := by
    unfold z
    split
    next hi =>
      have he : c.dilate p = X.c := Cell.dilate_dilate_inv (by positivity) X.c
      rw [hi, Nat.cast_zero, sub_zero, he]
      exact ⟨X.hx.1.neg,X.hx.2.neg⟩
    next => exact ⟨grade_zero, CellCuts.on_zero ..⟩
  obtain ⟨u,k,y,hy,hy',he⟩ := Parapet.Split.root away p hp z
    (fun i _ => (h i).1) (fun i _ => (h i).2)
  refine ⟨⟨u,c,away,y,hy,hy'⟩,k,?_⟩
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)] at he
  · simpa only [z, ite_true, pow_zero, mul_one, map_neg, ← sub_eq_add_neg, sub_eq_zero] using he
  · intro i _ hi; simp only [z, ite_eq_right hi, map_zero, zero_mul]

variable [M.Good]

private lemma compatible [Parapet.Split M] (X : Point M t a) :
    ∃ v, ∃ k : d.Free X.u v, ∃ y : ℕ → M.A v t,
      (∀ i, y (i+1)^p = y i) ∧ y 0 = M.map (cost_le k) X.x := by
  choose f k h using step (M := M) (t := t) (a := a)
  let g (i : ℕ) := f^[i] X
  have s i : g (i+1) = f (g i) := Function.iterate_succ_apply' ..
  obtain ⟨v,l⟩ := Law.chain_free (fun i => (g i).u)
    (fun i => by rw [s]; exact k _)
  refine ⟨v,l 0, fun i => M.map (cost_le (l i)) (g i).x, fun i => ?_,rfl⟩
  suffices ∀ (Y : Point M t a), Y = f (g i) → ∀ q : Y.u ≤ v,
    M.map q Y.x ^ p = M.map (cost_le (l i)) (g i).x from this _ (s i) _
  rintro _ rfl q
  rw [← map_pow, h, Good.map_trans]

variable [Nontrivial (M.A w t)]

open DigitCutData

private lemma pushed [Nontrivial (M.A v t)] (k : w ≤ v) (i)
    (x : DigitRing p (M.A w t)) :
    ghost i (push k x) = M.map k (ghost i x) :=
  ghost_along ..

attribute [local instance] digitLaws in
public theorem projection [Parapet.Split M] : Projection M w t where
  linear a := (data M w t a).digitProj_smul
  ghost_proj a c x i := (data M w t a).ghost_proj c i x
  phi_proj a c x i := ((data M w t a).digitProj_phi_zpow c i x).symm
  depth_proj a c x k := (data M w t a).depth_le_digitProj k c x
  common hc x := by
    rw [cuts, cuts, digitOn_iff, digitOn_iff]
    have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
    exact forall_congr' fun i => (hc.dilate (zpow_pos hp i)).common _
  theta_mem {a c x} hx := by
    refine ⟨grade_zero_iff.mpr ?_, ?_⟩
    · rw [← ghost_zero]; exact norm_ghost_le ..
    · have e := (data M w t a).theta_proj c x
      rw [hx.proj_eq] at e
      exact e.symm
  theta_smul r x := by rw [Algebra.smul_def, map_mul, theta_algebraMap, Algebra.smul_def]
  kernel {a c x} hx := by
    rw [theta_eq_zero]
    constructor
    · rintro ⟨y,e⟩
      refine ⟨_, CellCuts.on_proj _ c y, ?_⟩
      rw [cuts, ← digitProj_smul, e]
      exact hx
    · exact fun ⟨y,_,e⟩ => ⟨y,e⟩
  lift {a c} hc x hx := by
    obtain ⟨v,k,y,hy,e⟩ := compatible ⟨w,c,hc,x,hx⟩
    change d.Free w v at k
    change y 0 = M.map (cost_le k) x at e
    have : Nontrivial (M.A v t) := nontrivial_free k
    have hx' := hx.map (cost_le k)
    obtain ⟨z,hz⟩ :=
      lift_roots p y hy (by rw [e]; exact grade_zero_iff.mp hx'.1)
    refine ⟨v,k,inferInstance,_, CellCuts.on_proj _ c z, ?_⟩
    rw [cuts, theta_proj, hz, e]
    exact hx'.2
  unique := ghost_ext
  ghost_push := pushed
  push_smul k r x := ghost_ext fun i => by
    rw [pushed, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul,
      ghost_algebraMap, ghost_algebraMap, AlgHom.commutes, pushed]
  push_proj k a c x := ghost_ext fun i => by
    rw [pushed, cuts, cuts, ghost_proj, ghost_proj, pushed]
    exact Good.map_cuts ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement
