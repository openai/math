module

public import OAI.NumberTheory.BSD.C02.Rot.Inside.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split

/-! Consequences of joint convexity at nonarchimedean tariffs. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open HeckeWeil.T Transcendence.Tensor RankCircuits

variable {K X I M : Type} [Field K] [Finite I] {d : X → X → ℝ} {C : Tariff K}
  {p : Book X K}

lemma Perfect.real_between [DecidableEq X] (hp : Perfect d C p) (hc : ¬ C.arch)
    (v : AbsoluteValue K ℝ) (hv : ∀ x, v x = C.abv x ^ C.lam)
    (L : Layout M I) (T : I → K) (a b z : M → X)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i, p.rate {a i,z i} = t * p.rate {a i,b i} ∧
      p.rate {z i,b i} = (1-t) * p.rate {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T :=
  (hp.price hc v hv).real_between L T a b z ht (fun i _ => h i)


private lemma const_of_midpoint (g : ℝ → ℝ)
    (hb : Mean.Bounded g) (hm : ∀ x y, 2 * g x ≤ g y + g (2*x-y)) (a b : ℝ) :
    g a = g b := by
  obtain ⟨B,hB⟩ := hb
  have bd : BddAbove (Set.range g) := ⟨B, Set.forall_mem_range.mpr
    (fun x => (le_abs_self _).trans (hB x))⟩
  have full y : g y = ⨆ x, g x := by
    refine le_antisymm (le_ciSup bd y) ?_
    have : ⨆ x, g x ≤ (g y + ⨆ x, g x)/2 := by
      refine ciSup_le fun x => ?_
      linarith only [hm x y, le_ciSup bd (2*x-y)]
    linarith only [this]
  exact (full a).trans (full b).symm

lemma Perfect.on_lines [DecidableEq X] (hp : Perfect d C p) (hc : ¬ C.arch)
    (v : AbsoluteValue K ℝ) (hv : ∀ x, v x = C.abv x ^ C.lam)
    (o : M) (f : ℝ → M → X) (d' : M → M → ℝ) (speed : ℝ)
    (fixed : ∀ a i j, d (f a i) (f a j) = d' i j)
    (line : ∀ a b i, p.rate {f a i, f b i} = |a-b| * speed)
    (a b) :
    p.map (f a) = p.map (f b) := by
  apply Book.ext
  intro J _ L T
  change p.val (L.map (f a)) T = p.val (L.map (f b)) T
  by_cases ht : T = 0
  · rw [ht, hp.val_zero, hp.val_zero]
  rw [← hp.coe_real _ ht, ← hp.coe_real _ ht]
  apply congrArg
  let g z := p.real (L.map (f z)) T
  refine const_of_midpoint g
    (General.bounded (d := d')
      (p := fun z => p.map (f z))
      (fun z => hp.toGeneral.map (fun i j => (fixed z i j).le)) o L T) ?_ a b
  intro x y
  have h : g x ≤ (1 - 1/2) * g y + 1/2 * g (2*x-y) := by
    refine hp.real_between hc v hv L T _ _ _ ⟨by norm_num, by norm_num⟩ (fun i => ?_)
    rw [line, line, line,
      show y - (2*x-y) = 2 * (y-x) by ring,
      show x - (2*x-y) = y-x by ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    constructor <;> ring
  linarith only [h]

open Site
open scoped Classical

lemma Perfect.val_shift {b : Book Site K}
    (hp : Perfect rho C b) (hc : ¬ C.arch)
    (v : AbsoluteValue K ℝ) (hv : ∀ x, v x = C.abv x ^ C.lam)
    (pair : ∀ x y, b.rate {x,y} = rho x y)
    (u : Base) (L : Layout Site I) (T) :
    b.val (L.map (shift u)) T = b.val L T := by
  have e : b.map (shift ((1:ℝ) • u)) = b.map (shift ((0:ℝ) • u)) := by
    apply hp.on_lines hc v hv 0 (fun r => shift (r • u)) rho ‖u‖
    · exact fun _ => rho_shift _
    · intro a r x
      rw [pair, rho_shift_same, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [one_smul, zero_smul, show shift 0 = id by funext; simp] at e
  simpa only [Book.map, Layout.map_id] using
    congrArg (fun p => p.val L T) e

end OAI.NumberTheory.BSD.C02.Rot
