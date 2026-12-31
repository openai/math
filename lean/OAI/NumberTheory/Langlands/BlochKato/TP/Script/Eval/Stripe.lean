module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowFlash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Erode
public import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Disjoint scanning stripes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve TimeGroup Filter
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [GalCompact K] [BorelSpace K] {q : LieQuotient K} {t u : ℝ}

structure Stripe (q : LieQuotient K) (t : ℝ) where
  f : Profile K
  gentle : GentleAt q f
  narrow : Narrow f
  mass : f.mass = t

namespace Stripe

variable (a : Stripe q t) (b : Stripe q u)

def slide (r : TimeGroup K) : Stripe q t where
  f := a.f.right r
  gentle := a.gentle.right _
  narrow := by
    obtain ⟨L,h,c,hc⟩ := a.narrow
    refine ⟨_,h,c + r.1.toAdd,fun x hx => ?_⟩
    have h := hc (x*r⁻¹) hx
    simp only [Set.mem_Icc,Prod.fst_mul,Prod.fst_inv,toAdd_mul,toAdd_inv] at h ⊢
    constructor <;> linarith
  mass := (Profile.mass_right ..).trans a.mass

abbrev slot := drop q a.f

def Meets (f : Profile K) : Prop := (drop q f).Rect a.slot b.slot

lemma shrink {w} (hw : 0 < w) (ht : w ≤ t) :
    ∃ a' : Stripe q w, a'.f ≤ a.f := by
  let c : ℝ≥0 := ⟨w/t,div_nonneg hw.le (hw.le.trans ht)⟩
  have h : c • a.f ≤ a.f := fun x =>
    mul_le_of_le_one_left (a.f.nonneg x) ((div_le_one (hw.trans_le ht)).mpr ht)
  exact ⟨⟨_,a.gentle.smul c,narrow_of_le a.narrow h, by
    rw [Profile.mass_smul, a.mass]
    exact div_mul_cancel₀ _ (hw.trans_le ht).ne'⟩,h⟩

variable [SecondCountableTopology K] {a b}

lemma Meets.slide {f} (h : a.Meets b f) (r) : (a.slide r).Meets (b.slide r) f := by
  unfold Meets slot
  change (drop q f).Rect (drop q (a.f.right r)) (drop q (b.f.right r))
  rw [a.gentle.onLevel.drop_right,b.gentle.onLevel.drop_right]
  exact Profile.Rect.right h _

variable [HaveEdgeGeometry]

private lemma spot {U} (h : U ∈ 𝓝 (1 : TimeGroup q.G)) {c : ℝ} (hc : 0 < c) :
    ∃ u > 0, ∃ b : Stripe q u, Function.support b.slot ⊆ U ∧ ∀ x, b.slot x ≤ c := by
  obtain ⟨f,g,n,p,s⟩ := tinyG h
  obtain ⟨C,hC⟩ := (drop q f).isSignal.bdd
  have p₁ : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have p₂ : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have p₃ : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r * C < c :=
    (NNReal.continuous_coe.mul continuous_const).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨r,hr,e,v⟩ := (p₁.and (p₃.and p₂)).exists
  have sm : r • f ≤ f := fun x => mul_le_of_le_one_left (f.nonneg x)
    (by exact_mod_cast (le_of_lt v))
  let b : Stripe q (r • f).mass := ⟨_,g.smul r,narrow_of_le n sm,rfl⟩
  refine ⟨_,?_,b,?_⟩
  · rw [Profile.mass_smul]
    exact mul_pos (by exact_mod_cast (show 0 < r from hr)) p
  · rw [show b.slot = _ from g.onLevel.drop_smul r]
    refine ⟨fun x hx => s (fun hz => hx ?_),fun x => ?_⟩
    · rw [Profile.smul_apply,hz,mul_zero]
    · rw [Profile.smul_apply]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x)) r.2).trans e.le

lemma pair {f : Profile K} (hf : GentleAt q f) (hn : Narrow f)
    (ht : 0 < t) (he : t < f.mass) {w : ℝ} (hw : 0 < w) :
    ∃ m : ℕ, 0 < m ∧ ∃ (a : Stripe q t) (b : Stripe q (w/m)), a.Meets b f := by
  have p : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,s⟩ := (p.and ((mass_erode f).eventually (lt_mem_nhds he))).exists
  obtain ⟨U,hU,c,hc,e⟩ := erode_rect (hf.onLevel.continuous_drop.mpr hf.continuous) hr
  let a : Stripe q (erode f r).mass := ⟨_,gentle_erode hf r,narrow_of_le hn (erode_le f r),rfl⟩
  obtain ⟨u,hu,b,v,d⟩ := spot hU hc
  have h : a.Meets b f := by
    rw [Meets,show a.slot = _ from drop_erode hf r]
    exact e _ v d
  obtain ⟨m,mw⟩ := exists_nat_gt (w/u)
  have hm : 0 < (m:ℝ) := (div_pos hw hu).trans mw
  obtain ⟨a',ha⟩ := a.shrink ht (le_of_lt s)
  obtain ⟨b',hb⟩ := b.shrink (div_pos hw hm) ((div_lt_iff₀ hm).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hu).mp mw)).le
  exact ⟨_,by exact_mod_cast hm, a',b',Profile.Rect.mono h le_rfl
    ((a'.gentle.onLevel.drop_le_drop a.gentle.onLevel).mpr ha)
    ((b'.gentle.onLevel.drop_le_drop b.gentle.onLevel).mpr hb)⟩

end Stripe

def Apart (f g : Profile K) : Prop := ∀ x, f x = 0 ∨ g x = 0

private def Short (f : Profile K) (C : ℝ) :=
  ∀ x, f x ≠ 0 → |x.1.toAdd| ≤ C

omit [Group K] [GalCompact K] [BorelSpace K] in
private lemma short (f : Profile K) : ∀ᶠ C in atTop, Short f C := by
  have co : Continuous (fun x : TimeGroup K => |x.1.toAdd|) := continuous_fst.abs
  obtain ⟨C,hC⟩ := (f.isSignal.hasCompactSupport.image co).bddAbove
  exact (eventually_ge_atTop C).mono fun _ h x hx =>
    (hC (Set.mem_image_of_mem _ (subset_closure hx))).trans h

private lemma separate {f g : Profile K} {C} (hf : Short f C) (hg : Short g C)
    {x y : TimeGroup K} (h : 2*C < |x.1.toAdd - y.1.toAdd|) :
    Apart (f.right x) (g.right y) := by
  intro z
  by_contra! e
  have i := abs_le.mp (hf (z*x⁻¹) e.1)
  have j := abs_le.mp (hg (z*y⁻¹) e.2)
  simp only [Prod.fst_mul,Prod.fst_inv,toAdd_mul,toAdd_inv] at i j
  rcases lt_abs.mp h with h|h <;> linarith

lemma caravan [SecondCountableTopology K] [HaveEdgeGeometry]
    {f : Profile K} (hf : GentleAt q f) (hn : Narrow f)
    (ht : 0 < t) (he : t < f.mass) {w : ℝ} (hw : 0 < w) (avoid : Profile K) :
    ∃ m : ℕ, 0 < m ∧ ∃ (a : ℕ → Stripe q t) (b : ℕ → Stripe q (w/m)),
      Pairwise (fun i j => Apart (a i).f (a j).f) ∧
      Pairwise (fun i j => Apart (b i).f (b j).f) ∧
      (∀ i, Apart avoid (a i).f) ∧ ∀ i, (a i).Meets (b i) f := by
  obtain ⟨m,hm,a,b,h⟩ := Stripe.pair hf hn ht he hw
  obtain ⟨C,ha,hb,hv,hc⟩ := ((short a.f).and ((short b.f).and
    ((short avoid).and (eventually_ge_atTop 0)))).exists
  let r : ℕ → TimeGroup K := fun i => (.ofAdd (i*(2*C+1)),1)
  have far {i j} (e : i ≠ j) : 2*C < |(r i).1.toAdd - (r j).1.toAdd| := by
    change 2*C < |i*_ - j*(2*C+1)|
    rw [← sub_mul, abs_mul, abs_of_pos (show 0 < 2*C+1 by linarith)]
    have h : (1:ℝ) ≤ |(i:ℝ) - j| := by
      exact_mod_cast (show (1:ℤ) ≤ |(i:ℤ) - j| by
        have : 0 < |(i:ℤ) - j| := abs_pos.mpr (by omega)
        omega)
    nlinarith
  refine ⟨m,hm,(fun i => a.slide (r i.succ)),(fun i => b.slide (r i.succ)),
    (fun _ _ _ => separate ha ha (far (by omega))), (fun _ _ _ => separate hb hb (far (by omega))),
    (fun i => ?_), fun i => h.slide _⟩
  have eq : avoid.right (r 0) = avoid := by
    have er : r 0 = 1 := Prod.ext (by simp [r]) rfl
    ext x; simp [er]
  rw [← eq]
  exact separate hv ha (far (by omega))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
