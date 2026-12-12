module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.HighLevelRadius

/-!
Adelic coefficient bounds with offsets. Builds on PuiseuxBounds, including
adaptations of Stock.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open HodgeBounds.PuiseuxBounds LaurentSeries HahnSeries Real Arith HodgeBounds.CompositeHeights VolumeComparison

def reserve {I : Type} (v : I → Town) : CircuitCosts v where
  good a := ∃ b : Airy qbar, a = fun i => b (v i)
  nn := by rintro _ ⟨b,rfl⟩ i; exact b.nonneg _
  heat := ⟨.arch 1 zero_le_one,rfl⟩
  add := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,rfl⟩

variable {σ : E →+* qbar} {a : Airy qbar} (c : p.Cap d F)

def mint (x : qbar) : Airy qbar :=
  ⟨fun v => fee v x, (budget_toll x).nonneg, (budget_toll x).light⟩

lemma mint_pay (x : qbar) (v : Town) : ‖v.cHom x‖ ≤ exp (mint x v) := by
  rw [Emb.norm_cHom]
  change _ ≤ exp (log _)
  rw [exp_log (by positivity)]
  exact le_max_right ..

variable (p d F σ a) in
structure AdelicPoint where
  v : Town
  x : HodgeBounds.PuiseuxBounds.Port v
  y : HodgeBounds.PuiseuxBounds.Port v
  hx : ‖x‖ < exp (-a v)
  hy : ‖y ^ (d:ℕ)‖ < exp (-a v)
  f : p.T d F →+* HodgeBounds.PuiseuxBounds.Port v
  on : On (v.cHom.comp σ) x y f

lemma Shelter.insures (s : p.Shelter σ a) (z : c.J) :
    ∃ b : Airy qbar, ∀ i : p.AdelicPoint d F σ a, ‖i.f (c.j z)‖ ≤ exp (b i.v) := by
  let I := p.AdelicPoint d F σ a
  let purse := reserve (AdelicPoint.v : I → Town)
  let g (i : I) := i.f.comp (algebraMap (p.B d) _)
  let f (i : I) := (g i).comp (p.b d)
  have fk (i : I) (k) : f i (p.A.k k) = i.v.cHom (σ k) := i.on.k k
  have fs (i : I) : f i p.A.s = i.x := i.on.s
  have gu (i : I) : g i (p.u d) = i.y := i.on.u

  have fw (i : I) : f i p.A.w = p.c + i.y ^ (d:ℕ) := by simp [f,b_w,map_c,gu]
  have sx : Paid purse (fun i => i.x) :=
    .small fun i => i.hx.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (a.nonneg _)))
  have sy : Paid purse (fun i => i.y) := .small fun i =>
    ((root_lt ..).mpr i.hy).le.trans (exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (a.nonneg _) (by positivity))))
  have pf (x : p.A.A) : Paid purse (fun i => f i x) := by
    refine p.A.induction (C := fun x => Paid purse (fun i => f i x)) x (fun k => ?_) ?_ ?_ ?_ ?_
    · exact ⟨_,⟨mint (σ k),rfl⟩, fun i => by change ‖f i (p.A.k k)‖ ≤ _; rw [fk]; exact mint_pay ..⟩
    · rintro (_|_)
      · change Paid purse (fun i => f i p.A.w)
        simp_rw [fw]
        refine Paid.add ?_ (sy.pow _)
        unfold Port.c bit; split; exact .one; exact .zero
      · change Paid purse (fun i => f i p.A.s)
        simp_rw [fs]; exact sx
    · intro _ _ u v; simp_rw [map_add]; exact u.add v
    · intro _ _ u v; simp_rw [map_mul]; exact u.mul v
    refine ⟨_,⟨a,rfl⟩,fun i => ?_⟩
    rw [← mul_le_mul_iff_left₀ (exp_pos (-a i.v)), ←exp_add]
    have e := congrArg (fun v => ‖f i v‖) p.A.inv_mul
    simp only [map_one,norm_one,map_mul,norm_mul] at e
    rw [Plane.alg_eq_atP,Plane.map_atP,fs,fw,show (f i).comp p.A.k = i.v.cHom.comp σ from RingHom.ext (fk i)] at e
    rw [add_neg_cancel,exp_zero,←e]
    exact mul_le_mul_of_nonneg_left (s i.v _ _ i.hx i.hy) (norm_nonneg _)
  have pg (x) : Paid purse (fun i => g i x) := by
    refine induction_B (C := fun x => Paid purse (fun i => g i x)) pf ?_ ?_ ?_ x
    · simp_rw [gu]; exact sy
    · intro _ _ u v; simp_rw [map_add]; exact u.add v
    · intro _ _ u v; simp_rw [map_mul]; exact u.mul v
  have pj : Paid purse (fun i => i.f (c.j z)) := by
    refine Paid.integral (P := purse) (fun i => i.f.comp c.j) ?_
      (Algebra.IsIntegral.isIntegral (R := p.B d) z)
    intro x
    simp_rw [RingHom.comp_apply,Cap.j,← IsScalarTower.algebraMap_apply]
    exact pg x
  obtain ⟨_,⟨b,rfl⟩,h⟩ := pj
  exact ⟨b,h⟩

lemma Cap.sweep (y : p.T d F) :
    ∃ (z : c.J) (n : ℕ), (¬ p.cusp → n = 0) ∧
      y * (algebraMap (p.B d) _ (p.u d)) ^ n = c.j z := by
  obtain ⟨n,z,h⟩ := IsLocalization.Away.surj (c.a (p.key d)) y
  rw [Cap.a, ← IsScalarTower.algebraMap_apply,key] at h
  split at h
  · exact ⟨_,_, fun g => (g ‹_›).elim,h⟩
  · exact ⟨z,0, fun _ => rfl, by simpa only [Cap.j,pow_zero,map_one,one_pow] using h⟩

def sX : Puiseux Bool qbar := single (pair 1 0) 1
def uX : Puiseux Bool qbar := single (pair 0 1) 1

abbrev Tone (σ : E →+* qbar) (φ : p.T d F →+* Puiseux Bool qbar) := On (C.comp σ) sX uX φ

variable {φ : p.T d F →+* Puiseux Bool qbar}

lemma LocalRadiusBounds.rate_cap (fl : p.LocalRadiusBounds d F σ a)
    (t : Tone σ φ) (z : c.J) :
    ∃ b : Airy qbar, ∀ (v : Town) i,
      v.abv ((φ (c.j z)).coeff i) ≤ exp (b v + a v * weight d i) := by
  obtain ⟨b,care⟩ := fl.safe.insures c z
  refine ⟨b,fun v i => ?_⟩
  rw [← Emb.norm_cHom, weight_grain, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine bias_cauchy _ d _ (averaging v) _ (fun u unit => ?_)
  let ψ := (bias v.cHom d u).comp φ

  have j : Row (v.cHom.comp σ) u.val ψ := by
    have g := t.map (bias v.cHom d u)
    rw [show (bias v.cHom d u).comp (C.comp σ) = C.comp (v.cHom.comp σ) from
      RingHom.ext fun _ => bias_C ..] at g
    simpa [Row,sX,uX,rootX,bias_single,grain,pair,single_pow] using g
  have wψ := fl.row v u unit.le ψ j
  change ‖(ψ (c.j z)).coeff _‖ ≤ _
  refine reads_extract (averaging v) (lt_add_one (a v / d.val)) (fun _ => b v) continuous_const
    (fun x hx _ => ⟨wψ _ hx,?_⟩) _
  have uy := (root_lt ..).mp hx.2
  rw [← FloatsAll.atPt_apply wψ hx]
  refine care ⟨v, u.val * x ^ (d:ℕ), x, ?_, uy, wψ.atPt hx, ?_⟩
  · simpa [norm_mul,unit] using uy
  refine ⟨fun k => ?_,?_,?_⟩
  · rw [FloatsAll.atPt_apply,j.k,RingHom.comp_apply,here_C]
  · rw [FloatsAll.atPt_apply,j.s]
    simp [rootX,single_pow]
  · rw [FloatsAll.atPt_apply,j.u]; simp [rootX]

lemma uX_pow (n : ℕ) : uX ^ n = single (pair (0:ℤ) n) 1 := by
  rw [uX,single_pow,one_pow]
  simp [show n • pair (0:ℤ) 1 = pair (0:ℤ) n from funext (by rintro (_|_) <;> simp [pair])]

lemma LocalRadiusBounds.rate (c : p.Cap d F) (fl : p.LocalRadiusBounds d F σ a)
    (t : Tone σ φ) (y : p.T d F) :
    ∃ b : Airy qbar, ∀ (v : Town) i, v.abv ((φ y).coeff i) ≤ exp (b v + a v * weight d i) := by
  obtain ⟨z,n,_,h⟩ := c.sweep y
  obtain ⟨b,hb⟩ := fl.rate_cap c t z
  refine ⟨b + a.scale (n / (d.val:ℝ)) (by positivity), fun v i => ?_⟩
  specialize hb v (i + pair (0:ℤ) n)
  rw [← h,map_mul,map_pow,t.u,uX_pow,coeff_mul_single_add,mul_one] at hb
  refine hb.trans_eq ?_
  change _ = exp (b v + _ * a v + _)
  congr 1
  simp [weight,pair]
  ring

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
