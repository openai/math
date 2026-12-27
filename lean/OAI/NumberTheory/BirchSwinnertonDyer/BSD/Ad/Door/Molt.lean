module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark.Sway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Series

/-!
# Matching sheet values on Puiseux disks

Compare expansions after clearing powers to avoid Laurent formalism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Filter _root_.Topology Topology PowerSeries

variable {K : Type*} [Field K] (σ τ : K →+* ℂ)

def Peel (f : ℂ → ℂ) (e : ℕ+) (n : ℕ) (P : K⟦X⟧) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ PowerSeries.map σ P = series u ∧
    ∀ᶠ w in high, u (qexp w) = qexp w ^ n * f ((e:ℕ) * w)

def Molt (f g : ℂ → ℂ) : Prop :=
  ∃ e n P, Peel σ f e n P ∧ Peel τ g e n P

variable {σ τ} {f f' g g' : ℂ → ℂ} {e : ℕ+} {n : ℕ} {P Q : K⟦X⟧}

lemma pk_high (d : ℕ+) : Tendsto (fun w : ℂ => (d:ℕ)*w) high high := by
  simpa only [Complex.ofReal_natCast] using! high_mul (Nat.cast_pos (α := ℝ) |>.mpr d.2)

lemma pk_reflect {p : ℂ → Prop} (d : ℕ+) (h : ∀ᶠ w in high, p ((d:ℕ)*w)) :
    ∀ᶠ w in high, p w := by
  have h' : Tendsto (fun w : ℂ => w / (d:ℕ)) high high := by
    simpa only [Complex.ofReal_natCast] using! high_div (Nat.cast_pos.mpr d.2)
  filter_upwards [h'.eventually h] with w hw
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr d.ne_zero)] at hw

lemma Peel.stretch (h : Peel σ f e n P) (d : ℕ+) :
    Peel σ f (e*d) ((d:ℕ)*n) (subst (X^(d:ℕ) : K⟦X⟧) P) := by
  obtain ⟨u,hu,hP,hf⟩ := h
  let v : ℂ → ℂ := fun z => z^(d:ℕ)
  have hv : AnalyticAt ℂ v 0 := analyticAt_id.pow _
  have h0 : v 0 = 0 := zero_pow d.ne_zero
  refine ⟨u ∘ v, hu.comp_of_eq hv h0, ?_, ?_⟩
  · refine Eq.trans (map_subst (h := σ) (HasSubst.X_pow d.ne_zero) P) ?_
    have : series v = X^(d:ℕ) := by
      rw [← series_id]
      exact series_fun_pow (f := fun z => z) analyticAt_id _
    change subst (PowerSeries.map σ (X^_)) _ = _
    rw [series_comp hu hv h0, hP,this,map_pow,map_X]
  · filter_upwards [(pk_high d).eventually hf] with w hw
    rw [pow_mul,PNat.mul_coe,Nat.cast_mul,mul_assoc]
    rw [qexp_nat_mul] at hw
    exact hw

lemma Peel.shift (h : Peel σ f e n P) (m : ℕ) :
    Peel σ f e (m+n) (X^m * P) := by
  obtain ⟨u,hu,hP,hf⟩ := h
  refine ⟨fun z => z^m * u z, (analyticAt_id.pow _).mul hu, ?_,?_⟩
  · rw [map_mul,map_pow,map_X,hP,
      series_fun_mul (f := fun z => z^m) (analyticAt_id.pow _) hu,
      series_fun_pow (f := fun z => z) analyticAt_id, series_id]
  · filter_upwards [hf] with w hw; rw [hw,pow_add,mul_assoc]

lemma Peel.eq_iff (h : Peel σ f e n P) (h' : Peel σ f' e n Q) :
    P = Q ↔ f =ᶠ[high] f' := by
  obtain ⟨u,hu,hP,hf⟩ := h
  obtain ⟨v,hv,hQ,hf'⟩ := h'
  rw [← (PowerSeries.map_injective σ σ.injective).eq_iff, hP,hQ]
  constructor
  · intro eq
    refine pk_reflect (p := fun w => f w = f' w) e ?_
    filter_upwards [hf,hf',qexp_tendsto_zero.eventually ((series_inj hu hv).mp eq)]
      with w h₁ h₂ he
    rw [h₁,h₂] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (qexp_ne w)) he
  · intro eq
    apply series_congr_ne
    rw [EventuallyEq, ← qexp_high, eventually_map]
    filter_upwards [hf,hf',(pk_high e).eventually eq] with w h₁ h₂ he
    rw [h₁,h₂,he]

lemma Molt.functional (h : Molt σ τ f g) (h' : Molt σ τ f' g') (e : f =ᶠ[high] f') :
    g =ᶠ[high] g' := by
  obtain ⟨a,m,p,hf,hg⟩ := h
  obtain ⟨b,n,q,hf',hg'⟩ := h'
  replace hf := (hf.stretch b).shift ((a:ℕ)*n)
  replace hg := (hg.stretch b).shift ((a:ℕ)*n)
  replace hf' := (hf'.stretch a).shift ((b:ℕ)*m)
  replace hg' := (hg'.stretch a).shift ((b:ℕ)*m)
  rw [mul_comm b a,add_comm] at hf' hg'
  exact (hg.eq_iff hg').mp ((hf.eq_iff hf').mpr e)

lemma Peel.unscale (h : Peel σ f e n P) (d : ℕ+)
    (h' : f =ᶠ[high] fun w => f' ((d:ℕ)*w)) :
    Peel σ f' (d*e) n P := by
  obtain ⟨u,hu,hP,hf⟩ := h
  refine ⟨u,hu,hP,?_⟩
  filter_upwards [hf,(pk_high e).eventually h'] with w hw hd
  rw [hw,hd,PNat.mul_coe,Nat.cast_mul,mul_assoc]

lemma Molt.unscale (h : Molt σ τ f g) (d : ℕ+)
    (hf : f =ᶠ[high] fun w => f' ((d:ℕ)*w))
    (hg : g =ᶠ[high] fun w => g' ((d:ℕ)*w)) : Molt σ τ f' g' :=
  let ⟨_,_,_,u,v⟩ := h
  ⟨_,_,_,u.unscale d hf,v.unscale d hg⟩

namespace Bark

section
variable {L : IntermediateField ℚ (AlgebraicClosure ℚ)} {U : Strip L}
    (Y : Bark U.R)

/-- Taylor series at an ordinary leaf, over arbitrary field. -/
def rings (c : Y.S →+* K) (s : Y.S) : K⟦X⟧ :=
  PowerSeries.mk fun n => c (Y.D^[n] s) / n.factorial

variable {Y}

lemma Bud.series_eq {v : ℂ → Y.S →+* ℂ} (h : Y.Bud v 0) (s)
    (c : Y.S →+* K) (hc : σ.comp c = v 0) :
    series (fun z => v z s) = PowerSeries.map σ (Y.rings c s) := by
  ext n
  rw [coeff_series, Laurent.coeff_nat n (h.analytic s), h.iter, coeff_map, rings,
    coeff_mk, map_div₀, map_natCast, ← hc]
  rfl

end

variable {B : Latch} {Y : Bark B.A} {X : Bark B.R} (t : Tip B.U)

/-- Sheet Galois at center. -/
def dawn (Y : Bark B.A) : B.G →* Equiv.Perm Y.Heart :=
  (Trail.permHom _ Y.rep).comp B.centerGal

lemma Push.peel (p : Push B.delete Y X) (x : Y.Heart)
    (c : Y.S →+* K) (hc : σ.comp c = x.1)
    (s : X.S) (r : Y.S) (h : p.j r = X.z ^ n * s) :
    Peel σ (fun w => X.breeze t (p.meet t x) w s) 1 n (Y.rings c r) := by
  obtain ⟨v,hv,e⟩ := Y.exists_disk_zero t x
  refine ⟨_, hv.zero.analytic r, (hv.zero.series_eq r c (hc.trans e.symm)).symm, ?_⟩
  filter_upwards [high_im t.floor] with w hw
  rw [← p.breeze_meet t x hv e hw,h,map_mul,map_pow,X.breeze_z t _ hw]
  simp

lemma Push.clear (p : Push B.delete Y X) (s : X.S) :
    ∃ (n : ℕ) (r : Y.S), p.j r = X.z ^ n * s := by
  let := B.delete.toAlgebra
  have : IsLocalization.Away B.plus.z B.R := B.delete_loc
  let := p.j.toAlgebra
  let := (X.A.comp B.delete).toAlgebra
  have : IsScalarTower B.A B.R X.S := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B.A Y.S X.S := .of_algebraMap_eq' p.sq.comm.symm
  have : Algebra.IsPushout B.A B.R Y.S X.S :=
    (Common.RingPushout.iff_algebra ..).mp p.sq.flip
  let f := (IsScalarTower.toAlgHom B.A Y.S X.S).toLinearMap
  let S := Submonoid.powers B.plus.z
  have := (isLocalizedModule_iff_isBaseChange S B.R f).mpr Algebra.IsPushout.out
  obtain ⟨⟨r,_,n,rfl⟩,e⟩ := IsLocalizedModule.surj (S := S) (f := f) s
  change X.A (B.delete (B.plus.z ^ n)) * s = p.j r at e
  rw [map_pow, B.delete_z, map_pow] at e
  exact ⟨n,r,e.symm⟩

abbrev twist (g : GalAbs ℚ) := Trail.qb.comp g.toRingEquiv.toRingHom

/-- Matching with the conjugate leaf. -/
def Resonance (g : B.G) (x x' : X.End t) : Prop :=
  ∀ s, Molt Trail.qb (twist g.val) (fun w => X.breeze t x w s) (fun w => X.breeze t x' w s)

lemma Push.resonance (p : Push B.delete Y X) (g : B.G) (x) :
    Resonance t g (p.meet t x) (p.meet t (Y.dawn g x)) := by
  obtain ⟨c,hc,h⟩ := Trail.lift _ Y.cov B.central_eq x
  have h' : (twist g.val).comp c = (Y.dawn g x).1 :=
    RingHom.ext fun s => (Trail.point_cover _ B.central_eq _ (B.central_fix g) _ _ c hc h s).symm
  intro s
  obtain ⟨n,r,e⟩ := p.clear s
  exact ⟨1,n,_,p.peel t _ c h s r e,p.peel t _ c h' s r e⟩

namespace Resonance
variable {t} {g : B.G} {x x' x'' : X.End t}

lemma unique (h : Resonance t g x x') (h' : Resonance t g x x'') : x' = x'' := by
  let d := Module.finBasis B.R X.S
  obtain ⟨w,hw⟩ := (eventually_all.mpr fun i =>
    (h (d i)).functional (h' (d i)) EventuallyEq.rfl).exists
  exact (X.sway (t.mark w).q).injective (X.leaf_ext d _ _ _ hw)

lemma hom (h : Resonance t g x x') (Z : Bark B.R) (φ : Z.S →ₐ[B.R] X.S) :
    Resonance t g ((Z.hom X φ).app _ x) ((Z.hom X φ).app _ x') := by
  intro s
  simp_rw [breeze, ← Z.rustle_hom]
  exact h _

lemma power {Z : Bark (B.root e).R} (p : Push (B.power e) X Z)
    {y y' : Z.End (t.root e)} (h : Resonance (t.root e) g y y') :
    Resonance t g (p.pull (B.probe_power t e) y) (p.pull (B.probe_power t e) y') := by
  intro s
  refine (h (p.j s)).unscale e ?_ ?_
  · filter_upwards [high_im _] with w hw using p.breeze_root t y s hw
  · filter_upwards [high_im _] with w hw using p.breeze_root t y' s hw

end Resonance
end Bark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
