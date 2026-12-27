module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Drizzle

/-! # Factoring arc evaluations through the tangent space -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Filter
open scoped Analytic

set_option autoImplicit false
open AlgebraicGeometry Topology Modular.Geo Hodge Function
variable {p : Nat.Primes}

local notation "C" => Cp p
local notation "D" => Disk p
local notation "ι" => algebraMap C D

open Sch

variable {R : Type} [CommRing R] {X Y : Sch R} {i : R →+* Cp p}

def dualJet : D →+* TrivSqZeroExt C C where
  toFun g := ⟨pearl 0 g, Disk.coeff 1 g⟩
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp [Disk.coeff_one])
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _) (by simp [coeff₁_mul])
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)

lemma dualJet_over (i : R →+* C) :
    dualJet.comp (nozzle i) = (SplitSq.incl C C).comp i :=
  RingHom.ext fun _ => TrivSqZeroExt.ext ((pearl 0).commutes _) (by
    simp [nozzle, dualJet, Disk.coeff_algebraMap])

def speed (γ : X.pt (nozzle i)) {x} (h : bead γ 0 = x) : X.Tangent x :=
  ⟨X.map _ (dualJet_over i) γ, by rw [X.map_map]; exact h⟩

variable {x : X.pt i} {y : Y.pt i} {γ δ : X.pt (nozzle i)}

lemma speed_congr (h : γ = δ) (hγ : bead γ 0 = x) (hδ : bead δ 0 = x) :
    speed γ hγ = speed δ hδ := by subst δ; rfl

lemma Holds.speed_eq {σ : Shift p} (h : Holds σ) (hx : bead γ 0 = x) :
    speed (shift γ σ) ((h.zero γ).trans hx) = rate σ • speed γ hx := by
  apply Split.ext
  rw [Split.smul_eq_post,Split.post_val]
  unfold speed shift
  simp only [X.map_map]
  exact X.map_congr (RingHom.ext fun _ => TrivSqZeroExt.ext (h.eval _) (h.coeff₁ _)) γ

lemma speed_app (f : X ⟶ Y) (e : f.app i x = y) (hx : bead γ 0 = x) :
    speed (f.app _ γ) (by rw [bead_app,hx,e]) = f.tangentTo e (speed γ hx) :=
  Split.ext (f.naturality _ (dualJet_over i) γ).symm

open Modular (Gq)

abbrev wind (g : Gq p) : C →+* C := MulSemiringAction.toRingHom _ _ g

abbrev gust (g : Gq p) : D →+* D := MulSemiringAction.toRingHom _ _ g

lemma gust_over (g : Gq p) (e : (wind g).comp i = i) :
    (gust g).comp (nozzle i) = nozzle i :=
  RingHom.ext fun s => (Disk.gq_algebraMap g _).trans (congrArg _ (DFunLike.congr_fun e s))

lemma bead_gust (g : Gq p) (e : (wind g).comp i = i) :
    bead (X.map _ (gust_over g e) γ) 0 = X.map _ e (bead γ 0) := by
  rw [bead,bead,X.map_map,X.map_map]
  refine X.map_congr (RingHom.ext fun f => ?_) γ
  change pearl 0 (g • f) = g • pearl 0 f
  simp

/-- A parameterizing arc, over a center x. Equivariant for elements
fixing x over the base. -/
structure Spring (x : X.pt i) (γ : X.pt (nozzle i)) : Prop where
  zero : bead γ 0 = x
  ne : speed γ zero ≠ 0
  universal (δ : X.pt (nozzle i)) (hx : bead δ 0 = x) :
    ∃ σ τ, Holds σ ∧ rate σ ≠ 0 ∧ Holds τ ∧ shift δ σ = shift γ τ
  fixed (g : Gq p) (e : (wind g).comp i = i) :
    X.map _ e x = x → X.map _ (gust_over g e) γ = γ

lemma exists_hold {P : Shift p → Prop}
    (h : ∀ᶠ a in 𝓝 0, ∀ σ, Wanes σ a → P σ) :
    ∃ σ, Holds σ ∧ rate σ ≠ 0 ∧ P σ := by
  obtain ⟨a,ne,ha,σ,hσ,-⟩ := ((eventually_mem_nhdsWithin (s := {0}ᶜ)).and
    ((h.and scale_ex).filter_mono nhdsWithin_le_nhds)).exists
  change Wanes σ a at hσ
  exact ⟨σ,hσ.holds,hσ.rate_eq.trans_ne ne,ha σ hσ⟩

section transfer
variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom]

lemma Spring.reflect [IsSeparated X.scheme.hom]
    (f : X ⟶ Y) (bij : Bijective (f.tangent x))
    (hx : bead γ 0 = x) (h : Spring (f.app i x) (f.app _ γ)) : Spring x γ where
  zero := hx
  ne e := h.ne (by rw [speed_app f rfl hx,e,map_zero])
  universal δ hd := by
    obtain ⟨σ,τ,hs,ne,ht,eq⟩ := h.universal (f.app _ δ) (by rw [bead_app,hd])
    rw [shift_app,shift_app] at eq
    exact ⟨σ,τ,hs,ne,ht,bead_lift_inj f x bij ((hs.zero δ).trans hd) ((ht.zero γ).trans hx) eq⟩
  fixed g e hfix := by
    refine bead_lift_inj f x bij (by rw [bead_gust _ e,hx,hfix]) hx ?_
    rw [f.naturality]
    exact h.fixed g e (by rw [← f.naturality,hfix])

lemma Spring.openImmersion [IsSeparated Y.scheme.hom]
    (f : X ⟶ Y) [IsOpenImmersion f.scheme.left]
    (h : Spring x γ) : Spring (f.app i x) (f.app _ γ) where
  zero := by rw [bead_app,h.zero]
  ne := by
    rw [speed_app f rfl h.zero]
    exact fun e => h.ne ((f.bijective_tangent x).1 (e.trans (map_zero _).symm))
  universal δ hd := by
    obtain ⟨ρ,hr,nr,u,hu,eu⟩ := exists_hold (exists_shift_lift f x (f.bijective_tangent x) δ hd.symm)
    obtain ⟨σ,τ,hs,ns,ht,e⟩ := h.universal u hu
    refine ⟨σ.comp ρ,τ,(hs.eval _).trans hr,(hs.coeff₁ _).trans_ne (mul_ne_zero ns nr),ht, ?_⟩
    have E : shift (shift δ ρ) σ = shift δ (σ.comp ρ) := Y.map_map_eq rfl δ
    rw [← E,← eu, shift_app, e, shift_app]
  fixed g e hfix := by
    rw [← f.naturality] at hfix ⊢
    rw [h.fixed g e (f.app_injective_of_mono _ hfix)]

end transfer

section line

local notation "A₁" => affineSpace R (Fin 1)

def line (x : (A₁).pt i) (a : C) : (A₁).pt (nozzle i) :=
  fun j => ι (x j) + a • Disk.X

lemma bead_line (x : (A₁).pt i) (a : C) :
    bead (line x a) 0 = x :=
  funext fun j => show pearl 0 (_ + _) = x j from by
    rw [map_add,map_smul,pearl_X 0 (by simp), smul_zero,add_zero]
    exact (pearl 0).commutes _

lemma line_spring (x : (A₁).pt i) (a : C) (ha : a ≠ 0) (fix : ∀ g, wind g a = a) :
    Spring x (line x a) where
  zero := bead_line ..
  ne e := by
    have := congrArg (fun v : (A₁).Tangent x => (v.val 0).snd) e
    change Disk.coeff 1 (line x a 0) = 0 at this
    simp [line,Disk.coeff_X,Disk.coeff_algebraMap,ha] at this
  fixed g e h := by
    funext j
    have hx : g • x j = x j := congrFun h j
    change g • line x a j = _
    rw [line,smul_add,Algebra.smul_def,smul_mul',Disk.gq_algebraMap,
      Disk.gq_algebraMap,Disk.gq_X,hx,show g • a = a from fix g]
  universal δ h := by
    obtain ⟨σ,τ,hs,ns,ht,e⟩ := wane_shift (a⁻¹ • (δ 0 - ι (x 0))) (by
      rw [map_smul,map_sub]
      have : pearl 0 (δ 0) = x 0 := congrFun h 0
      simp [this])
    refine ⟨σ,τ,hs,ns,ht,?_⟩
    funext j
    rw [Subsingleton.elim j 0]
    change σ (δ 0) = τ (line x a 0)
    rw [line,map_add,τ.commutes,map_smul,e,map_smul,smul_inv_smul₀ ha,
      map_sub,σ.commutes,add_sub_cancel]

lemma exists_spring_etale
    [Smooth X.scheme.hom] [IsSeparated X.scheme.hom]
    (f : X ⟶ A₁) (bij : Bijective (f.tangent x)) :
    ∃ γ, Spring x γ := by
  have h : ‖(p.val : C)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  have : IsSeparated (A₁).scheme.hom := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (@IsSeparated)
      ((A₁).probe (Sch.AffineSpace.generic _ _)), probe_over]
    infer_instance
  obtain ⟨n,⟨σ,hσ,-⟩,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).eventually
    (scale_ex.and (exists_shift_lift f x bij _ (bead_line _ 1).symm))).exists
  obtain ⟨γ,hγ,e⟩ := hn σ hσ
  refine ⟨γ,Spring.reflect f bij hγ ?_⟩
  have eq : f.app _ γ = line (f.app i x) ((p.val : C) ^ n) := by
    rw [e]
    funext j
    change σ (line _ _ j) = line _ _ j
    rw [line,line,map_add,σ.commutes,one_smul,hσ]
  rw [eq]
  exact line_spring _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero))
    (fun g => by rw [map_pow,map_natCast])

end line

lemma exists_spring [SmoothOfRelativeDimension 1 X.scheme.hom] [IsSeparated X.scheme.hom]
    (x : X.pt i) : ∃ γ, Spring x γ := by
  obtain ⟨c,v,h,het⟩ := X.exists_etale_chart_dim 1 x
  obtain ⟨z,rfl⟩ := (c.contains_iff_range _).mp h
  have : Smooth X.scheme.hom := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (spec c.a).scheme.hom := by
    rw [← Over.w c.hom.scheme]; infer_instance
  have : IsSeparated (spec c.a).scheme.hom := by
    rw [← Over.w c.hom.scheme]; infer_instance
  obtain ⟨γ,hγ⟩ := exists_spring_etale _ ((c.toAffine v).bijective_tangent z)
  exact ⟨_, hγ.openImmersion c.hom⟩

variable [SmoothOfRelativeDimension 1 X.scheme.hom]

lemma speed_span (hγ : bead γ 0 = x) (ne : speed γ hγ ≠ 0) (v : X.Tangent x) :
    ∃ c : C, c • speed γ hγ = v :=
  (finrank_eq_one_iff_of_nonzero' _ ne).mp (X.finrank_tangent 1 x) v

variable [IsSeparated X.scheme.hom]

lemma speed_all (x : X.pt i) (v : X.Tangent x) :
    ∃ (γ : X.pt (nozzle i)) (h : bead γ 0 = x) (c : C), c • speed γ h = v := by
  obtain ⟨γ,h⟩ := exists_spring x
  exact ⟨γ,h.zero,speed_span _ h.ne v⟩

/-- Evaluations satisfying a rate law are given by a linear form
on the tangent space at the given point. -/
lemma factor (F : X.pt (nozzle i) → C)
    (law : ∀ γ σ, Holds σ → F (shift γ σ) = rate σ * F γ)
    (x : X.pt i) :
    ∃ w : Module.Dual C (X.Tangent x), ∀ γ (h : bead γ 0 = x), w (speed γ h) = F γ := by
  obtain ⟨γ,h⟩ := exists_spring x
  let e : C ≃ₗ[C] X.Tangent x := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton _ _ (speed γ h.zero))
    ⟨fun _ _ e => smul_left_injective C h.ne e, speed_span _ h.ne⟩
  refine ⟨F γ • e.symm.toLinearMap, fun δ hd => ?_⟩
  obtain ⟨σ,τ,hs,ns,ht,eq⟩ := h.universal δ hd
  have E : rate σ • speed δ hd = e (rate τ) :=
    (hs.speed_eq hd).symm.trans ((speed_congr eq _ _).trans (ht.speed_eq h.zero))
  apply smul_right_injective C ns
  dsimp only
  rw [← map_smul,E]
  change F γ * e.symm (e (rate τ)) = rate σ * F δ
  rw [e.symm_apply_apply,mul_comm,← law _ _ ht,← law _ _ hs,eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
