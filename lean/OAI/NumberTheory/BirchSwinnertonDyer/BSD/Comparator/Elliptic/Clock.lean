module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Tamagawa
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice

/-!
Comparison of real exponential and periods.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common BSDSpec.Elliptic Cubic Filter Topology Y

namespace Voice
open Arch

variable {W : WeierstrassCurve ℝ} [W.IsElliptic]
variable {f : ℝ → (grp W).pt (RingHom.id ℝ)} {x z : ℝ → ℝ}

lemma speed : On (-dg W).val (ε (-1)) 0 := by
  simpa only [neg_one_smul] using on_smul W (-1)

private lemma jet (u : curves ℝ) {a : ℝ} (u0 : u.val 0 = 0)
    (du : HasDerivAt u.val a 0) : curvesJet ℝ u = ε a := by
  ext
  · exact u0
  · exact du.deriv

private lemma from_global (df : ∀ t, On (f t) (x t) (z t))
    (x0 : x 0 = 0) (z0 : z 0 = 0)
    (dx : HasDerivAt x (-1) 0) (dz : HasDerivAt z 0 0) :
    (grp W).HasVelocity f (-dg W) := by
  let u : curves ℝ := ⟨x,dx.differentiableAt⟩
  let v : curves ℝ := ⟨z,dz.differentiableAt⟩
  have e : v * Point.factor (W.map (curvesConst ℝ)) u v = u ^ 3 := by
    refine Subtype.ext (funext fun t => ?_)
    change curvesEval ℝ t (v * Point.factor (W.map (curvesConst ℝ)) u v) = curvesEval ℝ t (u^3)
    rw [map_mul,map_pow,Point.map_factor (V := W) _ rfl]
    exact (df t).cube
  let P : (grp W).pt (curvesConst ℝ) := Point.near u v e
  have h : On P u v := Point.coords_near u v e
  refine ⟨P,Eventually.of_forall (fun t => ?_),?_⟩
  · exact (h.forward (curvesEval ℝ t) rfl).unq (df t)
  · have c := h.forward _ (curvesJet_const ℝ)
    rw [jet u x0 dx,jet v z0 dz] at c
    exact c.unq speed

omit [W.IsElliptic] in
private lemma dzero {g : ℝ → Point W} (df : ∀ t, On (g t) (x t) (z t))
    (x0 : x 0 = 0) (z0 : z 0 = 0)
    (dx : HasDerivAt x (-1) 0) (dz : ContinuousAt z 0) : HasDerivAt z 0 0 := by
  let i t := Point.factor W (x t) (z t)
  have ci : ContinuousAt i 0 := by
    have := dx.continuousAt
    unfold i Point.factor
    fun_prop
  have ne : i 0 ≠ 0 := by simp [i,x0,z0]
  have d : HasDerivAt (fun t => x t ^ 3) 0 0 := by simpa [x0] using dx.fun_pow 3
  rw [hasDerivAt_iff_tendsto_slope] at d ⊢
  have h := d.div (ci.tendsto.mono_left nhdsWithin_le_nhds) ne
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ci.eventually_ne ne)] with t ht
  have e : z t * i t = x t ^ 3 := (df t).cube
  dsimp
  simp [slope,x0,z0,← e]
  rw [← mul_assoc,mul_div_cancel_right₀ _ ht]

lemma velocity (hf : f 0 = 0) :
    (grp W).HasVelocity f (-dg W) ↔
      ∃ x z, HasDerivAt x (-1) 0 ∧ ContinuousAt z 0 ∧
        ∀ᶠ t in 𝓝 0, On (f t) (x t) (z t) := by
  constructor
  · intro h
    let c : (grp W).space.AffChart := Plane.xz.chart W
    obtain ⟨P,hc,hf,hj⟩ := c.exists_curve (f := RingHom.id ℝ)
      (show c.contains (0 : (grp W).pt (.id _)) from (xz_iff _).mpr ⟨_,_,on_zero⟩) h
    obtain ⟨u,v,e⟩ := (xz_iff (W := W) (f := curvesConst ℝ) P).mp hc
    have t := e.forward _ (curvesJet_const ℝ)
    change (grp W).map _ (curvesJet_const ℝ) P = (-dg W).val at hj
    rw [hj] at t
    have cx : deriv u.val 0 = -1 := congrArg TrivSqZeroExt.snd (t.eq speed).1
    refine ⟨u.val,v.val, cx ▸ u.prop.hasDerivAt, v.prop.continuousAt, ?_⟩
    filter_upwards [hf] with r hr
    rw [← hr]
    exact e.forward (curvesEval ℝ r) rfl
  · rintro ⟨x,z,dx,dz,h⟩
    classical
    let j t := if On (f t) (x t) (z t) then t else 0
    have hj : ∀ᶠ t in 𝓝 (0 : ℝ), j t = t := h.mono (fun t ht => _root_.ite_eq_left ht)
    have c (t) : On ((f ∘ j) t) ((x ∘ j) t) ((z ∘ j) t) := by
      simp only [Function.comp_apply,j]
      split
      · assumption
      · exact h.self_of_nhds
    have c0 := c 0
    rw [show (f ∘ j) 0 = 0 from (congrArg f hj.self_of_nhds).trans hf] at c0
    obtain ⟨a,b⟩ := c0.eq on_zero
    have d : HasDerivAt (x ∘ j) (-1) 0 :=
      dx.congr_of_eventuallyEq (hj.mono fun _ e => congrArg x e)
    have g : ContinuousAt (z ∘ j) 0 :=
      dz.congr (hj.mono fun _ e => (congrArg z e).symm)
    exact (from_global c a b d (dzero c a b d g)).congr (hj.mono fun _ e => congrArg f e)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
local notation "G" => grp (E.map (algebraMap ℚ ℝ))

@[expose] def π : Points E ℝ ≃+ (G).pt (.id _) := ofPt E (algebraMap ℚ ℝ)

lemma chart (P : Points E ℝ) (x z : ℝ) :
    BSDSpec.Elliptic.chart E P = some (x,z) ↔ On (π E P) (-x) z := by
  cases P with
  | zero =>
    change some (0,0) = some (x,z) ↔ On (π E 0) _ _
    rw [map_zero,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      rw [neg_zero]
      exact on_zero
    · intro h
      obtain ⟨a,b⟩ := h.eq on_zero
      exact ⟨(neg_eq_zero.mp a).symm,b.symm⟩
  | some u v h =>
    have e : π E (.some u v h) = aff E (algebraMap ℚ ℝ) _ _ h.1 := ofPt_some E (algebraMap ℚ ℝ) _
    rw [BSDSpec.Elliptic.chart,e]
    let P := aff E (algebraMap ℚ ℝ) u v h.1
    change _ ↔ On P _ _
    have cp : P.proj.Coords ![u,v,1] := Point.coords_affine ..
    constructor
    · split
      · simp
      · rename_i hv
        rw [Option.some.injEq,Prod.mk.injEq]
        rintro ⟨rfl,rfl⟩
        have hc := (cp.inChart_iff 1).mpr (isUnit_iff_ne_zero.mpr hv)
        obtain ⟨a,b,hp⟩ := (xz_iff P).mp ((Plane.xz.chart_contains ..).mpr hc)
        obtain ⟨j,k⟩ := hp.crossAff
        have bz : 1/v = b := (div_eq_iff hv).mpr (by rw [mul_comm]; exact k)
        rw [neg_div,neg_neg, div_eq_mul_one_div, bz,← j]
        exact hp
    · intro hp
      obtain ⟨j,k⟩ := hp.crossAff
      have hv : v ≠ 0 := by rintro rfl; simp at k
      have bz : 1/v = z := (div_eq_iff hv).mpr (by rw [mul_comm]; exact k)
      rw [_root_.ite_eq_right hv,neg_div,div_eq_mul_one_div,bz,← j,neg_neg]

local notation "v" => -dg (E.map (algebraMap ℚ ℝ))

def wave : ℝ →+ Points E ℝ :=
  (π E).symm.toAddMonoidHom.comp <| (G).exp.comp
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (v)).toAddMonoidHom

lemma wave_eq (t : ℝ) : π E (wave E t) = (G).exp (t • (v)) := (π E).apply_symm_apply _

lemma wave_unique (φ : ℝ →+ Points E ℝ) : IsExp E φ ↔ φ = wave E := by
  constructor
  · rintro ⟨a,b,da,db,h⟩
    let ψ := (π E).toAddMonoidHom.comp φ
    have hv : (G).HasVelocity ψ (v) := (velocity (map_zero _)).mpr
      ⟨-a,b,da.neg,db,h.mono fun _ ht => (chart ..).mp ht⟩
    ext t
    exact (π E).injective (((G).eq_exp_of_hasVelocity ψ _ hv t).trans (wave_eq E t).symm)
  · rintro rfl
    obtain ⟨a,b,da,db,h⟩ :=
      (velocity (by simp)).mp ((G).isExp_exp (v))
    refine ⟨-a,b,by simpa using da.neg,db,h.mono fun t ht => ?_⟩
    rw [chart,wave_eq,Pi.neg_apply,neg_neg]
    exact ht
end Voice

open Module

private lemma scalar {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (b : Basis Unit R M) (x : M) : (b.repr x ()) • b () = x := by
  simpa using b.sum_repr x

section
variable {M : Type} [AddCommGroup M] [Module ℝ M]

private lemma primitive (L : Submodule ℤ M) (b : Basis Unit ℝ M) (p : Basis Unit ℤ L) :
    IsLeast {t : ℝ | 0 < t ∧ t • b () ∈ L}
      |b.det (fun i => (p i).val)| := by
  let t := b.repr (p ()).val ()
  rw [Basis.det_apply,Matrix.det_unique]
  have e : t • b () = (p ()).val := scalar b _
  change IsLeast _ |t|
  constructor
  · have ne : t ≠ 0 := by
      intro h
      rw [h,zero_smul] at e
      exact p.ne_zero () (Subtype.ext e.symm)
    refine ⟨abs_pos.mpr ne, ?_⟩
    rcases abs_choice t with h|h
    · rw [h,e]; exact Subtype.prop _
    · rw [h,neg_smul,e]; exact L.neg_mem (Subtype.prop _)
  · rintro s ⟨hs,hm⟩
    let x : L := ⟨_,hm⟩
    let n := p.repr x ()
    have c : n • (p ()).val = s • b () := congrArg Subtype.val (scalar p x)
    rw [← e, ← Int.cast_smul_eq_zsmul ℝ, ← mul_smul] at c
    have g := smul_left_injective ℝ (b.ne_zero ()) c
    have h : n ≠ 0 := fun a => hs.ne' (by simpa [a] using g.symm)
    rw [← abs_of_pos hs,← g,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)

private lemma line (b : Basis Unit ℝ M) :
    ∃ e : ℝ ≃+ M, ∀ t, e t = t • b () :=
  ⟨AddEquiv.ofBijective (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b ())).toAddMonoidHom)
    ⟨smul_left_injective ℝ (b.ne_zero ()),fun x => ⟨_,scalar b x⟩⟩,
    fun _ => rfl⟩
end

private lemma basis_lattice (A : AV ℚ) (b : Basis Unit ℝ (A.LieOver ℝ)) :
    Nonempty (Basis Unit ℤ A.realLattice) := by
  have h : finrank ℤ A.realLattice = 1 := by
    rw [ZLattice.rank ℝ,finrank_eq_card_basis b]
    simp
  exact ⟨(finBasisOfFinrankEq ℤ _ h).reindex (Equiv.ofUnique _ _)⟩

private lemma match_real (A : AV ℚ) {M : Type} [AddCommGroup M] (i : M ≃+ A.pts ℝ)
    (b : Basis Unit ℚ A.Lie) (ner : A.IsNeronBasis b)
    (f : ℝ →+ M) (hf : ∀ t, i (f t) = A.expOver ℝ (t • A.lieExtend ℝ (b ()))) :
    ∃ t, IsLeast {s | 0 < s ∧ f s = 0} t ∧ A.period = t * f.range.index := by
  let c := A.lieBasisOver ℝ b
  have h (t) : i (f t) = A.expOver ℝ (t • c ()) := by
    rw [hf, GS.lieBasisOver_apply]
  obtain ⟨p⟩ := basis_lattice A c
  have test (t) : f t = 0 ↔ t • c () ∈ A.realLattice := by
    rw [GS.mem_realLattice,← h,map_eq_zero_iff _ i.injective]
  simp only [test]
  refine ⟨_,primitive _ c p,?_⟩
  obtain ⟨e,he⟩ := line c
  rw [A.period_eq_det' p b ner,GS.realComponents_eq_index,
    GS.index_range_eq_of_equiv f (A.expOver ℝ) e i (fun t => by rw [he,h])]
  exact mul_comm ..

open Voice

lemma period_iff {E : WeierstrassCurve ℚ} [E.IsElliptic] (m : Minimal E) (Ω : ℝ) :
    IsPeriod E Ω ↔ Ω = (ec E).toAV.period := by
  obtain ⟨b,hb,ner⟩ := basis_global m
  have h (t) : Voice.π E (wave E t) =
      (grp E).expOver ℝ (t • (grp E).lieExtend ℝ (b ())) := by
    rw [wave_eq,hb]
    change _ = (grp (E.map (algebraMap ℚ ℝ))).exp
      (t • (grp E).lieBaseChange (algebraMap ℚ ℝ) (-dg E))
    rw [map_neg,dg_bc]
  obtain ⟨t,s,k⟩ := match_real (ec E).toAV (Voice.π E) b ner (wave E) h
  constructor
  · rintro ⟨f,hf,z,hz,rfl⟩
    obtain rfl := (wave_unique E f).mp hf
    obtain rfl := hz.unique s
    exact k.symm
  · rintro rfl
    exact ⟨_,(wave_unique ..).mpr rfl,t,s,k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
