module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
Primitives of cusp forms and periods on rational endpoints.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane Filter Auto CongruenceSubgroup
open scoped Topology MatrixGroups ModularForm Manifold Real OnePoint
local notation "𝟚" => (2 : ℤ)

/-- Normalized derivative of F equals f. -/
@[expose] def IsPrimitive (f F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (2*π*Complex.I * f z) z

variable {f g F G : ℍ → ℂ}

namespace IsPrimitive

theorem holo (h : IsPrimitive f F) : MDiff F :=
  fun z => mdifferentiableAt_iff.mpr (h z).differentiableAt


theorem zero : IsPrimitive 0 0 := by
  intro z
  rw [Pi.zero_apply, mul_zero]
  exact hasDerivAt_const _ _

theorem add (h : IsPrimitive f F) (h' : IsPrimitive g G) :
    IsPrimitive (f+g) (F+G) := by
  intro z
  rw [Pi.add_apply,mul_add]
  exact (h z).add (h' z)

theorem smul (h : IsPrimitive f F) (c : ℂ) : IsPrimitive (c • f) (c • F) := by
  intro z
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact (h z).const_mul c

theorem unique (h : IsPrimitive f F) (h' : IsPrimitive g F) : f = g :=
  funext fun z => mul_left_cancel₀ Complex.two_pi_I_ne_zero ((h z).unique (h' z))

theorem comp (h : IsPrimitive f F) (r : GQ) :
    IsPrimitive (f ∣[𝟚] r) (fun z => F (r.real • z)) := by
  intro z
  have he := (h (r.real • ofComplex (z:ℂ))).comp (z:ℂ) (h := fun w => (↑(r.real • ofComplex w) : ℂ))
    (hasStrictDerivAt_smul r.det_real_pos z).hasDerivAt
  rw [GQ.slash_def, ModularForm.slash_apply, GQ.sigma_real,abs_of_pos r.det_real_pos]
  simp only [Function.comp_def, ofComplex_apply] at he
  convert! he using 1
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  rw [show (2:ℤ)-1 = 1 by rfl, zpow_one,zpow_neg, zpow_ofNat, div_eq_mul_inv]
  simp only [mul_assoc]


theorem sub_const (h : IsPrimitive f F) (h' : IsPrimitive f G) :
    ∃ c : ℂ, ∀ z, F z - G z = c := by
  have hu : IsPreconnected upperHalfPlaneSet :=
    range_coe ▸ isPreconnected_range continuous_coe
  have hd (x) (hx : x ∈ upperHalfPlaneSet) :
      HasDerivAt (fun w => F (ofComplex w) - G (ofComplex w)) 0 x := by
    simpa using! (h ⟨x,hx⟩).sub (h' ⟨x,hx⟩)
  obtain ⟨c,hc⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero hu
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  exact ⟨c,fun z => by simpa using hc z z.2⟩

theorem sub_const_limit (h : IsPrimitive f F) (h' : IsPrimitive f G)
    {l : Filter ℍ} [l.NeBot] {s t : ℂ} (hF : Tendsto F l (𝓝 s)) (hG : Tendsto G l (𝓝 t))
    (z : ℍ) : F z - G z = s - t := by
  obtain ⟨c,hc⟩ := h.sub_const h'
  rw [hc]
  exact tendsto_nhds_unique (by simp [hc]) (hF.sub hG)

end IsPrimitive


variable {a : ℕ → ℂ} {w : ℝ}

theorem QSeries.primitive (h : QSeries w f a) (hw : 0 < w) (hf : Controlled f)
    (h0 : a 0 = 0) :
    ∃ F, IsPrimitive f F ∧ QSeries w F (fun n => a n / n * w) ∧ Controlled F ∧
      Tendsto F atImInfty (𝓝 0) := by
  have ha := hf.qcoef_growth hw (h.period hw.ne')
  rw [h.qcoef_eq hw] at ha
  let b (n) := a n / n * w
  have hb : PolyGrowth b := by
    refine (Bound.Poly.mul ha (Bound.Poly.const _ ‖(w:ℂ)‖)).of_le' fun n => ?_
    rw [abs_norm]
    simp only [b,norm_mul,norm_div,Complex.norm_natCast]
    rcases n with _|n
    · simp [h0]
    · gcongr
      exact div_le_self (norm_nonneg _) (by simp)
  obtain ⟨hs,hc⟩ := hb.qsum_spec hw
  refine ⟨_,?_, hs,hc, by simpa [b] using hs.limit hw⟩
  have eq : (fun n : ℕ => b n * (n/w)) = a := by
    funext n
    by_cases hn : n = 0
    · simp [hn,h0]
    unfold b
    field_simp [hw.ne']
  have hd := hs.normalizedDeriv hw
  rw [eq] at hd
  intro z
  rw [h.ext hd, mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  exact (mdifferentiableAt_iff.mp (hc.holo z)).hasDerivAt


/-- Approach a rational endpoint in a horoball. -/
@[expose] def cuspFilter (a : OnePoint ℚ) : Filter ℍ :=
  map (fun z => (GQ.int (GQ.exists_int a).choose).real • z) atImInfty

instance (a : OnePoint ℚ) : (cuspFilter a).NeBot := by
  unfold cuspFilter
  infer_instance

private theorem cuspFilter_mono (r s : GQ)
    (h : r • (∞ : OnePoint ℚ) = s • ∞) :
    map (r.real • ·) atImInfty ≤ map (s.real • ·) atImInfty := by
  have he : (s⁻¹ * r) • (∞ : OnePoint ℚ) = ∞ := by rw [mul_smul,h,inv_smul_smul]
  have he' : (s⁻¹ * r).real 1 0 = 0 := by
    rw [GQ.real_apply, (GQ.smul_infty_eq _).mp he, Rat.cast_zero]
  rw [← mul_inv_cancel_left s r, map_mul, show (fun z : ℍ => (s.real * (s⁻¹*r).real) • z) =
    (s.real • ·) ∘ ((s⁻¹*r).real • ·) from funext fun _ => mul_smul ..,
    ← map_map]
  exact map_mono (tendsto_smul_atImInfty he')

theorem cuspFilter_eq (r : GQ) :
    cuspFilter (r • ∞) = map (r.real • ·) atImInfty := by
  have h := (GQ.exists_int (r • ∞)).choose_spec
  exact le_antisymm (cuspFilter_mono _ _ h) (cuspFilter_mono _ _ h.symm)


@[simp] theorem cuspFilter_infty : cuspFilter ∞ = atImInfty := by
  simpa using cuspFilter_eq 1

theorem tendsto_cuspFilter (r : GQ) (a) :
    Tendsto (r.real • ·) (cuspFilter a) (cuspFilter (r • a)) := by
  obtain ⟨s,rfl⟩ := GQ.exists_int a
  apply le_of_eq
  rw [cuspFilter_eq, ← mul_smul, cuspFilter_eq,map_map,map_mul]
  simp [Function.comp_def,mul_smul]

variable {N : ℕ} [NeZero N]

theorem IsCuspForm.primitive (h : IsCuspForm (Gamma N) 2 f) :
    ∃ F, IsPrimitive f F ∧ Controlled F ∧ Tendsto F atImInfty (𝓝 0) := by
  have hs := h.form.qseries
  have hw : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hv := h.vanishing 1
  rw [SlashAction.slash_one] at hv
  obtain ⟨F,hF,-,h'⟩ := hs.primitive hw h.controlled ((hs.vanishes_iff hw).mp hv)
  exact ⟨F,hF,h'⟩

omit [NeZero N] in
theorem IsCuspForm.slash_gamma {k : ℤ} (h : IsCuspForm (Gamma N) k f) (γ : SL(2,ℤ)) :
    IsCuspForm (Gamma N) k (f ∣[k] γ) :=
  ⟨h.form.slash_gamma γ, fun δ => by rw [← SlashAction.slash_mul]; exact h.vanishing _⟩


theorem IsPrimitive.limit (h : IsPrimitive f F) (hf : IsCuspForm (Gamma N) 2 f)
    (a : OnePoint ℚ) : ∃ c, Tendsto F (cuspFilter a) (𝓝 c) := by
  obtain ⟨γ,rfl⟩ := GQ.exists_int a
  rw [cuspFilter_eq]
  obtain ⟨G,hg,-,hl⟩ := (hf.slash_gamma γ).primitive
  rw [← GQ.slash_int] at hg
  obtain ⟨c,hc⟩ := (h.comp (GQ.int γ)).sub_const hg
  refine ⟨_,tendsto_map'_iff.mpr ((tendsto_const_nhds (x:=c)).add hl |>.congr fun z => ?_)⟩
  exact (sub_eq_iff_eq_add.mp (hc z)).symm


private def HasEdge (a b : OnePoint ℚ) (f : ℍ → ℂ) (c : ℂ) : Prop :=
  ∃ F, IsPrimitive f F ∧ ∃ s t, Tendsto F (cuspFilter a) (𝓝 s) ∧
    Tendsto F (cuspFilter b) (𝓝 t) ∧ c = t - s

variable {u v w' : OnePoint ℚ} {s t : ℂ}

private theorem edge_unique (h : HasEdge u v f s) (h' : HasEdge u v f t) : s = t := by
  obtain ⟨F,hF,_,_,ha,hb,rfl⟩ := h
  obtain ⟨G,hG,_,_,ha',hb',rfl⟩ := h'
  let z : ℍ := default
  linear_combination hF.sub_const_limit hG ha ha' z - hF.sub_const_limit hG hb hb' z

private theorem edge_add (h : HasEdge u v f s) (h' : HasEdge u v g t) :
    HasEdge u v (f+g) (s+t) := by
  obtain ⟨F,hF,_,_,ha,hb,rfl⟩ := h
  obtain ⟨G,hG,_,_,ha',hb',rfl⟩ := h'
  exact ⟨_,hF.add hG,_,_,ha.add ha',hb.add hb',sub_add_sub_comm ..⟩

private theorem edge_smul (h : HasEdge u v f s) (c : ℂ) : HasEdge u v (c • f) (c • s) := by
  obtain ⟨F,hF,_,_,ha,hb,rfl⟩ := h
  exact ⟨_,hF.smul c,_,_,ha.const_smul c,hb.const_smul c,smul_sub ..⟩


private theorem edge_exists (u v : OnePoint ℚ) :
    ∃ L : (ℍ → ℂ) →ₗ[ℂ] ℂ, ∀ f c, HasEdge u v f c → L f = c := by
  let V : Submodule ℂ (ℍ → ℂ) :=
    { carrier := {f | ∃ c, HasEdge u v f c}
      zero_mem' := ⟨_,_,IsPrimitive.zero,_,_,tendsto_const_nhds,tendsto_const_nhds,rfl⟩
      add_mem' := by
        rintro _ _ ⟨_,h⟩ ⟨_,h'⟩
        exact ⟨_, edge_add h h'⟩
      smul_mem' := by
        rintro c _ ⟨_,h⟩
        exact ⟨_, edge_smul h c⟩ }
  choose c hc using show ∀ f : V, ∃ s, HasEdge u v f s from fun f => f.property
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := c
      map_add' := fun _ _ => edge_unique (hc _) (edge_add (hc _) (hc _))
      map_smul' := fun _ _ => edge_unique (hc _) (edge_smul (hc _) _) }
  obtain ⟨L',he⟩ := L.exists_extend
  refine ⟨L',fun f s h => ?_⟩
  let f' : V := ⟨f,s,h⟩
  exact (LinearMap.congr_fun he f').trans (edge_unique (hc f') h)


/-- Eichler integral between rational endpoints on cusp forms
(arbitrarily extended to a linear map on all functions). -/
def edge (u v : OnePoint ℚ) : (ℍ → ℂ) →ₗ[ℂ] ℂ := (edge_exists u v).choose

theorem IsPrimitive.edge_eq (h : IsPrimitive f F)
    (ha : Tendsto F (cuspFilter u) (𝓝 s)) (hb : Tendsto F (cuspFilter v) (𝓝 t)) :
    edge u v f = t - s :=
  (edge_exists u v).choose_spec _ _ ⟨_,h,_,_,ha,hb,rfl⟩

namespace IsCuspForm

theorem edge_triangle (hf : IsCuspForm (Gamma N) 2 f) (u v w' : OnePoint ℚ) :
    edge u v f + edge v w' f = edge u w' f := by
  obtain ⟨F,hF,-⟩ := hf.primitive
  obtain ⟨_,hu⟩ := hF.limit hf u
  obtain ⟨_,hv⟩ := hF.limit hf v
  obtain ⟨_,hw⟩ := hF.limit hf w'
  rw [hF.edge_eq hu hv,hF.edge_eq hv hw,hF.edge_eq hu hw]
  abel

theorem edge_slash (hf : IsCuspForm (Gamma N) 2 f) (r : GQ) (u v) :
    edge u v (f ∣[𝟚] r) = edge (r • u) (r • v) f := by
  obtain ⟨F,hF,-⟩ := hf.primitive
  obtain ⟨_,hu⟩ := hF.limit hf (r • u)
  obtain ⟨_,hv⟩ := hF.limit hf (r • v)
  rw [hF.edge_eq hu hv]
  exact (hF.comp r).edge_eq (hu.comp (tendsto_cuspFilter ..)) (hv.comp (tendsto_cuspFilter ..))


theorem of_edge_zero (hf : IsCuspForm (Gamma N) 2 f) (h : ∀ u v, edge u v f = 0) :
    f = 0 := by
  obtain ⟨F,hF,hc,h0⟩ := hf.primitive
  rw [← cuspFilter_infty] at h0
  have hb (u) : Tendsto F (cuspFilter u) (𝓝 0) := by
    obtain ⟨s,hs⟩ := hF.limit hf u
    have e := hF.edge_eq h0 hs
    rw [h,sub_zero] at e
    rwa [e]
  have hm : IsForm (Gamma N) 0 F := by
    refine ⟨hc, fun γ hγ => ?_⟩
    have hh := hF.comp (GQ.int γ)
    rw [GQ.slash_int,hf.invariant _ hγ] at hh
    funext z
    have e := hh.sub_const_limit hF ((hb _).comp (tendsto_cuspFilter _ ∞)) h0 z
    rw [sub_self, sub_eq_zero] at e
    rw [← GQ.slash_int,GQ.slash_apply,e]
    simp
  obtain ⟨c,rfl⟩ := hm.eq_const
  have : c = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  subst c
  exact hF.unique .zero

end IsCuspForm


theorem IsPrimitive.limit_int (h : IsPrimitive f F) (hf : IsCuspForm (Gamma N) 2 f)
    (γ : SL(2,ℤ)) :
    ∃ c, Tendsto (fun z => F (γ • z)) atImInfty (𝓝 c) := by
  obtain ⟨c,hc⟩ := h.limit hf ((GQ.int γ) • ∞)
  rw [cuspFilter_eq,GQ.real_int,tendsto_map'_iff] at hc
  exact ⟨c,hc⟩

theorem IsPrimitive.transform (h : IsPrimitive f F) {γ : SL(2,ℤ)}
    (hf : f ∣[𝟚] γ = f) : ∃ c, ∀ z, F (γ • z) = F z + c := by
  have h' := h.comp (GQ.int γ)
  rw [GQ.slash_int,hf,GQ.real_int] at h'
  obtain ⟨c,hc⟩ := h'.sub_const h
  exact ⟨c,fun z => (sub_eq_iff_eq_add'.mp (hc z))⟩

theorem QSeries.primitive_one (h : QSeries 1 f a)
    {Γ : Subgroup SL(2,ℤ)} (hf : IsCuspForm Γ 2 f) :
    ∃ F, IsPrimitive f F ∧ QSeries 1 F (fun n => a n / n) := by
  have hv := hf.vanishing 1
  rw [SlashAction.slash_one] at hv
  obtain ⟨F,hF,hq,-⟩ :=
    h.primitive zero_lt_one hf.controlled ((h.vanishes_iff zero_lt_one).mp hv)
  exact ⟨F,hF,by simpa using hq⟩


namespace IsCuspForm

theorem edge_self (hf : IsCuspForm (Gamma N) 2 f) (u : OnePoint ℚ) :
    edge u u f = 0 := by
  simpa using hf.edge_triangle u u u

theorem edge_swap (hf : IsCuspForm (Gamma N) 2 f) (u v : OnePoint ℚ) :
    edge u v f = -edge v u f := by
  rw [eq_neg_iff_add_eq_zero, hf.edge_triangle,hf.edge_self]


open ModularGroup (S T)

abbrev Side (N : ℕ) := SL(2,ℤ) ⧸ Gamma N

private def tip (γ : SL(2,ℤ)) : OnePoint ℚ := GQ.int γ • ∞

def Side.start (i : Side N) := tip i.out
def Side.finish (i : Side N) := tip (i.out * S)

@[expose] def Side.value (i : Side N) := edge i.start i.finish

theorem edge_induct (hf : IsCuspForm (Gamma N) 2 f)
    (M : Submodule ℤ ℂ) (h : ∀ i : Side N, i.value f ∈ M) (u v : OnePoint ℚ) :
    edge u v f ∈ M := by
  suffices ∀ γ δ, edge (tip δ) (tip (δ*γ)) f ∈ M by
    obtain ⟨a,rfl⟩ := GQ.exists_int u
    obtain ⟨b,rfl⟩ := GQ.exists_int v
    simpa only [mul_inv_cancel_left] using! this (a⁻¹*b) a
  intro γ
  have hg : γ ∈ Subgroup.closure {S,T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | one => intro δ; rw [mul_one,hf.edge_self]; exact M.zero_mem
  | mul x y _ _ ih jh =>
    intro δ
    rw [← mul_assoc,← hf.edge_triangle _ (tip (δ*x))]
    exact M.add_mem (ih _) (jh _)
  | inv x _ ih =>
    intro δ
    rw [hf.edge_swap]
    apply M.neg_mem
    simpa using ih (δ*x⁻¹)

  | mem x hx =>
    intro δ
    rcases hx with rfl | hx
    · let i : Side N := δ
      let σ := δ / i.out
      have : (Gamma N).Normal := Gamma_normal N
      have he : σ ∈ Gamma N :=
        QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq i).symm
      rw [show δ = σ * i.out from (div_mul_cancel ..).symm, mul_assoc]
      simp only [tip,map_mul,mul_smul]
      rw [← hf.edge_slash,GQ.slash_int,hf.invariant _ he]
      simpa [Side.value,Side.start,Side.finish,tip,mul_smul] using h i
    · rw [show x = T from hx, show tip (δ*T) = tip δ from by
        simp [tip,mul_smul,ModularGroup.coe_T], hf.edge_self]
      exact M.zero_mem

private def edge_pack (N : ℕ) :
    (submodule (Gamma N) 2) →ₗ[ℂ] (Side N → ℂ) :=
  LinearMap.pi fun i => i.value.comp (submodule ..).subtype

private theorem edge_ker : (edge_pack N).ker = ⊥ := by
  rw [eq_bot_iff]
  intro f h
  change edge_pack N f = 0 at h
  change f = 0
  have hf : IsCuspForm (Gamma N) 2 f := f.property
  exact Subtype.ext (hf.of_edge_zero (hf.edge_induct ⊥ (congrFun h)))


theorem finite_two (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (submodule (Gamma N) 2) :=
  .of_injective (edge_pack N) (LinearMap.ker_eq_bot.mp edge_ker)

theorem in_edges [Fintype (Side N)]
    (L : submodule (Gamma N) 2 →ₗ[ℂ] ℂ) :
    ∃ c : Side N → ℂ, ∀ f, L f = ∑ i, c i * i.value f := by
  classical
  obtain ⟨s,hs⟩ := (edge_pack N).exists_leftInverse_of_injective edge_ker
  refine ⟨fun i => L (s (Pi.single i 1)), fun f => ?_⟩
  let v := edge_pack N f
  have e : f = s (∑ i, Pi.single i (v i)) := by
    rw [Finset.univ_sum_single]; exact (LinearMap.congr_fun hs f).symm
  nth_rw 1 [e]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (v i) = v i • Pi.single i (1:ℂ) by
    rw [← Pi.single_smul,smul_eq_mul,mul_one], map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

variable (N)

def qmap : (submodule (Gamma N) 2) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f := qcoef N f
  map_add' f g :=
    (QSeries.add (IsForm.qseries f.property.1) (IsForm.qseries g.property.1)).qcoef_eq
      (by exact_mod_cast NeZero.pos N)
  map_smul' c f :=
    ((IsForm.qseries f.property.1).smul c).qcoef_eq (by exact_mod_cast NeZero.pos N)


theorem qmap_spec (f) : QSeries N (f : submodule (Gamma N) 2) (qmap N f) :=
  IsForm.qseries f.property.1

theorem qmap_eq {f : submodule (Gamma N) 2} (h : QSeries 1 f a) :
    qmap N f = fun n => if N ∣ n then a (n/N) else 0 := by
  have hs := h.widen (NeZero.pos N)
  rw [mul_one] at hs
  exact (qmap_spec N f).unique hs (by exact_mod_cast NeZero.pos N)

theorem q_in_edges [Fintype (Side N)] (n : ℕ) :
    ∃ c : Side N → ℂ, ∀ {f : ℍ → ℂ} {a : ℕ → ℂ},
      IsCuspForm (Gamma N) 2 f → QSeries 1 f a → a n = ∑ i, c i * i.value f := by
  obtain ⟨c,hc⟩ := in_edges ((LinearMap.proj (N*n)).comp (qmap N))
  refine ⟨c,fun {f a} hf h => Eq.trans ?_ (hc ⟨f,hf⟩)⟩
  change _ = qmap N ⟨f,hf⟩ (N*n)
  rw [qmap_eq _ h]
  dsimp only
  rw [_root_.ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ (NeZero.pos N)]

end IsCuspForm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
