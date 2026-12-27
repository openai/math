module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Logarithmic frame

On plaques, logarithmic forms have a unique expansion as a sum of
monomials with regular coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


-- A chart calculation.
private lemma pi_decomp {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have e : x = ∑ i, x i • (Pi.single i 1 : ι → ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [e, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma chart_dv {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : Type} [TopologicalSpace W] {M : Scene W}
    {z : W → ι → ℂ} {g : (ι → ℂ) → W} {x : W}
    (h : M.LocalIso (Salon (ι → ℂ)) z g x)
    {f : W → ℂ} (hf : M.HolAt (Salon ℂ) f x) :
    ∃ c : ι → W → ℂ, (∀ i, M.HolAt (Salon ℂ) (c i) x) ∧
      ∀ᶠ y in 𝓝 x, M.dv f y = ∑ i, c i y • M.dv (fun x => z x i) y := by
  let F t := f (g t)
  have hh : (Salon (ι → ℂ)).HolAt (Salon ℂ) F (z x) :=
    h.hol_inv.trans_of_eq hf h.eq
  refine ⟨fun i y => fderiv ℂ F (z y) (Pi.single i 1),
    fun i => (h.hol.trans hh.fderiv).clm_apply (M.holAt_const _), ?_⟩
  filter_upwards [h.eventually,hf.eventually] with y k hy
  have kh : (Salon (ι → ℂ)).HolAt (Salon ℂ) F (z y) :=
    k.hol_inv.trans_of_eq hy k.eq
  have e : (fun y => F (z y)) =ᶠ[𝓝 y] f :=
    k.eventually.mono fun _ a => congrArg f a.eq
  have dv : M.dv f y =
      ((fderiv ℂ F (z y)).toLinearMap.restrictScalars ℝ).comp (M.dv z y) :=
    (M.dv_congr e.symm).trans ((k.smooth.dv_trans kh.smooth).trans
      (congrArg (fun t => t ∘ₗ M.dv z y) kh.D_salon))
  rw [dv]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sum_apply]
  refine (pi_decomp (M.dv z y v) (fderiv ℂ F (z y)).toLinearMap).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.smul_apply, k.smooth.dv_apply]
  rfl

namespace Boundary.Plaque

variable {D : Boundary X} (p : D.Plaque) {f : X.space.All → ℂ}

lemma df_coordFn {x : X.space.All} (hx : x ∈ p.c.region) (i : p.ι) :
    X.df (p.coordFn i) x = Blade.of ((p.c.dcoord hx (p.z i)).restrictScalars ℝ) :=
  X.df_value _ _ hx

/-- Algebraic formula, coefficients throughout plaque. -/
lemma df_value {x : X.space.All} (hx : x ∈ p.c.region) (a : p.c.S) :
    X.df (p.c.value a) x =
    ∑ i, p.c.value (p.coord.diff a i) x • X.df (p.coordFn i) x := by
  rw [X.df_value _ _ hx]
  simp only [df_coordFn p hx, ← map_smul, ← map_sum]
  refine congrArg Blade.of (LinearMap.ext fun v => ?_)
  rw [LinearMap.sum_apply]
  exact (p.coord.dcoord_expansion hx a v).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable {v : View R} {x : v.site X}

/-- Expansion of a differential, before puncturing. -/
lemma exists_df (hx : v.atPt x ∈ p.c.region) (hf : v.Reg f x) :
    ∃ c : p.ι → X.space.All → ℂ, (∀ i, v.Reg (c i) x) ∧
      X.Match (v.nh x) (X.df f) (∑ i, c i • X.df (p.coordFn i)) := by
  cases v with
  | alg =>
    obtain ⟨s,a,hx,he⟩ := Sch.AlgAt.exists_away hf p.c hx
    let q := p.shrink (p.c.away_le s)
    refine ⟨fun i => q.c.value (q.coord.diff a i), fun i => q.c.algAt hx _, ?_⟩
    refine (df_nh (x := x) ((q.c.region_mem hx).mono fun _ hy => he hy)).trans ?_
    filter_upwards [q.c.region_mem hx] with y hy
    rw [Finset.sum_apply]
    refine (q.df_value hy a).trans (Finset.sum_congr rfl fun i _ => ?_)
    have e : q.coordFn i =ᶠ[X.thread y] p.coordFn i :=
      ((q.c.region_mem hy).filter_mono (X.thread_le .alg y)).mono fun _ hz =>
        p.shrink_coordFn _ i hz
    rw [X.df_congr e]
    rfl
  | hol r =>
    change X.space.pt r at x; change p.c.contains x at hx
    obtain ⟨_,h⟩ := p.localIso hx
    obtain ⟨c,hc,e⟩ := chart_dv h ((X.reg_hol _ _ _).mp hf)
    choose b hb using fun i =>
      (Sch.All.injective_mk r).surjective_comp_right (c i)
    change ∀ i, (fun y => b i ⟨r,y⟩) = c i at hb
    refine ⟨b, fun i => ?_, ?_⟩
    · rw [X.reg_hol]
      exact (hb i).symm ▸ hc i
    refine eventually_map.mpr ?_
    filter_upwards [e,hf.eventually,p.c.eventually_contains hx] with y he hy hy'
    rw [X.df_apply _ _ _ hy, he, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k : X.FiberReg (p.coordFn i) ⟨r,y⟩ := .of_algAt (p.coord_algAt hy' _)
    rw [map_smul, Pi.smul_apply', X.df_apply _ _ _ k, ← hb i]
    rfl

lemma exists_df_atom (hx : v.atPt x ∈ p.c.region) (hf : v.Reg f x) :
    ∃ c : p.ι → X.space.All → ℂ, (∀ i, v.Reg (c i) x) ∧
      X.Match (D.punct v x) (X.df f) (∑ i, c i • p.atom i) := by
  obtain ⟨b,hb,e⟩ := p.exists_df hx hf
  refine ⟨fun i => b i * p.denom i,
    fun i => (hb i).mul (p.clears_denom hx i).reg,
    (e.filter_mono (D.punct_le_nh v x)).trans (.sum fun i _ => ?_)⟩
  rw [mul_smul]
  exact (p.match_atom hx i).symm.smul .rfl

section

variable {y : X.space.All} (hy : y ∈ p.c.region)

lemma card_eq_finrank (hy : y ∈ p.c.region) :
    Fintype.card p.ι = Module.finrank ℂ (X.space.Tangent y.pt) := by
  rw [(p.coord.equiv hy).finrank_eq, Module.finrank_fintype_fun_eq_card]

def atomCov (hy : y ∈ p.c.region) (i : p.ι) :
    Cov (X.space.Tangent y.pt) :=
  (p.denom i y)⁻¹ • (p.c.dcoord hy (p.z i)).restrictScalars ℝ

lemma atom_apply (i : p.ι) : p.atom i y = Blade.of (p.atomCov hy i) := by
  rw [atom_eq, Pi.smul_apply', df_coordFn p hy, atomCov, map_smul]; rfl

lemma mono_apply_of_mem (s : Finset p.ι) :
    p.mono s y = Blade.mono (p.atomCov hy) s :=
  (p.mono_apply s y).trans (pword_congr fun _ _ => p.atom_apply hy _)

lemma atomCov_surj (hin : y ∈ D.Inner) (a : p.ι → ℂ) :
    ∃ v, ∀ i, p.atomCov hy i v = a i := by
  obtain ⟨v,hv⟩ := (p.coord.equiv hy).surjective fun i => p.denom i y * a i
  refine ⟨v, fun i => ?_⟩
  change (p.denom i y)⁻¹ * (p.coord.equiv hy v i) = a i
  rw [hv]
  exact inv_mul_cancel_left₀ (p.denom_ne hy hin i) _

lemma independent_atomCov (hin : y ∈ D.Inner) :
    LinearIndependent ℂ (p.atomCov hy) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  obtain ⟨v,hv⟩ := p.atomCov_surj hy hin (Pi.single i 1)
  have := LinearMap.congr_fun h v
  simpa [LinearMap.sum_apply, hv, Pi.single_apply] using this

include hy

lemma independent_mono (hin : y ∈ D.Inner) :
    LinearIndependent ℂ (fun s => p.mono s y) := by
  simp only [p.mono_apply_of_mem hy]
  exact Blade.linearIndependent_mono _ (p.independent_atomCov hy hin)

lemma coeff_eq (hin : y ∈ D.Inner) (a b : Finset p.ι → ℂ)
    (e : ∑ s, a s • p.mono s y = ∑ s, b s • p.mono s y) (s) :
    a s = b s :=
  Fintype.linearIndependent_iffₛ.mp (p.independent_mono hy hin) a b e s

end

/-- Uniqueness of local expansions. -/
lemma unique_mono (hx : v.atPt x ∈ p.c.region)
    {a b : Finset p.ι → X.space.All → ℂ}
    (ha : ∀ s, v.Reg (a s) x) (hb : ∀ s, v.Reg (b s) x)
    (e : X.Match (D.punct v x)
      (∑ s, a s • p.mono s) (∑ s, b s • p.mono s)) (s) :
    a s =ᶠ[v.nh x] b s := by
  apply reg_eq_of_punct (D := D) (ha s) (hb s)
  filter_upwards [(p.c.region_mem hx).filter_mono (D.punct_le v x), D.punct_inner v x, e]
    with y hy hin he
  exact p.coeff_eq hy hin (fun i => a i y) (fun i => b i y)
    (by rwa [Finset.sum_apply, Finset.sum_apply] at he) s

/-! ## Local expansion -/

variable {α β : X.Raw}

/-- Existence of a regular coefficient expansion at a germ. -/
def Expands (v : View R) (x : v.site X) (α : X.Raw) :=
  ∃ a : Finset p.ι → X.space.All → ℂ, (∀ s, v.Reg (a s) x) ∧
    X.Match (D.punct v x) α (∑ s, a s • p.mono s)

namespace Expands

variable {p}

lemma valid (h : p.Expands v x α) (hx : v.atPt x ∈ p.c.region) : D.Valid v α x :=
  let ⟨_,ha,e⟩ := h
  (Valid.sum _ (fun s _ => (p.valid_mono hx s).smul (ha s))).congr e

lemma congr (h : p.Expands v x α) (e : X.Match (D.punct v x) β α) :
    p.Expands v x β :=
  let ⟨a,ha,k⟩ := h; ⟨a,ha,e.trans k⟩

lemma zero : p.Expands v x 0 :=
  ⟨fun _ => 0, fun _ => .zero, by simp only [zero_smul, Finset.sum_const_zero]; exact .rfl⟩

lemma add (h : p.Expands v x α) (k : p.Expands v x β) :
    p.Expands v x (α+β) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,d⟩ := k
  exact ⟨_, fun s => (ha s).add (hb s), by
    simp only [add_smul, Finset.sum_add_distrib]; exact e.add d⟩

lemma sum {I : Type*} (s : Finset I) {a : I → X.Raw}
    (h : ∀ i ∈ s, p.Expands v x (a i)) :
    p.Expands v x (∑ i ∈ s, a i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma smul (h : p.Expands v x α) (hf : v.Reg f x) :
    p.Expands v x (f • α) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨_, fun s => hf.mul (ha s), by
    simp only [mul_smul, ← Finset.smul_sum]; exact e.smul .rfl⟩

lemma mono (s : Finset p.ι) : p.Expands v x (p.mono s) := by
  refine ⟨fun t => if t = s then 1 else 0, fun t => ?_, ?_⟩
  · beta_reduce
    split
    · exact .one
    · exact .zero
  · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact .rfl

lemma fn (hf : v.Reg f x) : p.Expands v x (X.fn f) := by
  simpa only [p.mono_empty, ← X.fn_mul, mul_one] using
    (mono (p := p) ∅).smul hf

lemma atom_mul (h : p.Expands v x α) (i : p.ι) :
    p.Expands v x (p.atom i * α) := by
  obtain ⟨a,ha,e⟩ := h
  refine congr ?_ ((QP.Match.refl _).mul e)
  rw [Finset.mul_sum]
  refine sum _ fun s _ => ?_
  rw [mul_smul_comm]
  by_cases hi : i ∈ s
  · rw [p.atom_mul_mono_zero hi, smul_zero]; exact zero
  rw [p.atom_mul_mono hi, smul_comm (a s), ← smul_assoc]
  exact (mono _).smul ((ha s).sign _)

lemma df_mul (h : p.Expands v x α) (hx : v.atPt x ∈ p.c.region) (hf : v.Reg f x) :
    p.Expands v x (X.df f * α) := by
  obtain ⟨_,hc,e⟩ := p.exists_df_atom hx hf
  refine congr ?_ (e.mul .rfl)
  rw [Finset.sum_mul]
  refine sum _ fun i _ => ?_
  rw [smul_mul_assoc]
  exact (h.atom_mul i).smul (hc i)

/-- Expansion of ordinary forms does not need good base. -/
lemma ordinary (hx : v.atPt x ∈ p.c.region) (h : (none X).Valid v α x) :
    p.Expands v x α :=
  h.induct_none _ fn add (fun hf k => k.df_mul hx hf)
    (fun k e => k.congr (e.filter_mono (D.punct_le_nh v x)))

end Expands

lemma expands [GoodBase R] (hx : v.atPt x ∈ p.c.region) (h : D.Valid v α x) :
    p.Expands v x α :=
  p.induct_valid hx (p.Expands v x)
    Expands.fn Expands.add (fun hf k => k.df_mul hx hf)
    (fun i k => by rw [← p.atom_slot i]; exact k.atom_mul _) Expands.congr h

/-- Characterization of valid germs by local expansion. -/
lemma valid_iff [GoodBase R] (hx : v.atPt x ∈ p.c.region) :
    D.Valid v α x ↔ p.Expands v x α :=
  ⟨p.expands hx, fun h => h.valid hx⟩

/-! ## Coefficients on opens -/

lemma exists_mono_on {U : Set (v.site X)} (ho : IsOpen U)
    (hs : ∀ x ∈ U, v.atPt x ∈ p.c.region)
    (h : ∀ x ∈ U, p.Expands v x α) :
    ∃ a : Finset p.ι → X.space.All → ℂ, (∀ x ∈ U, ∀ s, v.Reg (a s) x) ∧
      ∀ x ∈ U, v.atPt x ∈ D.Inner →
        α (v.atPt x) = ∑ s, a s (v.atPt x) • p.mono s (v.atPt x) := by
  unfold Expands at h
  choose! c hc he using h
  choose a ha using fun s =>
    v.injective_atPt.surjective_comp_right (fun x => c x s (v.atPt x))
  have ea s x : a s (v.atPt x) = c x s (v.atPt x) := congrFun (ha s) x
  refine ⟨a, fun x hx s => ?_, fun x hx hin => ?_⟩
  · apply (hc x hx s).congr
    apply v.eventually_nh.mpr
    filter_upwards [ho.mem_nhds hx, D.punct_persistent v (he x hx),
      eventually_all.mpr (fun t => (hc x hx t).eventually)] with y hy e k
    exact (ea s y).trans
      (v.center (p.unique_mono (hs y hy) (hc y hy) k ((he y hy).symm.trans e) s))
  · have e := ((D.eventually_punct v).mp (he x hx)).self_of_nhds hin
    simp only [ea]
    rwa [Finset.sum_apply] at e

section
variable [GoodBase R]

lemma eq_of_mono (a b : Finset p.ι → p.c.S)
    (he : ∀ x ∈ p.c.region, x ∈ D.Inner →
      ∑ s, p.c.value (a s) x • p.mono s x = ∑ s, p.c.value (b s) x • p.mono s x) :
    a = b := by
  funext s
  apply p.c.eq_of_value
  intro x hx
  have e : p.c.value (a s) =ᶠ[D.punct .alg x] p.c.value (b s) :=
    (D.eventually_punct .alg).mpr <| (p.c.region_mem hx).mono fun y hy hin =>
      p.coeff_eq hy hin (fun i => p.c.value (a i) y) (fun i => p.c.value (b i) y)
        (he y hy hin) s
  exact EventuallyEq.eq_of_nhds
    (reg_eq_of_punct (v := .alg) (p.c.algAt hx _) (p.c.algAt hx _) e)

/-- Global expansion on a plaque. -/
lemma existsUnique_mono (α : X.Raw) (ha : ∀ x ∈ p.c.region, D.Valid .alg α x) :
    ∃! f : Finset p.ι → p.c.S, ∀ x ∈ p.c.region, x ∈ D.Inner →
      α x = ∑ s, p.c.value (f s) x • p.mono s x := by
  obtain ⟨a,h,e⟩ := p.exists_mono_on (v := .alg) p.c.isOpen_region
    (fun _ => id) (fun x hx => p.expands hx (ha x hx))
  choose f hf using fun s => p.c.exists_value (a s) (fun x hx => h x hx s)
  have hf' : ∀ x ∈ p.c.region, x ∈ D.Inner →
      α x = ∑ s, p.c.value (f s) x • p.mono s x :=
    fun x hx hin => (e x hx hin).trans <| Finset.sum_congr rfl fun s _ =>
      congrArg (· • p.mono s x) (hf s hx)
  exact ⟨f, hf', fun g hg => p.eq_of_mono _ _ fun x hx hin =>
    (hg x hx hin).symm.trans (hf' x hx hin)⟩

end

/-- Above plaque dimension, expansion forces vanishing. -/
lemma Expands.high {p : D.Plaque} (h : p.Expands v x α)
    {n : ℤ} (hn : Fintype.card p.ι < n) :
    X.Match (D.punct v x) (X.part n α) 0 := by
  obtain ⟨a,_,e⟩ := h
  refine (e.part n).trans (.of_eq ?_)
  rw [map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [← QP.fn_mul]
  exact ((X.deg_fn _).mul (p.deg_mono s)).zero_of_ne
    (by have := s.card_le_univ; omega)

end Boundary.Plaque

namespace Boundary.Valid

variable {D : Boundary X} {v : View R} {x : v.site X} {α : X.Raw}

/-- Vanishing above tangent dimension. -/
lemma high (h : D.Valid v α x) {n : ℤ}
    (hn : Module.finrank ℂ (X.space.Tangent (v.atPt x).pt) < n) :
    X.Match (D.punct v x) (X.part n α) 0 := by
  obtain ⟨p,hp⟩ := D.exists_plaque (v.atPt x)
  rw [← p.card_eq_finrank hp.mem] at hn
  apply (D.eventually_punct v).mpr
  filter_upwards [h.eventually,
    (v.continuous_atPt.tendsto x).eventually (p.c.region_mem hp.mem)]
    with y k hy hin
  have e : p.Expands v y α := .ordinary hy ((valid_inner hin).mp k)
  exact ((D.eventually_punct v).mp (e.high hn)).self_of_nhds hin

end Boundary.Valid
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
