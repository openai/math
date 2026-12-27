module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Moving
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.API

/-!
# Separating sheets over a basic affine open

Obtain a continuous function separating the sheets at a chosen
point, with fiber polynomials having regular coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Plate.Retro
open Function _root_.Topology Topology Filter Metric

variable {ι : Type} [Fintype ι] {T : Type} [TopologicalSpace T]

variable (d : MvPolynomial ι ℂ)

local notation "B" => Sch.pt (base d) (RingHom.id ℂ)
local notation "ξ" => baseCoord d (RingHom.id ℂ)

omit [Fintype ι] in
private lemma neB (b : B) : ev d (ξ b) ≠ 0 :=
  (range_baseCoord _ _ _).mp ⟨b,rfl⟩

private lemma propB : IsProperMap (fun b => (ξ b, (ev d (ξ b))⁻¹)) := by
  have hx := emb_baseCoord d (.id ℂ)
  refine IsClosedEmbedding.isProperMap
    ⟨.of_comp (hx.continuous.prodMk (((diff_ev d).continuous.comp hx.continuous).inv₀ (neB d)))
      continuous_fst hx.isEmbedding, ?_⟩
  convert isClosed_eq (((diff_ev d).continuous.comp continuous_fst).mul continuous_snd)
    (continuous_const (y := 1)) using 1
  ext ⟨y,z⟩
  change _ ↔ ev d y * z = 1
  constructor
  · rintro ⟨b,e⟩
    cases e
    exact mul_inv_cancel₀ (neB d b)
  · intro h
    have h' : ev d y ≠ 0 := left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
    obtain ⟨b,rfl⟩ := (range_baseCoord d (.id ℂ) y).mpr h'
    exact ⟨b,Prod.ext rfl (inv_eq_of_mul_eq_one_right h)⟩

variable {p : T → (base d).pt (.id ℂ)}

private lemma ballLift (hp : IsFiniteCover p) (t : T) (r : ℝ) (hr : 0 < r)
    (h : ∀ y ∈ ball (ξ (p t)) r, ev d y ≠ 0) :
    ∃ ψ, ψ (ξ (p t)) = t ∧ ContinuousOn ψ (ball (ξ (p t)) r) ∧
      ∀ y ∈ ball (ξ (p t)) r, ξ (p (ψ y)) = y := by
  have hx := emb_baseCoord d (.id ℂ)
  let s := ball (ξ (p t)) r
  let x : s := ⟨_,mem_ball_self hr⟩
  have : ContractibleSpace s := (convex_ball ..).contractibleSpace ⟨_,x.2⟩
  have : LocallyPathConnectedSpace s := isOpen_ball.locallyPathConnectedSpace
  choose f hf using fun y : s => (range_baseCoord d (.id ℂ) y).mpr (h y y.2)
  obtain ⟨F,⟨Fx,hF⟩,-⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨f,hx.continuous_iff.mpr (continuous_subtype_val.congr fun y => (hf y).symm)⟩
    x t (hx.injective (hf x).symm)
  let ψ := extend Subtype.val F (fun _ => t)
  have e (y : s) : ψ y = F y := Subtype.val_injective.extend_apply _ _ y
  refine ⟨ψ,(e x).trans Fx,_root_.continuousOn_iff_continuous_domRestrict.mpr
    (F.continuous.congr fun y => (e y).symm), ?_⟩
  rintro y hy
  have z : p (ψ y) = f ⟨y,hy⟩ := (congrArg p (e ⟨y,hy⟩)).trans (congrFun hF _)
  exact (congrArg ξ z).trans (hf _)

private def Hol (p : T → B) (f : T → ℂ) : Prop :=
  ∀ z ψ, ContinuousAt ψ z → (ξ ∘ p) ∘ ψ =ᶠ[𝓝 z] id → DifferentiableAt ℂ (f ∘ ψ) z

private lemma peak (hp : IsFiniteCover p) (b : B) :
    ∃ f : T → ℂ, Continuous f ∧ Hol d p f ∧ Set.InjOn f (p ⁻¹' {b}) ∧
      ∃ n : ℕ, ∀ t, ‖f t‖ ≤ size d (ξ (p t)) ^ n := by
  have hx := emb_baseCoord d (.id ℂ)
  have hl := hx.isLocalHomeomorph.comp hp.isCoveringMap.isLocalHomeomorph
  have := hx.isEmbedding.t2Space
  have := hx.isInducing.secondCountableTopology
  have := hp.t2Space_ET
  have := hp.secondCountableTopology
  let w : T → ℂ := fun t => (ev d (ξ (p t)))⁻¹
  have hw : Hol d p w := by
    intro z ψ _ e
    have ez : ξ (p (ψ z)) = z := e.self_of_nhds
    have hz := neB d (p (ψ z))
    rw [ez] at hz
    refine ((diff_ev d z).inv hz).congr_of_eventuallyEq ?_
    exact e.mono fun y hy => congrArg (fun x => (ev d x)⁻¹) hy
  let := (hp.finite b).fintype
  let e := Fintype.equivFin (p ⁻¹' {b})
  let g := extend Subtype.val (fun x => ((e x).val : ℂ)) (fun _ => 0)
  obtain ⟨f,hf,df,C,N,hC,bound⟩ := peak_interpolate _ w hl hw
    ((propB d).comp hp.proper)
    (ξ b, (ev d (ξ b))⁻¹) _ (hp.finite b)
    (fun t ht => congrArg (fun x => (ξ x,(ev d (ξ x))⁻¹)) ht) g
  refine ⟨f,?_,df,?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨φ,hφ,eq⟩ := hl t
    have ht := φ.map_source hφ
    have hc := (df (φ t) φ.symm (φ.continuousAt_symm ht) (by
      rw [eq]; exact Eventually.mono (φ.open_target.mem_nhds ht) (fun _ => φ.right_inv))).continuousAt
    exact (hc.comp (φ.continuousAt hφ)).congr
      (Eventually.mono (φ.open_source.mem_nhds hφ) fun _ h => congrArg f (φ.left_inv h))
  · have k (x : p ⁻¹' {b}) : f x = ((e x).val : ℂ) :=
      (hf x.2).trans (Subtype.val_injective.extend_apply _ _ x)
    intro x hx y hy he
    have ee := (k ⟨x,hx⟩).symm.trans (he.trans (k ⟨y,hy⟩))
    exact congrArg Subtype.val (e.injective (Fin.ext (Nat.cast_injective ee)))
  · obtain ⟨m,hm⟩ := radius_ev d
    obtain ⟨k,hk⟩ := pow_cover C
    refine ⟨m*Fintype.card ι + (k+2*N), fun t => ?_⟩
    let z := ξ (p t)
    let a := size d z
    have ha : 2 ≤ a := size_ge d z
    have ha1 : 1 ≤ a := by linarith
    let r := (a^m)⁻¹
    have hr : 0 < r := by unfold r; positivity
    have h y := hm z y (neB d _)
    obtain ⟨ψ,hψ,cψ,eψ⟩ := ballLift d hp t r hr
      (fun y hy => (h y (mem_ball.mp hy).le).1)
    have bnd := bound t r ψ hr (inv_le_one_of_one_le₀ (one_le_pow₀ ha1))
      hψ cψ eψ (2 * ‖ev d z‖⁻¹) (fun y hy => by
        rw [show w (ψ y) = (ev d y)⁻¹ from congrArg (fun x => (ev d x)⁻¹) (eψ y hy), norm_inv]
        exact (h y (mem_ball.mp hy).le).2)
    change ( (a^m)⁻¹ ) ^ _ * _ ≤ C * (1 + ‖z‖ + _) ^ _ at bnd
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at bnd
    change _ ≤ a ^ _
    rw [pow_add,pow_mul,pow_add,pow_mul]
    refine bnd.trans ?_
    gcongr
    · exact hk _ ha
    · calc
        _ ≤ 2 * a := by dsimp [a,size]; linarith [norm_nonneg z]
        _ ≤ a^2 := by rw [sq]; gcongr

private lemma card_eq (hp : IsFiniteCover p) (b y : B) :
    Nat.card (p ⁻¹' {y}) = Nat.card (p ⁻¹' {b}) := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact neB _ b (map_zero _)
  have := connected_base hd
  have := smooth_base d
  have := (base d).connected_pt_algClosed (.id ℂ)
  suffices IsLocallyConstant (fun z => Nat.card (p ⁻¹' {z})) from
    this.apply_eq_of_preconnectedSpace y b
  intro S
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨s,hz',hs,e,-⟩ := hp.isBundle.localSections z
  exact ⟨s,fun t ht => show Nat.card _ ∈ S from
    (Nat.card_congr (e ⟨t,ht⟩)) ▸ hz,hs,hz'⟩

open Polynomial

def fiberPoly {U : Type} (p : T → U) (f : T → ℂ) (y : U) : ℂ[X] :=
  ∏ᶠ t : p ⁻¹' {y}, (X - C (f t))

private lemma fiberDiff (hp : IsFiniteCover p) {f : T → ℂ} (hf : Hol d p f)
    (c : ℂ) (g : (ι → ℂ) → ℂ) (hg : ∀ b, g (ξ b) = (fiberPoly p f b).eval c) (b : B) :
    DifferentiableAt ℂ g (ξ b) := by
  let (b : B) := (hp.finite b).fintype
  obtain ⟨s,hb,hs,w,-,hw⟩ := hp.isBundle.localSections b
  obtain ⟨φ,hφ,h⟩ := ((emb_baseCoord d (.id ℂ)).comp
    hs.isOpenEmbedding_subtypeVal).isLocalHomeomorph ⟨b,hb⟩
  have hm : ξ b ∈ φ.target := by
    rw [show ξ b = φ ⟨b,hb⟩ from congrFun h ⟨b,hb⟩]; exact φ.map_source hφ
  have e : ∀ᶠ y in 𝓝 (ξ b), ξ (φ.symm y) = y :=
    Eventually.mono (φ.open_target.mem_nhds hm)
      (fun _ hy => (congrFun h _).trans (φ.right_inv hy))
  let F t y := c - f (w (φ.symm y) t)
  have dF t : DifferentiableAt ℂ (F t) (ξ b) :=
    (differentiableAt_const c).sub (hf _ _
      ((hw t).continuousAt.comp (φ.continuousAt_symm hm))
      (e.mono fun _ hy => (congrArg ξ (w _ t).prop).trans hy))
  have prod (r : Finset (p ⁻¹' {b})) :
      DifferentiableAt ℂ (fun y => ∏ t ∈ r, F t y) (ξ b) := by
    classical
    induction r using Finset.induction_on with
    | empty => simp
    | insert t r h ih =>
      simp only [Finset.prod_insert h]
      exact (dF t).mul ih
  refine (prod Finset.univ).congr_of_eventuallyEq (e.mono fun y hy => ?_)
  refine (congrArg g hy.symm).trans ?_
  rw [hg, fiberPoly, finprod_eq_prod_of_fintype, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact ((w (φ.symm y)).prod_comp (fun t => c - f t)).symm

private lemma fiberRegular (hp : IsFiniteCover p) (b : B) {f : T → ℂ} (hf : Hol d p f)
    (n : ℕ) (hn : ∀ t, ‖f t‖ ≤ size d (ξ (p t)) ^ n) (c : ℂ) :
    ∃ a : Localization.Away d, ∀ y : B, y.1 a = (fiberPoly p f y).eval c := by
  let g := extend ξ (fun y => (fiberPoly p f y).eval c) (fun _ => 0)
  have hg y : g (ξ y) = (fiberPoly p f y).eval c :=
    (emb_baseCoord d (.id ℂ)).injective.extend_apply _ _ y
  obtain ⟨m,hm⟩ := pow_cover ‖c‖
  let k := (max m n + 1) * Nat.card (p ⁻¹' {b})
  obtain ⟨P,hP⟩ := pole_growth d (f := g) k (by
    intro x hx
    obtain ⟨y,rfl⟩ := (range_baseCoord d (.id ℂ) x).mpr hx
    refine ⟨fiberDiff d hp hf c g hg y,?_⟩
    have h := size_ge d (ξ y)
    let := (hp.finite y).fintype
    unfold k
    rw [hg, fiberPoly, finprod_eq_prod_of_fintype, eval_prod, norm_prod, pow_mul,
      ← card_eq d hp b y, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun t _ => ?_)
    rw [eval_sub, eval_X, eval_C]
    have ht := hn t
    rw [show p t = y from t.2] at ht
    exact (norm_sub_le ..).trans ((add_le_add (hm _ h) ht).trans (pow_add_cover h m n)))
  refine ⟨IsLocalization.Away.invSelf d ^ (k+2) * algebraMap _ _ P, fun y => ?_⟩
  have e (q : MvPolynomial ι ℂ) : y.1 (algebraMap _ _ q) = ev q (ξ y) :=
    (eval_baseCoord ..).symm
  rw [map_mul, map_pow, e, hP, ← mul_assoc, ← mul_pow, ← e, ← map_mul, mul_comm
    (IsLocalization.Away.invSelf d), IsLocalization.Away.mul_invSelf, map_one, one_pow, one_mul, hg]

private lemma coeff_lag {R U : Type} [CommRing R] (i : ℂ →+* R) (j : U → R →+* ℂ)
    (h : ∀ u, (j u).comp i = RingHom.id _) (f : U → ℂ[X])
    (hf : ∀ c, ∃ a, ∀ u, j u a = (f u).eval c)
    (n : ℕ) (hn : ∀ u, (f u).Monic ∧ (f u).natDegree = n) :
    ∃ P : R[X], P.Monic ∧ ∀ u, P.map (j u) = f u := by
  choose a ha using hf
  let s := Finset.range (n+1)
  let v : ℕ → ℂ := Nat.cast
  have hv : Set.InjOn v s := Nat.cast_injective.injOn
  let Q := ∑ t ∈ s, C (a (v t)) * (Lagrange.basis s v t).map i
  have eq (u) : Q.map (j u) = f u := by
    have lt : (f u).degree < s.card :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simp [s,(hn u).2]))
    conv => rhs; rw [Lagrange.eq_interpolate hv lt,Lagrange.interpolate_apply]
    simp [Q,Polynomial.map_sum,ha,Polynomial.map_map,h]
  refine ⟨X^n + ∑ l ∈ Finset.range n, C (Q.coeff l) * X^l, monic_X_pow_add ?_, fun u => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have hlt := (Finset.mem_range.mp hl).trans_le hm
    simp [coeff_C_mul, coeff_X_pow, ne_of_gt hlt]
  · have lead : (f u).coeff n = 1 := by
      rw [← (hn u).2]; exact (hn u).1
    have coeff l : j u (Q.coeff l) = (f u).coeff l := by rw [← coeff_map,eq]
    refine Eq.trans ?_ (as_sum_range_C_mul_X_pow (f u)).symm
    rw [(hn u).2, Finset.sum_range_succ, lead, add_comm (∑ _ ∈ _, _)]
    simp [Polynomial.map_sum,coeff]

lemma interpolate (hp : IsFiniteCover p) (b : B) :
    ∃ (f : T → ℂ) (P : (Localization.Away d)[X]), Continuous f ∧
      Set.InjOn f (p ⁻¹' {b}) ∧ P.Monic ∧ ∀ y : B, P.map y.1 = fiberPoly p f y := by
  obtain ⟨f,cf,hf,inj,n,hn⟩ := peak d hp b
  obtain ⟨P,mP,hP⟩ := coeff_lag (baseMap d) _ (fun y : B => y.2) (fiberPoly p f)
    (fiberRegular d hp b hf n hn) (Nat.card (p ⁻¹' {b})) (by
      intro y
      let := (hp.finite y).fintype
      rw [fiberPoly, finprod_eq_prod_of_fintype]
      refine ⟨monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), ?_⟩
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),
        ← card_eq d hp b y, Nat.card_eq_fintype_card]
      simp)
  exact ⟨f,P,cf,inj,mP,hP⟩

end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer
