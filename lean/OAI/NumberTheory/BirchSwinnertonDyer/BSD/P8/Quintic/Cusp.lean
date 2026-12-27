module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table.Symbols.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Chromatic.Chromatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The cusp relations and central nonvanishing from elliptic inputs

For the symbol calibration, check that the modular-symbol
values satisfy the relations of the table and are not all zero (harmonic argument).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open Common

variable (E : EC ℚ)

open Modular.Auto
open scoped MatrixGroups ComplexConjugate

section
open Filter Topology Set UpperHalfPlane ModularGroup CongruenceSubgroup _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
open scoped OnePoint

private theorem open_range : IsOpen (range (Complex.im ∘ E.spool)) := by
  rw [range_comp]
  apply Complex.isOpenMap_im
  let g := E.spool ∘ ofComplex
  have hg : g ∘ UpperHalfPlane.coe = E.spool := by ext; simp [g]
  have hd : DifferentiableOn ℂ g (range UpperHalfPlane.coe) := by
    rintro _ ⟨z,rfl⟩
    exact (mdifferentiableAt_iff.mp (E.primitive_spool.holo z)).differentiableWithinAt
  have ho := isOpenEmbedding_coe.isOpen_range
  rcases (hd.analyticOnNhd ho).is_constant_or_isOpen (isPreconnected_range continuous_coe)
    with ⟨c,hc⟩ | h
  · have eq : E.spool = fun _ => c := hg ▸ funext fun z => hc _ ⟨z,rfl⟩
    have s := E.qSeries_spool
    rw [eq] at s
    simpa [E.an_one] using congrFun (s.unique (QSeries.const _) one_pos) 1
  · rw [← hg,range_comp]
    exact h _ Subset.rfl ho

-- Fundamental-domain maximum argument as in Modular.Honda.ExactProof.
private theorem impossible (Γ : Subgroup SL(2,ℤ)) [Γ.FiniteIndex] (f : ℍ → ℝ)
    (hc : Continuous f) (ho : IsOpen (range f)) (zero : 0 ∈ range f)
    (invariant : ∀ g ∈ Γ, ∀ z : ℍ, f (g • z) = f z)
    (decay : ∀ g : SL(2,ℤ), Tendsto (fun z => f (g • z)) atImInfty (𝓝 0)) : False := by
  have bigger {x} (hx : x ∈ range f) : ∃ z, x < f z := by
    have h : range f ∩ Ioi x ∈ 𝓝[>] x :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)) self_mem_nhdsWithin
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := Filter.nonempty_of_mem h
    exact ⟨z,hz⟩
  obtain ⟨u,hu⟩ := bigger zero
  let r (q : SL(2,ℤ) ⧸ Γ) := q.out⁻¹
  have h : ∀ᶠ z in atImInfty, ∀ q, f (r q • z) < f u :=
    eventually_all.mpr fun q => (decay _).eventually (gt_mem_nhds hu)
  obtain ⟨b,hb⟩ := atImInfty_basis.eventually_iff.mp h
  let K := insert u (⋃ q, (r q • ·) '' truncatedFundamentalDomain b)
  have hk : IsCompact K :=
    (isCompact_iUnion fun q =>
      (isCompact_truncatedFundamentalDomain b).image
        (continuous_const_smul ((r q).mapGL ℝ))).insert _
  have huK : u ∈ K := mem_insert ..
  obtain ⟨x,_,hm⟩ := hk.exists_isMaxOn ⟨_,huK⟩ hc.continuousOn
  obtain ⟨w,hw⟩ := bigger ⟨x,rfl⟩
  obtain ⟨γ,hγ⟩ := exists_smul_mem_fd w
  let q : SL(2,ℤ) ⧸ Γ := γ
  have hy : r q * γ ∈ Γ := QuotientGroup.eq.mp q.out_eq
  rw [← invariant _ hy w,mul_smul] at hw
  apply hw.not_ge
  rcases le_total (γ • w).im b with hb'|hb'
  · exact hm (mem_insert_of_mem _ (mem_iUnion.mpr ⟨q,_,⟨hγ,hb'⟩,rfl⟩))
  · exact (hb.2 (x := γ • w) hb' q).le.trans (hm huK)

private theorem alive : ∃ u : ℚ, E.bob u - E.bob (-u:ℚ) ≠ 0 := by
  by_contra! h
  have real (u : OnePoint ℚ) : (E.bob u).im = 0 := by
    induction u
    · simp [E.bob_infty]
    · rw [← Complex.conj_eq_iff_im, ← E.bob_reflect]
      exact (sub_eq_zero.mp (h _)).symm
  have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  apply impossible (Gamma0 E.conductor) (Complex.im ∘ E.spool)
    (Complex.continuous_im.comp E.primitive_spool.holo.continuous) (open_range E)
  · exact ⟨I,Complex.conj_eq_iff_im.mp (E.spool_reflect I I (by simp)).symm⟩
  · intro g hg z; simp only [Function.comp_apply,E.spool_gamma hg,Complex.add_im,real,add_zero]
  · intro g
    have t := (E.tendsto_bob _).comp (tendsto_cuspFilter (GQ.int g) ∞)
    simpa [Function.comp_def,GQ.real_int,real] using! Complex.continuous_im.continuousAt.tendsto.comp t

end

private theorem edge (N : E.conductor = 389)
    (a b c d t : ℤ) (ht : t ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : a*d-b*c = 1) (h : c ≡ t*d [ZMOD 389]) :
    E.bob (a/c:ℚ) - E.bob (b/d:ℚ) = E.bob (1/t:ℚ) - E.bob (0:ℚ) := by
  let g : SL(2, ℤ) :=
    ⟨!![a-t*b, b; c-t*d, d], by
      rw [Matrix.det_fin_two_of]
      linear_combination he⟩
  have hg : g ∈ CongruenceSubgroup.Gamma0 E.conductor := by
    rw [N, CongruenceSubgroup.Gamma0_mem]
    change ((c-t*d : ℤ) : ZMod 389) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h.symm.dvd
  have p : GQ.int g • ((1/t:ℚ) : OnePoint ℚ) = (a/c:ℚ) := by
    rw [show ((1/t:ℚ) : OnePoint ℚ) = GL2.cuspOf 1 (t:ℚ) by simp [GL2.cuspOf,ht],
      GQ.smul_cuspOf _ (.inl one_ne_zero)]
    simp [g, GL2.cuspOf, mul_comm, hc]
  have q : GQ.int g • ((0:ℚ) : OnePoint ℚ) = (b/d:ℚ) := by
    simp [GQ.smul_zero, g, GL2.cuspOf, hd]
  rw [← p, ← q, E.bob_gamma hg, E.bob_gamma hg (0:ℚ), add_sub_add_right_eq_sub]

private theorem hecke (N : E.conductor = 389) (h₂ : E.an 2 = -2) (u : ℚ) :
    E.bob (2*u:ℚ) + E.bob (u/2:ℚ) + E.bob ((u+1)/2:ℚ) = -2 * E.bob u := by
  have h := E.bob_hecke 2 (by decide) u
  rw [show Nat.divisorsAntidiagonal 2 = {(1,2),(2,1)} by decide, N,h₂] at h
  norm_num [show (2:ℕ).Coprime 389 by decide, Finset.sum_range_succ] at h
  linear_combination h

private theorem symbols (N : E.conductor = 389) (h₂ : E.an 2 = -2) :
    Table.Symbols (fun u : ℚ => E.bob u - E.bob (-u:ℚ)) := by
  simp_rw [E.bob_reflect]
  constructor
  · intro u; rw [E.bob_reflect, starRingEnd_self_apply]; ring
  · intro u; dsimp only; rw [← Int.cast_one (R:=ℚ), E.bob_period]
  · intro x
    have h := hecke E N h₂ x
    have g := congrArg conj h
    rw [map_add,map_add,map_mul,map_neg,map_ofNat] at g
    linear_combination h-g
  · intro a b c d t ht hc hd he h
    have e := edge E N a b c d t ht hc hd he h
    have g := congrArg conj e
    rw [map_sub,map_sub, ← E.bob_reflect 0,neg_zero] at g
    linear_combination e-g

/-- Input data about the level-389 elliptic curve and its quadratic twists.
The last field is the conductor-coprimality needed when twisting by the
quintic character. -/
structure Triple (E U V : EC ℚ) : Prop where
  level : E.conductor = 389
  two : E.an 2 = -2
  eight (n : ℕ) : U.an n = E.an n * ZMod.χ₈' n
  four (n : ℕ) : V.an n = E.an n * ZMod.χ₄ n
  eleven : ¬ 11 ∣ V.conductor

namespace Triple

variable {E U V : EC ℚ} (h : Triple E U V)

open Chromatic DirichletCharacter Complex

include h

theorem symbols : Table.Symbols (ink E) := Quintic.symbols E h.level h.two

lemma eighth_ne : ink E (1/8) ≠ 0 := by
  obtain ⟨u,hu⟩ := alive E
  change ink E u ≠ 0 at hu
  obtain ⟨i,hi⟩ := h.symbols.integral u
  rw [hi] at hu
  exact right_ne_zero_of_mul hu

omit h in
private lemma match_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (e : ∀ z : ℂ, 3/2 < z.re → f z = g z) : f = g := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (𝕜:=ℂ)
    (fun _ _ => hf.analyticAt _) (fun _ _ => hg.analyticAt _)
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 3/2 < (2:ℂ).re))] with s hs
  exact e s hs

omit h in
private lemma match_twist {d : ℕ} [NeZero d] (χ : DirichletCharacter ℤ d)
    (e : ∀ n : ℕ, U.an n = E.an n * χ n) :
    E.hue (enamel χ)⁻¹ = U.entireL := by
  rw [enamel_inv]
  refine match_entire (E.differentiable_hue _) U.entireL_differentiable (fun s hs => ?_)
  rw [U.entireL_eq_L hs]
  refine (E.hasSum_hue _ hs).unique ((U.hasSum_an hs).congr_fun fun n => ?_)
  rw [e,Int.cast_mul,mul_comm]
  rfl

theorem quarter_zero (h₀ : V.entireL 1 = 0) : ink E (1/4) = 0 := by
  have e := brush_ink E _ garnet_primitive garnet_odd
  have l : E.hue garnet⁻¹ = V.entireL := match_twist _ h.four
  rw [l,h₀,brush_garnet (period_ink E),ink_neg] at e
  linear_combination e/2

theorem eight_sum :
    4 * ink E (1/8) = 2 * g lapis * U.entireL 1 := by
  have e := brush_ink E _ lapis_primitive lapis_odd
  have l : E.hue lapis⁻¹ = U.entireL := match_twist _ h.eight
  rw [l, brush_lapis (period_ink E), ink_neg, ink_neg, h.symbols.three_eighth] at e
  linear_combination e

theorem eighth {v : ℂ} (hv : U.entireL 1 = Real.sqrt 2 * v) :
    ink E (1/8) = 2 * I * v := by
  have e := h.eight_sum
  rw [gauss_lapis,hv] at e
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  linear_combination e/4 + I * v * sq

variable {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d)

private theorem match_join :
    E.hue (join garnet ψ)⁻¹ = V.hue ψ⁻¹ := by
  refine match_entire (E.differentiable_hue _) (V.differentiable_hue _) fun s hs =>
    (E.hasSum_hue _ hs).unique ((V.hasSum_hue _ hs).congr_fun fun n => ?_)
  rw [join_inv,garnet,enamel_inv,join_nat,h.four,Int.cast_mul]
  rw [mul_comm ((enamel _) _),mul_assoc,mul_comm ((enamel _) _)]
  rfl

theorem odd_sum (hc : Nat.Coprime 4 d) (hp : ψ.IsPrimitive) (he : ψ (-1) = 1) :
    brush (join garnet ψ) (ink E) = 2 * g (join garnet ψ) * V.hue ψ⁻¹ 1 := by
  rw [← h.match_join]
  exact brush_ink _ _ (join_primitive _ _ hc garnet_primitive hp) (by rw [join_neg,garnet_odd,he,mul_one])

end Triple

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
