module
public import OAI.MathematicalPhysics.NewtonianGravity.One.Route
public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.Det
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear

/-!
# Realizing matrices on submersive routes

For the total matrix as a function of durations, full rank implies
local realizability of nearby targets (within the multiplier level).
We need this both as a qualitative assertion and with local NC analytic
dependence on the masses.

Use projection to infinitesimal symplectic matrices for a local chart.
Freeze auxiliary choices near their ideal values as NC constants.

We also give a complementary global change-of-units rule.
-/

noncomputable section
open Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM
    OAI.MathematicalPhysics.NewtonianGravity.FastCoord
    OAI.MathematicalPhysics.NewtonianGravity.One.FastRow

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open NC

/-! ### Projected submersions -/

namespace Projected

variable {E T Z : Type}
    [FastBox E] [Coord E]
    [FastBox T] [Coord T]
    [FastBox Z] [Coord Z]
variable {x : E} {t : T}

/-- Partial differential, projected. -/
def partialD (P : Z →L[ℝ] Z) (f : E × T → Z) (p : E × T) : T →L[ℝ] Z :=
  P.comp (fderiv ℝ (fun u => f (p.1, u)) p.2)

variable {P : Z →L[ℝ] Z} {f : E × T → Z} {D : Z →L[ℝ] T}

lemma rank_near (hp : ∀ z, P (P z) = P z) (hf : NCAt f (x,t))
    (hd : ∀ z, partialD P f (x,t) (D z) = P z) :
    ∀ᶠ p in 𝓝 (x,t), ∀ z, ∃ v, partialD P f p v = P z := by
  let M (p) : Z →L[ℝ] Z := (partialD P f p).comp D + (1 - P)
  have hq : ContinuousAt (fun p : E × T => fderiv ℝ (fun u => f (p.1, u)) p.2) (x,t) := by
    refine (ContDiffAt.fderiv (m := 0) (n := 0+1)
      (f := fun (p : E × T) u => f (p.1, u)) ?_ contDiffAt_snd le_rfl).continuousAt
    let g (p : (E × T) × T) := (p.1.1, p.2)
    exact hf.analyticAt.contDiffAt.comp _ (f := g)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hc : ContinuousAt M (x,t) :=
    ((continuousAt_const.clm_comp hq).clm_comp continuousAt_const).add continuousAt_const
  have he : M (x,t) = 1 := by
    refine ContinuousLinearMap.ext fun z => ?_
    change partialD P f (x,t) (D z) + (z - P z) = z
    rw [hd, add_sub_cancel]
  have h₁ : (M (x,t)).IsInvertible := he.symm ▸
    show (1 : Z →L[ℝ] Z).IsInvertible from ⟨ContinuousLinearEquiv.refl .., rfl⟩
  have hopen : IsOpen {A : Z →L[ℝ] Z | A.IsInvertible} := ContinuousLinearEquiv.isOpen
  filter_upwards [hc.eventually (hopen.mem_nhds h₁)] with p hi z
  change (M p).IsInvertible at hi
  obtain ⟨w, hw⟩ := hi.surjective z
  refine ⟨D w, ?_⟩
  rw [← hw]
  change P _ = P (P _ + (w - P w))
  rw [map_add, map_sub, hp, hp, sub_self, add_zero]
  rfl

-- Equation in z: P f(x,t + D z) + (z - Pz) = 0.
lemma equation_diff (hf : NCAt f (x,t)) (hd : ∀ z, partialD P f (x,t) (D z) = P z) :
    (fderiv ℝ (fun z => P (f (x, t + D z)) + (z - P z)) 0).IsInvertible := by
  let g := fun z => t + D z
  have hg : HasFDerivAt g D 0 := D.hasFDerivAt.const_add t
  have hg0 : g 0 = t := by simp [g]
  let b := fun u => f (x,u)
  have hb : HasFDerivAt (fun u => P (b u)) (partialD P f (x,t)) (g 0) := by
    have hb' : DifferentiableAt ℝ b t :=
      hf.analyticAt.differentiableAt.comp _ ((differentiableAt_const x).prodMk differentiableAt_id)
    rw [hg0]
    exact P.hasFDerivAt.comp _ hb'.hasFDerivAt
  have hh : HasFDerivAt (fun z => P (f (x, g z)) + (z - P z)) (1 : Z →L[ℝ] Z) 0 := by
    have he : (partialD P f (x,t)).comp D + (1 - P) = 1 :=
      ContinuousLinearMap.ext fun z => show partialD P f (x,t) (D z) + (z - P z) = z by
        rw [hd, add_sub_cancel]
    rw [← he]
    exact (hb.comp _ hg).add (1 - P).hasFDerivAt
  change (fderiv ℝ (fun z => P (f (x, g z)) + (z - P z)) 0).IsInvertible
  rw [hh.fderiv]
  exact ⟨ContinuousLinearEquiv.refl .., rfl⟩

-- Freeze auxiliary parameters.
lemma specialize_nc {W : Type} [FastBox W] [Coord W]
    {w : W} {τ : E × W → T} {R : E × T → Prop}
    (hn : NCAt τ (x,w)) (hr : ∀ᶠ p in 𝓝 (x,w), R (p.1, τ p)) :
    ∃ a : E → T, NCAt a x ∧ ∀ᶠ y in 𝓝 x, R (y, a y) := by
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp (hn.eventually.and hr)
  obtain ⟨v, hncv, hv⟩ :=
    ((mem_closure_iff_frequently.mp (dense_ncConst W w)).and_eventually hV).exists
  have hnc := (@h (x, v) ⟨mem_of_mem_nhds hU, hv⟩).1
  exact ⟨_, hnc.comp (f := fun y => (y,v)) (NCAt.id.pair (.const hncv)),
    (eventually_mem_set.mpr hU).mono fun y hy => (@h (y,v) ⟨hy, hv⟩).2⟩

/-- Solve P f(y,u) = 0 in u near t. An open condition can be
retained; we do not need to preserve u=t at y=x. -/
lemma solve (hp : ∀ z, P (P z) = P z) (hn : NCConst P)
    (hf : NCAt f (x,t)) (h0 : P (f (x,t)) = 0)
    (hd : ∀ z, partialD P f (x,t) (D z) = P z)
    {Q : E × T → Prop} (hq : ∀ᶠ p in 𝓝 (x,t), Q p) :
    ∃ a : E → T, NCAt a x ∧ ∀ᶠ y in 𝓝 x,
      P (f (y, a y)) = 0 ∧ Q (y, a y) := by
  let E' := E × T × (Z →L[ℝ] T)
  let Tm (p : E' × Z) := p.1.2.1 + p.1.2.2 p.2
  let F (p : E' × Z) := P (f (p.1.1, Tm p)) + (p.2 - P p.2)
  let p₀ : E' := (x,t,D)
  have ht : NCAt Tm (p₀, 0) :=
    NCAt.id.fst.snd.fst.add (NCAt.id.fst.snd.snd.clm_apply NCAt.id.snd)
  have ht0 : Tm (p₀, 0) = t := by simp [Tm, p₀]
  have hf' : NCAt f (p₀.1, Tm (p₀, 0)) := by rw [ht0]; exact hf
  have hF : NCAt F (p₀, 0) :=
    ((NCAt.const hn).clm_apply (hf'.comp (f := fun (p : E' × Z) => (p.1.1, Tm p))
      (NCAt.id.fst.fst.pair ht))).add
      (NCAt.id.snd.sub ((NCAt.const hn).clm_apply NCAt.id.snd))
  have hz : F (p₀, 0) = 0 := by
    change P (f (x, Tm _)) + (0 - P 0) = 0
    rw [ht0, h0, map_zero, sub_self, add_zero]
  obtain ⟨g, hg0, hg, he, -⟩ := hF.exists_implicit hz (equation_diff hf hd)
  let τ (p) := Tm (p, g p)
  have hτ : NCAt τ p₀ := by
    have ht' : NCAt Tm (p₀, g p₀) := by rw [hg0]; exact ht
    exact ht'.comp (f := fun p => (p, g p)) (NCAt.id.pair hg)
  refine specialize_nc (R := fun z => P (f z) = 0 ∧ Q z) hτ ?_
  have hq' : ∀ᶠ p in 𝓝 p₀, Q (p.1, τ p) := by
    have hτ0 : τ p₀ = t := by unfold τ; rw [hg0, ht0]
    apply (NCAt.id.fst.pair hτ).continuousAt.eventually
    dsimp only
    rw [hτ0]
    exact hq
  filter_upwards [he, hq'] with p hroot hq''
  refine ⟨?_, hq''⟩
  change P (f (p.1, τ p)) + (g p - P (g p)) = 0 at hroot
  simpa only [map_add, map_sub, hp, sub_self, add_zero, map_zero] using congrArg P hroot

end Projected

/-! ### Chart on the multiplier level -/

namespace RowEnd

open Symp

lemma nc_spProjL {E : Type} [FastBox E] [Coord E] {σ : Bil E}
    (hs : IsSymp σ) (hn : NCConst σ) :
    NCConst (spProjL σ) := by
  refine NCConst.clm fun A hA => ?_
  have hσ : NCAt (fun _ => σ) A := .const hn
  have had : NCAt (spAdj σ σ) A :=
    (hσ.inverse hs.isInvertible).clm_comp (hσ.clm_flip.clm_comp NCAt.id).clm_flip
  rw [spProjL_apply]
  have h : NCAt (fun X => (2:ℝ)⁻¹ • (X - spAdj σ σ X)) A :=
    (NCAt.const (c := (2:ℝ)⁻¹) (by nc)).smul (NCAt.id.sub had)
  exact h.ncConst hA

variable {p : ℕ}

def P : RowEnd p →L[ℝ] RowEnd p := spProjL (Ω p)

lemma ham_P (X : RowEnd p) : Hamiltonian (P X) :=
  spProjL_mem isSymp X

lemma P_fixed {X : RowEnd p} (h : X.Hamiltonian) : P X = X :=
  spProjL_of_mem isSymp h

lemma uniq {A B : RowEnd p} {c : ℝ} (hc : c ≠ 0)
    (ha : A.Multiplies c) (hb : B.Multiplies c)
    (hp : P (A.inverse * B) = 0)
    (hn : ‖A.inverse * B - 1‖ < 2) :
    B = A := by
  have hs : Symplectic (A.inverse * B) := by
    rw [symplectic_iff_multiplies, ← inv_mul_cancel₀ hc]
    exact (ha.inverse hc).mul hb
  have he := Preserves.eq_one_of_proj_eq_zero hs isSymp (Subtype.ext hp) hn
  rw [← self_inverse_mul (ha.isInvertible hc) B, he, mul_one]

-- General family and target, parameters in E.
open Projected

variable {E T : Type} [FastBox E] [Coord E] [FastBox T] [Coord T]
variable {x : E} {t : T} {G : E → T → RowEnd p} {A : E → RowEnd p}

def relative (G : E → T → RowEnd p) (A : E → RowEnd p) (q : E × T) :=
  (A q.1).inverse * G q.1 q.2

omit [FastBox E] [Coord E] [Coord T] in
lemma partialD_eq (hd : DifferentiableAt ℝ (G x) t) (he : G x t = A x) :
    partialD P (relative G A) (x,t) = P.comp (logDiff (G x) t) := by
  have hh : HasFDerivAt (fun u => relative G A (x,u)) (logDiff (G x) t) t := by
    simp only [relative, ← he]
    exact (mulL p (G x t).inverse).hasFDerivAt.comp _ hd.hasFDerivAt
  rw [partialD]
  exact congrArg P.comp hh.fderiv

lemma solve {c : E → ℝ} {Q : E × T → Prop}
    (hg : NCAt (Function.uncurry G) (x,t)) (ha : NCAt A x)
    (hgood : ∀ᶠ q in 𝓝 (x,t),
      Q q ∧ c q.1 ≠ 0 ∧ (∀ᶠ u in 𝓝 q.2, (G q.1 u).Multiplies (c q.1)))
    (he : G x t = A x)
    (hf : Full (G x) t) :
    ∃ τ : E → T, NCAt τ x ∧ ∀ᶠ y in 𝓝 x,
      (A y).Multiplies (c y) → Q (y, τ y) ∧ G y (τ y) = A y ∧ Full (G y) (τ y) := by
  have hd : ∀ᶠ q in 𝓝 (x,t), DifferentiableAt ℝ (G q.1) q.2 := by
    filter_upwards [hg.eventually] with ⟨y,u⟩ h
    exact h.analyticAt.differentiableAt.comp _ (f := fun s => (y,s))
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hi : (A x).IsInvertible := by
    rw [← he]
    obtain ⟨-, hc, hm⟩ := hgood.self_of_nhds
    exact hm.self_of_nhds.isInvertible hc
  have hn : NCAt (relative G A) (x,t) := by
    have h : NCAt (fun q => (A q.1).inverse) (x,t) :=
      (ha.inverse hi).comp (x := (x,t)) (f := Prod.fst) NCAt.id.fst
    exact h.clm_mul hg
  have hbase : relative G A (x,t) = 1 := by
    simp only [relative, he, inverse_self hi]
  have h0 : P (relative G A (x,t)) = 0 := by
    rw [hbase]
    exact spProjL_one isSymp
  have hnorm : ∀ᶠ q in 𝓝 (x,t), ‖relative G A q - 1‖ < 2 :=
    (hn.continuousAt.sub_const (1 : RowEnd p)).norm.eventually
      (gt_mem_nhds (by rw [hbase, sub_self, norm_zero]; exact zero_lt_two))
  have hp (X : RowEnd p) : P (P X) = P X := P_fixed (ham_P X)
  have hnP : NCConst (P (p := p)) := nc_spProjL isSymp (nc_Ω p)
  obtain ⟨D, hD⟩ := hf.section_map
  have hsec (X) : partialD P (relative G A) (x,t) ((D.comp P) X) = P X := by
    rw [partialD_eq hd.self_of_nhds he]
    change P (logDiff (G x) t (D (P X))) = _
    rw [hD _ (ham_P _), hp]
  have hr := rank_near hp hn hsec
  obtain ⟨τ, hτ, hs⟩ := Projected.solve hp hnP hn h0 hsec
    (hgood.and (hnorm.and (hd.and hr)))
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hs] with y hy hm
  obtain ⟨hz, ⟨hq, hc, hmul⟩, hn, hd, hr⟩ := hy
  have he := uniq hc hm hmul.self_of_nhds hz hn
  refine ⟨hq, he, fun X hX => ?_⟩
  obtain ⟨v, hv⟩ := hr X
  rw [partialD_eq hd he, ContinuousLinearMap.comp_apply, P_fixed hX,
      P_fixed (ham_logDiff hd hc hmul v)] at hv
  exact ⟨v, hv⟩

end RowEnd

/-! ### Application to routes -/

open RowEnd

variable {p P : ℕ} {r : Route p P}

namespace Route

/-- Positive durations and full rank. -/
public structure Strong (r : Route p P) (m : Mass (SplitIx p)) (g : Gain)
    (t : Fin P → ℝ) : Prop where
  pos : Pos t
  full : Full (r.total m g) t

variable {t : Fin P → ℝ}

-- The NC solve with parameters.
lemma nc_realize {E : Type} [FastBox E] [Coord E]
    {x : E} {m : E → Mass (SplitIx p)} {g : E → Gain} {A : E → RowEnd p}
    (hm : NCAt m x) (hg : NCAt g x) (ha : NCAt A x)
    (hm₀ : (m x).Pos) (hg₀ : (g x).Pos)
    (ht : r.Strong (m x) (g x) t)
    (he : r.total (m x) (g x) t = A x)
    {Q : E × (Fin P → ℝ) → Prop} (hq : ∀ᶠ q in 𝓝 (x,t), Q q) :
    ∃ τ : E → Fin P → ℝ, NCAt τ x ∧
      ∀ᶠ y in 𝓝 x, (A y).Multiplies ((g y).multiplier ^ P) →
        r.Strong (m y) (g y) (τ y) ∧
        r.total (m y) (g y) (τ y) = A y ∧ Q (y, τ y) := by
  let G (y) := r.total (m y) (g y)
  have fst : NCAt Prod.fst (x,t) := NCAt.id.fst
  have hn : NCAt (Function.uncurry G) (x,t) :=
    r.nc_pre (NCAt.comp (x := (x,t)) (f := Prod.fst) hm fst)
      (NCAt.comp (x := (x,t)) (f := Prod.fst) hg fst) NCAt.id.snd hm₀ hg₀ ht.pos (Fin.last P)
  let c (y) := (g y).multiplier ^ P
  have hm' : ∀ᶠ y in 𝓝 x, (m y).Pos :=
    hm.continuousAt.eventually (Mass.isOpen_pos.mem_nhds hm₀)
  have hg' : ∀ᶠ y in 𝓝 x, (g y).Pos :=
    (hg.continuousAt.fst.eventually (lt_mem_nhds hg₀.1)).and
      (hg.continuousAt.snd.eventually (lt_mem_nhds hg₀.2))
  have hgood : ∀ᶠ q in 𝓝 (x,t), (Pos q.2 ∧ Q q) ∧ c q.1 ≠ 0 ∧
      ∀ᶠ u in 𝓝 q.2, (G q.1 u).Multiplies (c q.1) := by
    filter_upwards [hq, fst.continuousAt.eventually (hm'.and hg'),
      continuousAt_snd.eventually (eventually_pos ht.pos)] with q hq ⟨hm, hg⟩ ht
    exact ⟨⟨ht, hq⟩, pow_ne_zero _ hg.multiplier_pos.ne',
      (eventually_pos ht).mono fun _ hu => r.multiplies_total hm hu _⟩
  obtain ⟨τ, hτ, hs⟩ := RowEnd.solve hn ha hgood he ht.full
  refine ⟨τ, hτ, hs.mono fun y hy hc => ?_⟩
  obtain ⟨⟨hp, hq⟩, he, hf⟩ := hy hc
  exact ⟨⟨hp, hf⟩, he, hq⟩

variable {m : Mass (SplitIx p)} {g : Gain}

/-- Mass-dependent NC realization at fixed computable target. -/
public lemma Strong.realize_nc (ht : r.Strong m g t)
    (hm : m.Pos) (hg : g.Pos) (ng : NCConst g)
    {A : RowEnd p} (ha : NCConst A) (he : r.total m g t = A)
    {Q : Mass (SplitIx p) × (Fin P → ℝ) → Prop} (hq : ∀ᶠ q in 𝓝 (m,t), Q q) :
    ∃ τ : Mass (SplitIx p) → Fin P → ℝ, NCAt τ m ∧
      ∀ᶠ y in 𝓝 m, r.Strong y g (τ y) ∧ r.total y g (τ y) = A ∧ Q (y, τ y) := by
  obtain ⟨τ, hτ, hs⟩ := nc_realize NCAt.id (.const ng) (.const ha) hm hg ht he hq
  exact ⟨τ, hτ, hs.mono fun _ hy => hy (he ▸ r.multiplies_total hm ht.pos _)⟩

lemma Strong.realize_close (ht : r.Strong m g t) (hm : m.Pos) (hg : g.Pos)
    {N : Set (Fin P → ℝ)} (hn : N ∈ 𝓝 t) :
    ∀ᶠ A in 𝓝 (r.total m g t), A.Multiplies (g.multiplier ^ P) →
      ∃ u, r.Strong m g u ∧ r.total m g u = A ∧ u ∈ N := by
  let x := (m, g, r.total m g t)
  have hq : ∀ᶠ q in 𝓝 (x,t), q.2 ∈ N := continuousAt_snd.eventually hn
  obtain ⟨τ, -, hs⟩ := nc_realize (x := x) NCAt.id.fst NCAt.id.snd.fst NCAt.id.snd.snd
    hm hg ht rfl hq
  have h : Tendsto (fun A => (m,g,A)) (𝓝 (r.total m g t)) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact (h.eventually hs).mono fun A ha hc => ⟨_, ha hc⟩

/-- Local realization of nearby matrices. Parameterized form with
an extra open condition. -/
public lemma Strong.realize (ht : r.Strong m g t) (hm : m.Pos) (hg : g.Pos)
    {X : Type} [TopologicalSpace X] {x : X} {A : X → RowEnd p}
    (he : r.total m g t = A x) (ha : ContinuousAt A x)
    {Q : X × (Fin P → ℝ) → Prop} (hq : ∀ᶠ q in 𝓝 (x,t), Q q) :
    ∀ᶠ y in 𝓝 x, (A y).Multiplies (g.multiplier ^ P) →
      ∃ u, r.Strong m g u ∧ r.total m g u = A y ∧ Q (y,u) := by
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp hq
  have hr := ht.realize_close hm hg hV
  rw [he] at hr
  filter_upwards [ha.eventually hr, hU] with y hy hu hc
  obtain ⟨u, hs, he, hv⟩ := hy hc
  exact ⟨u, hs, he, @h (y,u) ⟨hu,hv⟩⟩

end Route

namespace Tour

/-- Local realization for a tour (common units). -/
public lemma Full.realize {U : Tour p} {m : Mass (SplitIx p)} (h : U.Full m) (hm : m.Pos) :
    ∀ᶠ A in 𝓝 (U.mat m), A.Symplectic →
      ∃ u, U.r.Strong m 1 u ∧ U.r.total m 1 u = A := by
  have ht : U.r.Strong m 1 U.t := ⟨U.pos, h⟩
  refine (ht.realize_close hm Gain.pos_one univ_mem).mono fun A ha hs => ?_
  rw [Gain.multiplier_one, one_pow] at ha
  obtain ⟨u, hu, he, -⟩ := ha hs.multiplies
  exact ⟨u, hu, he⟩

end Tour

/-! ### Change of units -/

@[expose] public section

variable {m : Mass (SplitIx p)} {g a : Gain}

lemma Gain.Pos.mul_inv (ha : a.Pos) : a * a⁻¹ = 1 :=
  Prod.ext (mul_inv_cancel₀ ha.1.ne') (mul_inv_cancel₀ ha.2.ne')

namespace RowEnd

/-- Convert units (the argument is the gain in units). -/
def convertUnits (a : Gain) : RowEnd p :=
  SiteRow.scale a.1⁻¹ a.2⁻¹

lemma convert_one : convertUnits (p := p) 1 = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change SiteRow.scale (1:ℝ)⁻¹ 1⁻¹ x = x
  rw [inv_one, SiteRow.scale_same, one_smul]

lemma convert_mul (g a : Gain) :
    convertUnits (p := p) (g * a) = convertUnits g * convertUnits a := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp]
  simp only [convertUnits, Prod.fst_mul, Prod.snd_mul, mul_inv, SiteRow.scale_scale]

lemma multiplies_convert (a : Gain) :
    (convertUnits (p := p) a).Multiplies a.multiplier :=
  multiplies_scale _ _

lemma isInvertible_convert (ha : a.Pos) : (convertUnits (p := p) a).IsInvertible :=
  (multiplies_convert _).isInvertible ha.multiplier_pos.ne'

/-- Matrix of the same tour with durations multiplied by t. -/
def stretch (S : RowEnd p) (t : ℝ) : RowEnd p :=
  SiteRow.scale t 1 * S * SiteRow.scale t⁻¹ 1

end RowEnd

lemma Leg.step_convert (l : Leg p) (hm : m.Pos) (ha : a.Pos) (g : Gain) (t : ℝ) (x) :
    l.stepS m g (t / a.time) (convertUnits a x) =
      convertUnits (g*a) (l.stepS m 1 t x) := by
  rw [Leg.stepS_one, Leg.stepS_apply, convert_mul, mul_apply_eq_comp]
  simp only [convertUnits, l.S_scale hm (ha.rescale_inv t)]

namespace Route

/-- Common units → duration in departure units, starting with
units a and gaining g per step. -/
def convertTimes (g a : Gain) (t : Fin P → ℝ) (i : Fin P) :=
  t i / Gain.time (g^i.val * a)

lemma differentiableAt_convertTimes (g a : Gain) (t : Fin P → ℝ) :
    DifferentiableAt ℝ (convertTimes g a) t := by
  refine differentiableAt_pi.mpr fun i => ?_
  simp only [convertTimes, div_eq_mul_inv]
  exact (differentiableAt_apply (F' := fun _ => ℝ) i t).mul_const _

lemma Pos.convertTimes {t : Fin P → ℝ} (ht : Pos t) (hg : g.Pos) (ha : a.Pos) :
    Pos (convertTimes g a t) :=
  fun i => div_pos (ht i) ((hg.pow _).mul ha).time_pos

lemma pre_convertTimes (r : Route p P) (hm : m.Pos) (hg : g.Pos) (ha : a.Pos)
    (t : Fin P → ℝ) (i : Fin (P+1)) (x) :
    r.pre m g (convertTimes g a t) i x =
      convertUnits (g^i.val * a) (r.pre m 1 t i (convertUnits a⁻¹ x)) := by
  induction i using Fin.induction with
  | zero =>
    rw [pre_zero, pre_zero, Fin.val_zero, pow_zero, one_mul]
    change x = convertUnits a (convertUnits a⁻¹ x)
    rw [← mul_apply_eq_comp, ← convert_mul, ha.mul_inv, convert_one]; rfl
  | succ i ih =>
    rw [pre_succ, pre_succ, mul_apply_eq_comp, ih, mul_apply_eq_comp, Fin.val_succ,
        pow_succ', mul_assoc, Fin.val_castSucc, convertTimes]
    exact (r i).step_convert hm ((hg.pow i.val).mul ha) g (t i) _

lemma total_convertTimes (r : Route p P) (hm : m.Pos) (hg : g.Pos) (ha : a.Pos)
    (t : Fin P → ℝ) :
    r.total m g (convertTimes g a t) =
      convertUnits (g^P * a) * (r.total m 1 t * convertUnits a⁻¹) :=
  ContinuousLinearMap.ext (r.pre_convertTimes hm hg ha t (Fin.last _))

variable {t : Fin P → ℝ}

lemma Strong.convertTimes (ht : r.Strong m 1 t)
    (hm : m.Pos) (hg : g.Pos) (ha : a.Pos) :
    r.Strong m g (convertTimes g a t) := by
  have hp := ht.pos.convertTimes hg ha
  refine ⟨hp, full_of_transport ht.full (multiplies_convert a⁻¹)
    ha.inv.multiplier_pos.ne' (fun X => ?_)⟩
  have hz := reach_pull (X := X) (isInvertible_convert ((hg.pow P).mul ha))
    (r.isInvertible_total hm Gain.pos_one ht.pos)
    (r.differentiableAt_total hm Gain.pos_one ht.pos)
    (r.differentiableAt_total hm hg hp)
    (differentiableAt_convertTimes g a t)
    (r.total_convertTimes hm hg ha)
  exact hz

variable {Q : ℕ} {s : Route p Q} {u : Fin Q → ℝ}

lemma Strong.append (ht : r.Strong m g t) (hm : m.Pos) (hg : g.Pos)
    (s : Route p Q) (hu : Pos u) :
    (r.append s).Strong m g (Fin.append t u) :=
  ⟨ht.pos.append hu, r.full_append_left s hm hg ht.pos hu ht.full⟩

/-- Realize a product in gained units. All the unit change can be
inserted where the two chunks meet. -/
lemma Strong.pair (ht : r.Strong m 1 t) (hu : s.Strong m 1 u)
    (hm : m.Pos) (hg : g.Pos) :
    ∃ t' u', r.Strong m g t' ∧ s.Strong m g u' ∧
      s.total m g u' * r.total m g t' =
        s.total m 1 u * convertUnits (g^(P+Q)) * r.total m 1 t := by
  have hq := hg.pow Q
  refine ⟨_, _, ht.convertTimes hm hg Gain.pos_one, hu.convertTimes hm hg hq.inv, ?_⟩
  rw [r.total_convertTimes hm hg Gain.pos_one, s.total_convertTimes hm hg hq.inv,
      hq.mul_inv, convert_one, inv_inv, inv_one, convert_one, one_mul, mul_one,
      mul_one, pow_add, mul_comm (g^P), convert_mul]
  simp only [mul_assoc]

end Route

lemma Tour.stretch (S : Tour p) (hm : m.Pos) {t : ℝ} (ht : 0 < t) :
    ∃ v, Route.Pos v ∧ S.r.total m 1 v = (S.mat m).stretch t := by
  have ha : Gain.Pos (t⁻¹, 1) := ⟨inv_pos.mpr ht, zero_lt_one⟩
  refine ⟨_, S.pos.convertTimes Gain.pos_one ha, ?_⟩
  rw [S.r.total_convertTimes hm Gain.pos_one ha, one_pow, one_mul, RowEnd.stretch, mul_assoc]
  simp only [Tour.mat, convertUnits, Prod.fst_inv, Prod.snd_inv, inv_inv, inv_one]

end

end OAI.MathematicalPhysics.NewtonianGravity.One
