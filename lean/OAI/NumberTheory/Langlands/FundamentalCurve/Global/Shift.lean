module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Recovery

/-!
# Observations and transport
-/

@[expose] public section

noncomputable section

/-!
## Transferring recovery data
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {d : Deco R} {X : Room d}

variable {S : CommAlgCat.{0} k} {e : Deco S} {Y : Room e} {ι : Type} {n : ℕ}

namespace Room

variable (t : X.Transfer Y)

def Cell.transfer (c : X.Cell ι n) : Y.Cell ι n where
  f := t.f c.f
  full := t.full c.full
  x i := ⟨_,t.memL _ _ (c.x i)⟩
  y i j := ⟨_,t.memL _ _ (c.y i j)⟩
  b i j := (c.b i j).comp (loc (Sites.awayMap t.f c.f))
  bound i j := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ =>
    ((c.b i j).norm_coe_le_norm _).trans (c.bound i j)

theorem Cell.Shows.transfer {c : X.Cell ι n} {γ : Col ι d.O} (h : c.Shows γ) :
    (c.transfer t).Shows (cols t.good.omap γ) := by
  intro i
  change e.ores (t.f c.f) (t.good.omap _) = _
  rw [t.good.ores_omap, h, map_add, map_sum]
  simp only [Cell.transfer, Deco.Hom.omap_act, ← t.rawL]
  rfl

variable [Fintype ι] [DecidableEq ι]

abbrev Transfer.gauges : Gauge ι (Step R) →⋆* Gauge ι (Step S) :=
  gmap (Steps.map (loc t.f))

namespace Transfer

theorem omap_act (u : Gauge ι (Step R)) (γ) :
    cols t.good.omap (mv₂ (stepAct d) u.val γ) =
      mv₂ (stepAct e) (t.gauges u).val (cols t.good.omap γ) :=
  cols_mv₂ _ _ _ (Steps.map (loc t.f)) (fun z => t.good.omap_act z.val) u.val γ

theorem travel_act (u : Gauge ι (Step R)) (x) :
    cols t.travel.toLinearMap (mv₂ (alg X.act) u.val x) =
      mv₂ (alg Y.act) (t.gauges u).val (cols t.travel.toLinearMap x) :=
  cols_mv₂ _ _ _ _ t.act u.val x

end Transfer

namespace Scene

variable {γ : Col ι d.O} {δ : Col ι e.O}

/-- Transfer data along with gauge. -/
def shift (p : X.Scene γ n) (v : Gauge ι (Step S))
    (h : cols t.good.omap γ = mv₂ (stepAct e) v.val δ) :
    Y.Scene δ n where
  u := t.gauges p.u * v
  pieces := p.pieces
  pos := p.pos
  le := p.le
  cell i := (p.cell i).transfer t
  shows i := by
    rw [Submonoid.coe_mul, mv₂_mul, ← h, ← t.omap_act]
    exact (p.shows i).transfer t
  cover := by
    have e := Ideal.map_span t.f.hom (Set.range fun i => (p.cell i).f)
    rw [p.cover, Ideal.map_top, ← Set.range_comp] at e
    exact e.symm

variable (v : Gauge ι (Step S)) (h : cols t.good.omap γ = mv₂ (stepAct e) v.val δ)

theorem cost_shift (p : X.Scene γ n) (q : Y.P → ℝ) :
    (p.shift t v h).cost q = p.cost (q ∘ t.travel) := rfl

theorem Fine.shift {p : X.Scene γ n} {ε} (hp : p.Fine ε)
    (c : ∀ x, ‖t.travel x‖ ≤ ‖x‖) :
    (p.shift t v h).Fine ε :=
  fun i a b => (c _).trans (hp i a b)

end Scene

/-- Use another chart as observation. -/
def Observer.pullback (o : Y.Observer) (c : ∀ x, ‖t.travel x‖ ≤ ‖x‖) :
    X.Observer where
  M := o.M
  act := o.act.comp (Steps.map (loc t.f))
  μ := o.μ.comp t.travel
  read := o.read.comp t.good.omap
  readL r h := (o.readL _ (t.full h)).comp (t.good.away r).omap
  contract x := (o.contract _).trans (c x)
  μ_act z x := by
    rw [ContinuousLinearMap.comp_apply, t.act, o.μ_act]; rfl
  read_act z x := by
    rw [LinearMap.comp_apply, t.good.omap_act]
    exact o.read_act (Steps.map (loc t.f) z) _
  res r _ y := by
    rw [LinearMap.comp_apply, ← t.good.ores_omap, o.res]; rfl
  raw x := by rw [LinearMap.comp_apply, ← t.raw, o.raw]; rfl
  rawL r _ x := by rw [LinearMap.comp_apply, ← t.rawL, o.rawL]; rfl
  bound r h x z hz := by
    rw [LinearMap.comp_apply, Deco.Hom.omap_act, ← t.rawL]
    exact (o.bound _ (t.full h) _ _ ((ContinuousMap.norm_le _ zero_le_one).mpr
      (fun _ => (z.norm_coe_le_norm _).trans hz))).trans (c x)
  small {s} hs := by
    apply o.small (s := fun n => t.good.omap (s n))
    apply (Sites.Locally.pull hs t.good.arrow).mono
    intro W g
    have eq : ∀ n, (Ω k).map g.op (t.good.omap (s n)) =
        (Ω k).map (g ≫ t.good.arrow).op (s n) :=
      fun n => (ConcreteCategory.congr_hom ((Ω k).map_comp _ _) _).symm
    simp only [eq]
    exact id

end Room
end OAI.NumberTheory.Langlands.FundamentalCurve.Global

/-!
## The observation estimates
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {d : Deco R} {X : Room d}
  {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Room

namespace Observer
variable (o : X.Observer)

/-- Read columns. -/
def view : Col ι d.O →ₗ[ℂ] Col ι o.M := cols o.read

/-- Read physical columns. -/
def see : Col ι X.P →ₗ[ℂ] Col ι o.M := cols o.μ.toLinearMap

omit [DecidableEq ι] in
theorem see_contract (x : Col ι X.P) : ‖o.see x‖ ≤ ‖x‖ :=
  cols_bound _ o.contract x

theorem view_gauge (u : Gauge ι (Step R)) (γ) :
    o.view (mv₂ (stepAct d) u.val γ) = mv₂ (alg o.act) u.val (o.view γ) :=
  cols_mv₂ _ _ _ id o.read_act u.val γ

theorem see_gauge (u : Gauge ι (Step R)) (x) :
    o.see (mv₂ (alg X.act) u.val x) = mv₂ (alg o.act) u.val (o.see x) :=
  cols_mv₂ _ _ _ id o.μ_act u.val x

/-- Error invariant under gauge change. -/
theorem dist_gauge (u : Gauge ι (Step R)) (γ x) :
    dist (o.view (mv₂ (stepAct d) u.val γ)) (o.see (mv₂ (alg X.act) u.val x)) =
      dist (o.view γ) (o.see x) := by
  rw [o.view_gauge, o.see_gauge, dist_eq_norm, ← map_sub, norm_mv₂, ← dist_eq_norm]

end Observer

namespace Scene

variable {γ : Col ι d.O} {n : ℕ} {p : X.Scene γ n} {ε : ℝ} (hp : p.Fine ε)
include hp

theorem Fine.dist_main (o : X.Observer) (k i) :
    dist (o.view (mv₂ (stepAct d) p.u.val γ) i) (o.μ ((p.cell k).x i)) ≤ n * ε := by
  let c := p.cell k
  change dist (o.read _) _ ≤ _
  rw [← o.res c.f c.full, p.shows k i, map_add, map_sum, o.rawL,
      dist_eq_norm, add_sub_cancel_left]
  refine (norm_sum_le ..).trans ?_
  apply Finset.sum_le_card_nsmul _ _ ε ?_ |>.trans _
  · intro j _
    exact (o.bound _ _ _ _ (c.bound i j)).trans (hp k i j)
  · simp

theorem Fine.price_zero (o : X.Observer) (hγ : o.view γ = 0) :
    p.priceObs o ≤ n * (Fintype.card ι * ((n * ε)^2 + n * ε^2)) := by
  unfold priceObs cost
  apply Finset.sum_le_card_nsmul _ _ (Fintype.card ι * ((n * ε)^2 + n * ε^2)) ?_ |>.trans _
  · intro k _
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    apply Finset.sum_le_card_nsmul
    intro i _
    apply add_le_add
    · apply pow_le_pow_left₀ (norm_nonneg _)
      have h := hp.dist_main o k i
      rw [o.view_gauge, hγ, map_zero] at h
      exact (dist_zero_left _).symm.le.trans h
    · apply Finset.sum_le_card_nsmul _ _ (ε ^ 2) ?_ |>.trans _
      · intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) ((o.contract _).trans (hp k i j)) _
      · simp
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast p.le) (by positivity)

/-- Extract a simultaneous approximation, compatible with *all*
contractive observations. -/
theorem Fine.approx :
    ∃ x, ∀ o : X.Observer, dist (o.view γ) (o.see x)^2 ≤
      Fintype.card ι * (n * ε)^2 := by
  let k : Fin p.pieces := ⟨0,p.pos⟩
  let y := WithLp.toLp 2 (fun i => ((p.cell k).x i : X.P))
  refine ⟨mv₂ (alg X.act) (p.u⁻¹).val y, fun o => ?_⟩
  rw [← o.dist_gauge p.u, ← mv₂_mul, ← Submonoid.coe_mul, mul_inv_cancel,
      Submonoid.coe_one, mv₂_one, PiLp.dist_sq_eq_of_L2]
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    pow_le_pow_left₀ dist_nonneg (hp.dist_main o k i) _

end Scene

namespace Pinches

private theorem choose (f : ℝ → ℝ) (c : Continuous f) (z : f 0 = 0)
    {ε} (hε : 0 < ε) : ∃ δ > 0, f δ < ε :=
  (eventually_mem_nhdsWithin.and <| (c.tendsto 0).mono_left nhdsWithin_le_nhds
    |>.eventually (gt_mem_nhds ((lt_of_eq_of_lt z hε))) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioi (0:ℝ) ∧ f δ < ε).exists

variable {M : Type} {ρ : M → X.Move} {o : X.Observer}
variable {γ : Col ι d.O} (p : Pinches ι ρ o)
include p

theorem vanishes (inv : Orbit ρ γ) (hγ : o.view γ = 0) : γ = 0 := by
  obtain ⟨n,h⟩ := p.fine inv
  apply p.dry inv n
  intro ε hε
  obtain ⟨δ,hδ,g⟩ := Pinches.choose
    (fun x => n * (Fintype.card ι * ((n * x)^2 + n * x^2)))
    (by fun_prop) (by simp) hε
  obtain ⟨q,hq⟩ := h δ hδ
  exact p.squeeze inv q ε ((hq.price_zero o hγ).trans_lt g)

/-- Approximate an orbit invariant section simultaneously for all observers. -/
theorem approx (inv : Orbit ρ γ) {ε} (hε : 0 < ε) :
    ∃ x, ∀ m : X.Observer, dist (m.view γ) (m.see x) ≤ ε := by
  obtain ⟨n,h⟩ := p.fine inv
  obtain ⟨δ,hδ,g⟩ := Pinches.choose (fun x => Fintype.card ι * (n * x)^2)
    (by fun_prop) (by simp) (pow_pos hε 2)
  obtain ⟨q,hq⟩ := h δ hδ
  obtain ⟨x,hx⟩ := hq.approx
  exact ⟨x,fun m => (sq_le_sq₀ dist_nonneg hε.le).mp ((hx m).trans g.le)⟩

end Pinches

end Room
end OAI.NumberTheory.Langlands.FundamentalCurve.Global

/-!
## Algebraic formalism of definite representatives
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {d : Deco R} {X : Room d}
  {S : CommAlgCat.{0} k} {e : Deco S} {Y : Room e} {ι M : Type}

namespace Represents

variable {x y : Col ι X.P} {γ δ : Col ι d.O}

theorem unique (h : Represents X x γ) (j : Represents X x δ) : γ = δ :=
  PiLp.ext fun i => (h i).choose_spec.symm.trans (j i).choose_spec

theorem mem (h : Represents X x γ) (i) : x i ∈ X.D := (h i).choose

theorem iff_mem : (∃ γ, Represents X x γ) ↔ ∀ i, x i ∈ X.D :=
  ⟨fun h => h.choose_spec.mem,
    fun h => ⟨WithLp.toLp 2 (fun i => X.raw ⟨_,h i⟩), fun i => ⟨h i,rfl⟩⟩⟩

theorem zero : Represents X (0 : Col ι X.P) 0 := fun _ => ⟨X.D.zero_mem,map_zero X.raw⟩

theorem add (h : Represents X x γ) (j : Represents X y δ) :
    Represents X (x+y) (γ+δ) := by
  intro i
  obtain ⟨hx,ex⟩ := h i
  obtain ⟨hy,ey⟩ := j i
  exact ⟨X.D.add_mem hx hy, (map_add X.raw ⟨_,hx⟩ ⟨_,hy⟩).trans (congrArg₂ _ ex ey)⟩

theorem smul (h : Represents X x γ) (c : ℂ) : Represents X (c • x) (c • γ) := by
  intro i
  obtain ⟨hx,ex⟩ := h i
  exact ⟨X.D.smul_mem c hx, (map_smul X.raw c ⟨_,hx⟩).trans (congrArg (c • ·) ex)⟩

theorem transfer (t : X.Transfer Y) (h : Represents X x γ) :
    Represents Y (cols t.travel.toLinearMap x) (cols t.good.omap γ) := by
  intro i
  obtain ⟨p,eq⟩ := h i
  refine ⟨t.mem ⟨_,p⟩, ?_⟩
  rw [cols_apply t.good.omap, ← eq]
  exact t.raw ⟨_,p⟩

theorem gauge [Fintype ι] (h : Represents X x γ) (u : Matrix ι ι (Step R))
    (hu : ∀ i j, X.Regular (u i j)) :
    Represents X (mv₂ (alg X.act) u x) (mv₂ (stepAct d) u γ) := by
  intro i
  let f j : X.D := ⟨_,(hu i j).mem ⟨_,h.mem j⟩⟩
  rw [show mv₂ (alg X.act) u x i = ∑ j, (f j : X.P) from rfl, ← Submodule.coe_sum]
  refine ⟨(∑ j, f j).property, ?_⟩
  rw [Subtype.coe_eta, map_sum, mv₂_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← (h j).choose_spec]
  exact (hu i j).raw ⟨_,h.mem j⟩

end Represents

variable [Fintype ι] [DecidableEq ι]
variable {ρ : M → X.Move} {u : M → Gauge ι (Step R)}

theorem twist_apply (m) (x) : twist ρ u m x =
    mv₂ (alg X.act) (u m).val (cols (ρ m).travel.toLinearMap x) := rfl

variable {γ δ : Col ι d.O}

theorem Invariant.orbit (h : Invariant ρ u γ) : Room.Orbit ρ γ := by
  intro m
  refine ⟨(u m)⁻¹, ?_⟩
  conv_rhs => rhs; rw [← h m]
  rw [← mv₂_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, mv₂_one]

theorem Invariant.sub (h : Invariant ρ u γ) (j : Invariant ρ u δ) :
    Invariant ρ u (γ - δ) := by
  intro m
  rw [map_sub, map_sub, h m, j m]

end OAI.NumberTheory.Langlands.FundamentalCurve.Global
