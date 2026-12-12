module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ApproximationUniqueness
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ToricComponents
public import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Germ uniqueness and Zariski density of CM
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Analytic QGrp Hodge AG

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain

variable {m : PointedDomain}

lemma exists_toric (m : PointedDomain) : ∃ x : m.dom, (m.h x).Toric := by
  obtain ⟨T,k,g,h,e⟩ := (m.D.varnish m.p).vernal
  exact ⟨m.act g m.pt,toric_of_inside k (by intro t; rw [h_act (m.warm_moves h)]; exact e t)⟩

lemma toric_act (x : m.dom) {g} (hg : g ∈ m.moves) (q : g ∈ m.P.pts ℚ) :
    (m.h x).Toric ↔ (m.h (m.act g x)).Toric :=
  toric_iff_conj _ _ q (h_act hg x)

abbrev visit (x : m.dom) (g : m.D.plus) := m.act g.val x

lemma visit_move (x : m.dom) {f : m.P → m.dom} (t : Tendsto f (𝓝 1) (𝓝 x))
    (e : ∀ᶠ g in 𝓝 1, Align g (m.h x) (m.h (f g))) :
    ∀ᶠ g in 𝓝 1, g ∈ m.D.plus → g ∈ m.moves ∧ f g = m.act g x := by
  have u := (m.D.quotient x.val).continuous.tendsto 1
  rw [one_smul] at u
  have mo : ∀ᶠ g : m.D.plus in 𝓝 1, g.val ∈ m.moves :=
    (m.D.steam.open_comp.eventually_mem mem_connectedComponent).mono m.moves_conn
  have tv : Tendsto (visit x) (𝓝 1) (𝓝 x) := tendsto_subtype_rng.mpr
    (u.congr' (mo.mono fun _ hg => (act_val hg x).symm))
  have h := continuous_subtype_val.tendsto (1 : m.D.plus)
  have k : ∀ᶠ g : m.D.plus in 𝓝 1, g.val ∈ m.moves ∧ f g.val = visit x g := by
    filter_upwards [mo,h.eventually e,
      ((t.comp h).prodMk_nhds tv).eventually (local_inj x)] with g hg eg kg
    exact ⟨hg,kg _ _ eg (align_act x hg)⟩
  rw [nhds_subtype] at k
  obtain ⟨s,hs,b⟩ := k
  filter_upwards [hs] with g h hg
  exact b (a := ⟨g,hg⟩) h

section

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

private lemma hol_fog {G : QGrp} {f : G → ℂ} (hf : HolAt f 1)
    (h : ∀ᶠ g in 𝓝 1, g ∈ G.pts ℚ → f g = 0) : ∀ᶠ g in 𝓝 1, f g = 0 := by
  rw [G.eventually_one] at h ⊢
  rw [← G.ex_zero] at hf
  have hq : AnalyticAt ℂ (f ∘ G.ex) 0 := by
    apply RegAt.analyticAt
    exact hf.comp (G.hol_ex 0)
  exact RealApproximation.fog hq h

end

/-- Rational translates of x (points themselves stay on this component). -/
abbrev echoes (x : m.dom) := trail (m.moves ⊓ m.P.pts ℚ) x

open scoped Plot in
lemma germ_echo {x : m.dom} {u : m.dom → ℂ} (hu : HolAt u x)
    (h : ∀ᶠ y in 𝓝 x, y ∈ echoes x → u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = 0 := by
  obtain ⟨f,e,p,a⟩ := flag_open x
  have t : Tendsto f (𝓝 1) (𝓝 x) := e ▸ p.continuousAt.tendsto
  have v := visit_move x t a
  have k : ∀ᶠ g in 𝓝 1, u (f g) = 0 := by
    refine hol_fog ((show HolAt u (f 1) by rwa [e]).comp p) ?_
    filter_upwards [t.eventually h,v] with g hz vm q
    obtain ⟨b,r⟩ := vm (m.D.rationalLift ⟨_,q⟩).property
    exact hz ⟨_,⟨b,q⟩,r.symm⟩
  have b := stride_tendsto x
  filter_upwards [b.eventually k,b.eventually v,stride_act x] with y k v r
  rwa [(v (warm_le _ (stride_warm x y))).2,r] at k

lemma toric_echo {x y : m.dom} (hx : (m.h x).Toric) (hy : y ∈ echoes x) :
    (m.h y).Toric := by
  obtain ⟨g,⟨b,q⟩,rfl⟩ := hy
  exact (toric_act x b q).mp hx

lemma germ_toric {x : m.dom} (hx : (m.h x).Toric) {u : m.dom → ℂ} (hu : HolAt u x)
    (h : ∀ᶠ y in 𝓝 x, (m.h y).Toric → u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = 0 :=
  germ_echo hu (h.mono fun _ hy b => hy (toric_echo hx b))

variable {Y : Type} [Var Y] {f : m.dom → Y}

lemma reach (hf : ∀ x, HolAt f x) {A : Set Y} (hA : ZO A) (n : (f ⁻¹' A).Nonempty)
    (x : m.dom) : ∃ y ∈ echoes x, f y ∈ A := by
  classical
  have := m.manifold
  have := m.connected
  obtain ⟨B,_,hB,b,_,_⟩ := exists_affine_open (univ_mem (f := znhds (f x)))
  have k : ∀ᶠ y in 𝓝 x, f y ∈ B :=
    (hf x).continuousAt.eventually (hB.isOpen.eventually_mem b)
  obtain ⟨z,bz,az⟩ := mem_closure_iff_nhds.mp (dense_hol_preimage hf hA n x) _ k
  let c := hB.openImm_val
  obtain ⟨g,hg,gn,ga⟩ := (hA.preimage c.morph).exists_nz (x := ⟨f z,bz⟩) az
  let U := Subtype.val '' nz g
  have u : ZO U := hg.zo_nz.image c
  have d := mem_closure_iff_frequently.mp (dense_hol_preimage hf u ⟨z,_,gn,rfl⟩ x)
  let i y : B := if h : f y ∈ B then ⟨_,h⟩ else ⟨_,b⟩
  have e : ∀ᶠ y in 𝓝 x, f y = (i y).val := k.mono fun _ h => by simp [i,h]
  have hi : HolAt i x := regAt_subtype.mpr ((hf x).congr e)
  by_contra! hn
  have r : ∀ᶠ y in 𝓝 x, g (i y) = 0 := germ_echo ((hg.holAt _).comp hi) (by
    filter_upwards [e] with y ey hy
    by_contra s
    exact hn y hy (ey.symm ▸ (show (i y).val ∈ A from ga s)))
  obtain ⟨y,⟨p,hp,py⟩,ey,ry⟩ := (d.and_eventually (e.and r)).exists
  obtain rfl : p = i y := Subtype.ext (py.trans ey)
  exact hp ry

lemma reach_toric (hf : ∀ x, HolAt f x) {A : Set Y} (hA : ZO A) (n : (f ⁻¹' A).Nonempty) :
    ∃ x, (m.h x).Toric ∧ f x ∈ A := by
  obtain ⟨x,hx⟩ := m.exists_toric
  obtain ⟨y,h,e⟩ := reach hf hA n x
  exact ⟨y,toric_echo hx h,e⟩
