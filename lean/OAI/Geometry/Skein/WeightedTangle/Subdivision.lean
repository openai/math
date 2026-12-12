import OAI.Geometry.Skein.WeightedTangle.Grafting
import OAI.Geometry.Skein.WeightedTangle.Plots

/-!
Finite nonzero weight fibers determine where an input port meets the exterior. Subdivisions cut a
tangle into operations and compare different cuts by refinement.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

section Dry
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

def FiniteNonzeroFibers (A : ColoredOp t s) : Prop :=
  ∀ c : ℝ, c ≠ 0 → (_root_.Function.support (A.profile c)).Finite

lemma FiniteNonzeroFibers.var [Subsingleton I] (i : I) : FiniteNonzeroFibers (ColoredOp.var t i) :=
  fun _ _ => by
    change (_root_.Function.support (0 : FrameField (L i))).Finite
    rw [support_zero]; exact finite_empty

lemma FiniteNonzeroFibers.graft [Finite I] {J : I → Type} {K : Type}
    {R : K → Manifold.Collars.CollaredPiece 2}
    {u : ∀ k, WeightedTangle.Site (R k)} {r : ∀ i, J i → K} (hr : InputPartition r)
    {A : ColoredOp t s} {B : ∀ i, ColoredOp (fun j => u (r i j)) (t i)}
    (h : FiniteNonzeroFibers A) (k : ∀ i, FiniteNonzeroFibers (B i)) : FiniteNonzeroFibers
      (A.graft u hr B) := by
  intro c hc
  refine ((h c hc).union (finite_iUnion fun i => (k i c hc).image (A.placements i).f)).subset ?_
  intro x hx
  change A.paste (fun i => (B i).profile) c x ≠ 0 at hx
  rcases A.orOuter x with ho | ⟨i,y,rfl⟩
  · rw [A.pasted_out _ _ ho] at hx; exact Or.inl hx
  rw [A.pasted_supp] at hx
  exact Or.inr (mem_iUnion.mpr ⟨i, y, hx, rfl⟩)

end Dry

def smallDepth : Filter OpenUnit := comap Subtype.val (𝓝 (0 : ℝ))

instance : smallDepth.NeBot := by
  rw [smallDepth, comap_neBot_iff_frequently, Subtype.range_coe_subtype,
    ← mem_closure_iff_frequently]
  exact (closure_Ioo (ne_of_lt (zero_lt_one' ℝ))).symm ▸ (left_mem_Icc.mpr zero_le_one)

lemma smallDepth_halfGerm (p : P) :
    Tendsto (fun d : OpenUnit => (p, (0, d))) smallDepth (halfGerm p) :=
  tendsto_const_nhds.prodMk (tendsto_const_nhds.prodMk tendsto_id)

abbrev exteriorPoint (v : Port M) : M.X := M.body.collar.boundary v.center

lemma smallDepth_exterior (v : Port M) :
    Tendsto (fun d : OpenUnit => M.interiorInclusion (v.half (0, d))) smallDepth
      (𝓝 (exteriorPoint v)) := by
  unfold Port.half
  simp only [M.interiorInclusion_innerCollar]
  have k : Tendsto toHalf smallDepth (𝓝 0) :=
    tendsto_subtype_rng.mpr tendsto_comap
  exact M.body.collar.emb.continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds k)

lemma exterior_ne (v : Port M) (x : M.inside.X) : M.interiorInclusion x ≠ exteriorPoint v :=
  fun e => M.body.inner_not_boundary x ⟨_, e.symm⟩

lemma weightedAxis_ne (c : ℝ) (b : Bool) (d : OpenUnit) :
    weightedAxis c c (inc b (0, d)) ≠ 0 := by
  simp only [weightedAxis, ite_true, axis, inc]
  rw [indicator_of_mem]
  swap; · rfl
  intro h
  obtain ⟨v, n⟩ := exists_ne (0 : Plane)
  exact n (DFunLike.congr_fun h (v, 0))

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, ColoredOp (t p) (s p)} {p : P}

lemma carries_of_finiteNonzeroFibers [Finite I] (h : ColoredOpPlot A)
    (k : FiniteNonzeroFibers (A p)) {v}
    (hv : IsPortSection s v) :
    ∃ i u, IsPortSection (fun q => t q i) u ∧ carries A p i u v := by
  refine ((h.clear p).output _ hv).resolve_left ?_
  intro out
  let c := (v p).weight
  let a (q : P) (i : I) := ((h.dom i).realizable.choose q).toColoredTangle
  have z := h.regularOp (a := a) fun i => (h.dom i).realizable.choose_spec
  have fin := (k c (v p).ne).image M.interiorInclusion
  apply show exteriorPoint (v p) ∉ M.interiorInclusion '' _root_.Function.support
    ((A p).profile c) from
    fun ⟨x, _, e⟩ => exterior_ne _ x e
  refine fin.isClosed.mem_of_tendsto (smallDepth_exterior _) ?_
  filter_upwards [(smallDepth_halfGerm p).eventually out,
    (smallDepth_halfGerm p).eventually (hv.half_fill h.cod c (z.1 c) p false)] with d hd he
  refine mem_image_of_mem _ ?_
  intro he'
  have e : (A p).fill (a p) c ((v p).half (0, d)) = 0 := ((A p).exterior _ c hd).trans he'
  have hz : pullFrame HalfSpace (v p).half ((A p).fill (a p) c) (0, d) = 0 :=
    pullFrame_mono (b' := 0) e
  exact (inc_here false (0, d)).supp_iff.mpr (weightedAxis_ne _ _ _) (he.symm.trans hz)

variable {c : ℝ} {f : P → PortCoordinates → M.inside.X}

lemma smallDepth_inc (b : Bool) :
    Tendsto (fun d : OpenUnit => inc b (0, d)) smallDepth (𝓝 0) :=
  (continuous_snd.continuousAt.tendsto).comp ((halfGerm_inc Topology.Prism.unit.point b).comp
      (smallDepth_halfGerm _))

lemma atInput_of_finiteNonzeroFibers (k : FiniteNonzeroFibers (A p)) (hc : c ≠ 0)
    (seam : Seam A p f c)
    (b : Bool) :
    ∃ i u, IsPortSection (fun q => t q i) u ∧ AtInput A p f c b i u := by
  refine (seam.sides b).resolve_left ?_
  intro out
  let x := f p 0
  have tnd : Tendsto (fun d : OpenUnit => f p (inc b (0, d))) smallDepth (𝓝 x) :=
    seam.localDiffeoAt.continuous.tendsto.comp (smallDepth_inc b)
  let W := _root_.Function.support ((A p).profile c) \ {x}
  have fin : W.Finite := (k c hc).sdiff
  apply show x ∉ W from fun h => h.2 rfl
  refine fin.isClosed.mem_of_tendsto tnd ?_
  filter_upwards [(smallDepth_halfGerm p).eventually out,
    ((halfGerm_inc p b).comp (smallDepth_halfGerm p)).eventually seam.through,
    (smallDepth_inc b).eventually seam.localDiffeoAt.left] with d hd he inj
  constructor
  · intro hn
    exact weightedAxis_ne c b d ((he hd c).symm.trans (pullFrame_mono (b' := 0) hn))
  · intro h
    change f p _ = f p 0 at h
    have e : inc b (0, d) = 0 := inj.symm.trans
      ((congrArg _ h).trans seam.localDiffeoAt.left.self_of_nhds)
    have := congrArg Prod.snd e
    cases b <;> simp [inc, d.prop.1.ne'] at this

def tendsToPort {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} (a : ColoredOp t s)
    (i : I)
    (u : Port (L i)) (x : M.inside.X) : Prop :=
  Tendsto (fun d : OpenUnit => (a.placements i).f (u.half (0, d))) smallDepth (𝓝 x)

variable {b : Bool} {i : I} {u : P → Port (L i)}

lemma lands_of_side (cont : PlotAt PortSpace (Inner M) f p (0 : PortCoordinates))
    (eqn : ∀ᶠ y in halfGerm p,
      ((A y.1).placements i).f ((u y.1).half y.2) = f y.1 (inc b y.2)) :
    tendsToPort (A p) i (u p) (f p 0) :=
  (cont.tendsto.comp ((halfGerm_inc p b).comp (smallDepth_halfGerm p))).congr'
    (((smallDepth_halfGerm p).eventually eqn).mono fun _ h => h.symm)

lemma lands_of_atInput (s : Seam A p f c) (hit : AtInput A p f c b i u) :
    tendsToPort (A p) i (u p) (f p 0) :=
  lands_of_side s.plot hit.2.2

lemma lands_unique {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M}
    {a : ColoredOp t s}
    {v : Port (L i)} {x y}
    (hx : tendsToPort a i v x) (hy : tendsToPort a i v y) : x = y := by
  let : T2Space M.inside.X := M.inside.hausdorff
  exact tendsto_nhds_unique hx hy

/-- Two slots cannot carry the same half-edge (and this identifies the ports). -/
lemma reflectionPlacement_injective {j : I} {v : P → Port (L j)}
    (hu : IsPortSection (fun q => t q i) u) (hv : IsPortSection (fun q => t q j) v)
    (e : ∀ᶠ y in halfGerm p, ((A y.1).placements i).f ((u y.1).half y.2)
      = ((A y.1).placements j).f ((v y.1).half y.2)) :
    ∃ h : i = j, h ▸ u = v := by
  obtain ⟨d, hd⟩ := ((smallDepth_halfGerm p).eventually e).exists
  obtain rfl : i = j := by_contra fun n => (A p).distinct n _ ⟨_, hd.symm⟩
  refine ⟨rfl, hu.eq hv (p := p) ?_⟩
  exact congrArg Prod.fst ((L i).innerCollar_embedding.injective (((A p).placements i).inj hd))

lemma atInput_of_lands (h : ColoredOpPlot A) (hu : IsPortSection (fun q => t q i) u)
    (seam : Seam A p f c) (hit : tendsToPort (A p) i (u p) (f p 0)) :
    AtInput A p f c (u p).out i u := by
  suffices z : ∀ᶠ y in 𝓝 (p, f p 0), ∀ d : OpenUnit,
      ((A y.1).placements i).f ((u y.1).half (0, d)) = y.2 →
        AtInput A p f c (u p).out i u by
    unfold tendsToPort at hit
    obtain ⟨d, hd⟩ := ((tendsto_const_nhds.prodMk_nhds hit).eventually z).exists
    exact hd d rfl
  refine seam.plot.lift seam.localDiffeoAt (halfGerm_merge ?_ ?_)
  · filter_upwards [seam.cut] with y hy d hd
    exact (hy (mem_iUnion.mpr ⟨i, _, hd⟩)).elim
  intro b
  rcases seam.sides b with free | ⟨j,v,hv,sv⟩
  · filter_upwards [free] with y hy d hd
    exact (hy (mem_iUnion.mpr ⟨i, _, hd⟩)).elim
  have lim : Tendsto (fun y : P × HalfCollar => (y.1, (v y.1).chart y.2.1)) (halfGerm p)
      (𝓝 (p, (v p).center)) :=
    (halfGerm_param p).prodMk_nhds (((hv.plot (h.dom j)).2 p).tendsto.comp (halfGerm_port p))
  filter_upwards [sv.2.2, lim.eventually (hv.locally_separated (h.dom j) p)] with y e apart d hd
  obtain rfl : i = j := by_contra fun n => (A y.1).distinct n _ ⟨_, (hd.trans e.symm).symm⟩
  have eqn : (u y.1).center = (v y.1).chart y.2.1 :=
    congrArg Prod.fst ((L i).innerCollar_embedding.injective (((A y.1).placements i).inj (hd.trans e.symm)))
  obtain rfl : u = v := hu.eq hv (eqn.trans (apart _ (eqn ▸ hu.seed y.1)).2)
  rw [sv.2.1]
  exact sv

lemma not_lands {v x} (hv : carries A p i u v)
    (hit : tendsToPort (A p) i (u p) x) : False := by
  have e : Tendsto (fun d : OpenUnit => M.interiorInclusion ((v p).half (0, d))) smallDepth
      (𝓝 (M.interiorInclusion x)) := by
    refine (M.interiorInclusion_embedding.continuous.continuousAt.tendsto.comp hit).congr' ?_
    exact ((smallDepth_halfGerm p).eventually hv.2.2).mono fun _ h => congrArg M.interiorInclusion h
  exact exterior_ne _ _ (tendsto_nhds_unique e (smallDepth_exterior _))

section Point
variable {s' : WeightedTangle.Site M} {t' : ∀ i, WeightedTangle.Site (L i)}

/-- Loose line (tests centers only). -/
def JoinsOutput (a : ColoredOp t' s') (i : I) (u : Port (L i)) (v : Port M) : Prop :=
  ∀ᶠ d in smallDepth, (a.placements i).f (u.half (0, d)) = v.half (0, d)

def JoinsInputs (a : ColoredOp t' s') (i : I) (u : Port (L i)) (j : I) (v : Port (L j)) : Prop :=
  u.out ≠ v.out ∧ ∃ x, tendsToPort a i u x ∧ tendsToPort a j v x

lemma JoinsInputs.symm {a : ColoredOp t' s'} {i j u v} (h : JoinsInputs a i u j v) :
    JoinsInputs a j v i u := ⟨h.1.symm, h.2.imp fun _ => And.symm⟩

end Point

lemma joinsOutput_of_carries {v} (e : carries A p i u v) : JoinsOutput (A p) i (u p) (v p) :=
  (smallDepth_halfGerm p).eventually e.2.2

lemma joinsOutput_input_unique {j u' v}
    (hu : IsPortSection (fun q => t q i) u) (hu' : IsPortSection (fun q => t q j) u')
    (a : JoinsOutput (A p) i (u p) v) (b : JoinsOutput (A p) j (u' p) v) :
    ∃ h : i = j, h ▸ u = u' := by
  obtain ⟨_, ha, hb⟩ := (a.and b).exists
  have e := ha.trans hb.symm
  obtain rfl : i = j := by_contra fun n => (A p).distinct n _ ⟨_, e.symm⟩
  refine ⟨rfl, hu.eq hu' (p := p) ?_⟩
  exact congrArg Prod.fst ((L i).innerCollar_embedding.injective (((A p).placements i).inj e))

lemma joinsOutput_output_unique {v w}
    (hv : IsPortSection s v) (hw : IsPortSection s w)
    (a : JoinsOutput (A p) i (u p) (v p)) (b : JoinsOutput (A p) i (u p) (w p)) : v = w := by
  obtain ⟨_, ha, hb⟩ := (a.and b).exists
  exact hv.eq hw (p := p) (congrArg Prod.fst (M.innerCollar_embedding.injective (ha.symm.trans hb)))

lemma carries_of_joinsOutput [Finite I] (h : ColoredOpPlot A) (k : FiniteNonzeroFibers (A p))
    (hu : IsPortSection (fun q => t q i) u)
    {v} (hv : IsPortSection s v)
    (a : JoinsOutput (A p) i (u p) (v p)) : carries A p i u v := by
  obtain ⟨j, u', hu', b⟩ := carries_of_finiteNonzeroFibers h k hv
  obtain ⟨rfl, e⟩ := joinsOutput_input_unique hu hu' a (joinsOutput_of_carries b)
  obtain rfl : u = u' := e
  exact b

variable {j : I} {v : P → Port (L j)}

lemma seam_of_joinsInputs (h : ColoredOpPlot A)
    (hu : IsPortSection (fun q => t q i) u) (hv : IsPortSection (fun q => t q j) v)
    (a : JoinsInputs (A p) i (u p) j (v p)) :
    ∃ f, Seam A p f (u p).weight ∧ AtInput A p f (u p).weight (u p).out i u ∧
      AtInput A p f (u p).weight (v p).out j v := by
  obtain ⟨x, hx, kx⟩ := a.2
  rcases (h.clear p).input _ _ hu with ⟨_,_,hc⟩ | ⟨f,s,m⟩
  · exact (not_lands hc hx).elim
  obtain rfl := lands_unique hx (lands_of_atInput s m)
  exact ⟨f, s, m, atInput_of_lands h hv s kx⟩

lemma joinsInputs_unique (h : ColoredOpPlot A) {j' v'}
    (hu : IsPortSection (fun q => t q i) u)
    (hv : IsPortSection (fun q => t q j) v) (hv' : IsPortSection (fun q => t q j') v')
    (a : JoinsInputs (A p) i (u p) j (v p)) (b : JoinsInputs (A p) i (u p) j' (v' p)) :
    ∃ e : j = j', e ▸ v = v' := by
  obtain ⟨f, s, m, n⟩ := seam_of_joinsInputs h hu hv a
  obtain ⟨x, hx, kx⟩ := b.2
  obtain rfl := lands_unique hx (lands_of_atInput s m)
  have o := atInput_of_lands h hv' s kx
  have e : (v p).out = (v' p).out := by
    have t : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
    exact t _ _ _ a.1 b.1
  rw [e] at n
  apply reflectionPlacement_injective (A := A) (p := p) hv hv'
  filter_upwards [n.2.2, o.2.2] with y e e'
  exact e.trans e'.symm

lemma halfGerm_again {r : P × HalfCollar → Prop} (h : ∀ᶠ y in halfGerm p, r y) :
    ∀ᶠ q in 𝓝 p, ∀ᶠ y in halfGerm q, r y := by
  obtain ⟨a, ha, b, hb, e⟩ := mem_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr ha).mono fun _ k =>
    mem_prod_iff.mpr ⟨_, k, _, hb, e⟩

lemma either (h : ColoredOpPlot A) (k : FiniteNonzeroFibers (A p))
    (hu : IsPortSection (fun q => t q i) u) :
    (∃ w, IsPortSection s w ∧ carries A p i u w) ∨
    ∃ j v, IsPortSection (fun q => t q j) v ∧ JoinsInputs (A p) i (u p) j (v p) := by
  refine ((h.clear p).input _ _ hu).imp_right ?_
  rintro ⟨f, seam, m⟩
  obtain ⟨j, v, hv, n⟩ := atInput_of_finiteNonzeroFibers k (u p).ne seam (!(u p).out)
  exact ⟨j, v, hv, (by rw [n.2.1]; simp), _, lands_of_atInput seam m, lands_of_atInput seam n⟩

private lemma cross {R : P → Prop} (h : ∀ p, ∀ᶠ q in 𝓝 p, R q ↔ R p)
    (p q : P) : R p ↔ R q := by
  let : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  have f : IsLocallyConstant R := (IsLocallyConstant.iff_eventually_eq _).mpr
    fun p => (h p).mono fun _ => propext
  exact (f.apply_eq_of_preconnectedSpace p q).to_iff

variable [Finite I]

lemma joinsOutput_through (h : ColoredOpPlot A) (k : ∀ p, FiniteNonzeroFibers (A p))
    (hu : IsPortSection (fun q => t q i) u)
    {w} (hw : IsPortSection s w) (p q : P) :
    JoinsOutput (A p) i (u p) (w p) ↔ JoinsOutput (A q) i (u q) (w q) := by
  refine cross (R := fun p => JoinsOutput (A p) i (u p) (w p)) (fun r => ?_) p q
  obtain ⟨j, v, hv, c⟩ := carries_of_finiteNonzeroFibers h (k r) hw
  filter_upwards [halfGerm_again c.2.2] with a ha
  have b := joinsOutput_of_carries c
  have b' : JoinsOutput (A a) j (v a) (w a) := (smallDepth_halfGerm a).eventually ha
  constructor
  · intro t
    obtain ⟨rfl, e⟩ := joinsOutput_input_unique hu hv t b'
    exact (show u = v from e).symm ▸ b
  · intro t
    obtain ⟨rfl, e⟩ := joinsOutput_input_unique hu hv t b
    exact (show u = v from e).symm ▸ b'

lemma joinsInputs_through (h : ColoredOpPlot A) (k : ∀ p, FiniteNonzeroFibers (A p))
    (hu : IsPortSection (fun q => t q i) u) (hv : IsPortSection (fun q => t q j) v) (p q : P) :
    JoinsInputs (A p) i (u p) j (v p) ↔ JoinsInputs (A q) i (u q) j (v q) := by
  refine cross (R := fun p => JoinsInputs (A p) i (u p) j (v p)) (fun r => ?_) p q
  rcases either h (k r) hu with ⟨w,hw,c⟩ | ⟨j',v',hv',b⟩
  · have t' (a) : ¬ JoinsInputs (A a) i (u a) j (v a) := by
      rintro ⟨-, x, hx, -⟩
      exact not_lands (carries_of_joinsOutput h (k a) hu hw
        ((joinsOutput_through h k hu hw r a).mp (joinsOutput_of_carries c))) hx
    simp [t']
  obtain ⟨f, seam, m, n⟩ := seam_of_joinsInputs h hu hv' b
  have move : Tendsto (fun a : P => (a, (0 : PortCoordinates))) (𝓝 r) (𝓝 (r, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [move.eventually seam.plot.around, halfGerm_again m.2.2, halfGerm_again n.2.2]
    with a hfa ma na
  have b' : JoinsInputs (A a) i (u a) j' (v' a) :=
    ⟨by rw [((hu.plot (h.dom _)).1 a r).2,((hv'.plot (h.dom _)).1 a r).2]; exact b.1,
      _, lands_of_side hfa ma, lands_of_side hfa na⟩
  constructor
  · intro d
    obtain ⟨rfl, e⟩ := joinsInputs_unique h hu hv hv' d b'
    exact (show v = v' from e).symm ▸ b
  · intro d
    obtain ⟨rfl, e⟩ := joinsInputs_unique h hu hv hv' d b
    exact (show v = v' from e).symm ▸ b'

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Subdivision
open PortAction _root_.CategoryTheory

structure LocalModels where
  Key : Type
  chamber : Key → Manifold.Collars.CollaredPiece 2
  nonempty_interior k : Nonempty (chamber k).inside.X
  site : ∀ k, WeightedTangle.Site (chamber k)
  wire : ∀ k, RegularTangle (site k)

variable (R : LocalModels)

def nullaryWire (k : R.Key) : RegularOp (L := Empty.elim) (fun i => Empty.elim i) (R.site k) :=
  .null _ (R.wire k)

structure Index where
  J : Type
  fin : Finite J
  key : J → R.Key

instance (d : Index R) : Finite d.J := d.fin

variable {R} {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

def Index.chamber (d : Index R) (L : I → Manifold.Collars.CollaredPiece 2) :
    I ⊕ d.J → Manifold.Collars.CollaredPiece 2 :=
  Sum.elim L (R.chamber ∘ d.key)

def Index.sites (d : Index R) (t : ∀ i, WeightedTangle.Site (L i)) :
    ∀ i, WeightedTangle.Site (d.chamber L i)
  | .inl i => t i
  | .inr j => R.site (d.key j)

/-- `FiniteNonzeroFibers` decomposition, equal after substituting arcs. -/
structure CutData (d : Index R) (A : RegularOp t s) where
  cut : RegularOp (d.sites t) s
  finiteFibers : FiniteNonzeroFibers cut.toColoredOp
  old i : cut.placements (.inl i) = A.placements i
  inside j c : pullFrame (Inner (R.chamber (d.key j))) (cut.placements (.inr j)).f (A.profile c) =
    (R.wire (d.key j)).profile c
  outside x : x ∈ Exterior cut.placements → ∀ c, cut.profile c x = A.profile c x

structure Cutting (R : LocalModels) (A : RegularOp t s) where
  idx : Index R
  plan : CutData idx A

variable {A : RegularOp t s}

abbrev Mark (R : LocalModels) (M : Manifold.Collars.CollaredPiece 2) :=
  Σ k : R.Key, Manifold.Collars.OrientedEmbedding (R.chamber k).inside M.inside

def Mark.post (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) (x : Mark R M) :
    Mark R N :=
  ⟨x.1, Manifold.Collars.OrientedEmbedding.comp x.2 e⟩

abbrev Cutting.spot (D : Cutting R A) (j : D.idx.J) := D.plan.cut.placements (.inr j)

def Cutting.marks (D : Cutting R A) : Set (Mark R M) := range fun j => ⟨_, D.spot j⟩

abbrev Layers (D : Cutting R A) := ∀ j : D.idx.J, Cutting R (nullaryWire R (D.idx.key j))

def Cutting.becomes (D : Cutting R A) (u : Layers D) (E : Cutting R A) :=
  E.marks = ⋃ j, Mark.post (D.spot j) '' (u j).marks

def Refine (D E : Cutting R A) := ∃ u, D.becomes u E

section family
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ p, RegularOp (t p) (s p)}

structure CutFamily (R : LocalModels) (A : ∀ p, RegularOp (t p) (s p)) where
  idx : Index R
  plan : ∀ p, CutData idx (A p)
  plot : RegularOpPlot (fun p => (plan p).cut)

def CutFamily.pt (D : CutFamily R A) (p : P) : Cutting R (A p) := ⟨D.idx, D.plan p⟩

def CutFamily.res (D : CutFamily R A) (f : Q ⟶ P) : CutFamily R (fun q => A (f q)) :=
  ⟨_, _, RegularOpPlot.reindex f D.plot⟩

def RefinesFamily (D E : CutFamily R A) :=
  ∃ u : ∀ j : D.idx.J, CutFamily R (fun _ : P => nullaryWire R (D.idx.key j)),
  ∀ p, (D.pt p).becomes (fun j => (u j).pt p) (E.pt p)

lemma RefinesFamily.pt {D E : CutFamily R A} (h : RefinesFamily D E) (p : P) :
    Refine (D.pt p) (E.pt p) :=
  ⟨_, h.choose_spec p⟩

end family

abbrev MovingCuts (P : Topology.Prism) (R : LocalModels) (A : RegularOp t s) :=
  CutFamily R (fun _ : P => A)

def Cutting.const [Finite I] (D : Cutting R A) (P : Topology.Prism) : MovingCuts P R A :=
  ⟨D.idx, fun _ => D.plan, RegularOpPlot.const _⟩

/-- Connection potentials into arbitrary groupoid. -/
structure Diagram (R : LocalModels) (A : RegularOp t s) (C : Type) [Category.{0} C] where
  val : Cutting R A → C
  finer {D E} : Refine D E → (val D ≅ val E)
  triangle {D E F} (h : Refine D E) (k : Refine E F) (l : Refine D F) :
    finer h ≪≫ finer k = finer l
  move {P : Topology.Prism} (D : MovingCuts P R A) (p q : P) : val (D.pt p) ≅ val (D.pt q)
  move_trans {P : Topology.Prism} (D : MovingCuts P R A) (p q r : P) :
    move D p q ≪≫ move D q r = move D p r
  move_res {P Q : Topology.Prism} (D : MovingCuts P R A) (f : Q ⟶ P) (x y : Q) :
    move (D.res f) x y = move D (f x) (f y)
  square {P : Topology.Prism} {D E : MovingCuts P R A} (h : RefinesFamily D E) (p q : P) :
    finer (h.pt p) ≪≫ move E p q = move D p q ≪≫ finer (h.pt q)

structure Coherence {C : Type} [Category.{0} C] (s : Subdivision.Diagram R A C) where
  cmp (D E) : s.val D ≅ s.val E
  trans D E F : cmp D E ≪≫ cmp E F = cmp D F
  finer {D E} (h : Refine D E) : s.finer h = cmp D E
  move {P : Topology.Prism} (D : MovingCuts P R A) (p q : P) :
    s.move D p q = cmp (D.pt p) (D.pt q)

section
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ p, RegularOp (t p) (s p)}

inductive CutFamilyStep : CutFamily R A → CutFamily R A → Prop
| finer {D E} : RefinesFamily D E → CutFamilyStep D E
| move {Q : Topology.Prism} (D : CutFamily R (fun z : P.prod Q => A (Topology.Prism.left z))) (x y : Q) :
    CutFamilyStep (D.res (Topology.Prism.onLeft P x)) (D.res (Topology.Prism.onLeft P y))

structure LocallyCuttable (R : LocalModels) (A : ∀ p, RegularOp (t p) (s p)) : Prop where
  exists_cutFamily (p : P) : ∃ v ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), range f ⊆ v →
    Nonempty (CutFamily R (fun q => A (f q)))
  compare (D E : CutFamily R A) (p : P) :
    ∃ v ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), range f ⊆ v →
      Relation.EqvGen CutFamilyStep (D.res f) (E.res f)

end

structure Coherent (R : LocalModels) : Prop where
  coherence {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {A : RegularOp t s}
    {C : Type} [Category.{0} C] (S : Subdivision.Diagram R A C) : Nonempty (Coherence S)
  locallyCuttable {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {P : Topology.Prism} {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, RegularOp (t p) (s p)} : RegularOpPlot A → LocallyCuttable R A

end Subdivision

end

end OAI.Geometry.Skein.WeightedTangle
