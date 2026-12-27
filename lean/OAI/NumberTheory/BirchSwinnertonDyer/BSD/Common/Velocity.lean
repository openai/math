module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt

/-!
# Velocity calculus
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology

namespace BSD.Common

variable {R K : Type} [CommRing R] [RCLike K]
  {f : R →+* K} {G : GS K}

open scoped Analytic

namespace Arch

abbrev curvesModify {m : ℝ → ℝ} (h : m =ᶠ[𝓝 0] id) :
    curves K →+* curves K :=
  (RingHom.pi (fun t => curvesEval K (m t))).codRestrict _
    (fun g => DifferentiableAt.congr_of_eventuallyEq g.property
      (h.mono fun _ ht => congrArg g.val ht))

lemma curvesJet_modify {m : ℝ → ℝ} (h : m =ᶠ[𝓝 0] id) :
    (curvesJet K).comp (curvesModify h) = curvesJet K := by
  refine RingHom.ext fun g => ?_
  have e : (curvesModify h g).val =ᶠ[𝓝 0] g.val :=
    h.mono fun _ ht => congrArg g.val ht
  exact TrivSqZeroExt.ext e.self_of_nhds e.deriv_eq

lemma curves_isUnit {g : curves K} (h : ∀ t, g.val t ≠ 0) : IsUnit g :=
  isUnit_iff_exists_inv.mpr
    ⟨⟨_, DifferentiableAt.inv g.property (h 0)⟩,
      Subtype.ext (funext fun t => mul_inv_cancel₀ (h t))⟩

end Arch

open Arch

namespace GS

namespace HasVelocity


variable {x y : ℝ → G.pt (.id K)} {v w : G.Lie}

lemma congr (hx : G.HasVelocity x v) (e : x =ᶠ[𝓝 0] y) : G.HasVelocity y v :=
  hx.imp fun _ ⟨h,k⟩ => ⟨(h.and e).mono fun _ ht => ht.1.trans ht.2, k⟩

lemma at_zero (hx : G.HasVelocity x v) : x 0 = 0 := by
  obtain ⟨p,h,k⟩ := hx
  have e := v.reduce_eq_zero
  rw [← k, map_map] at e
  exact h.self_of_nhds.symm.trans e

lemma continuousAt (hx : G.HasVelocity x v) : ContinuousAt x 0 := by
  obtain ⟨p,h,-⟩ := hx
  exact (Sch.continuousAt_family (X := G.space) p (curvesEval K) (fun _ => rfl)
    (fun g => DifferentiableAt.continuousAt g.property)).congr h

lemma add (hx : G.HasVelocity x v) (hy : G.HasVelocity y w) :
    G.HasVelocity (fun t => x t + y t) (v+w) := by
  obtain ⟨p,h,k⟩ := hx
  obtain ⟨q,h',k'⟩ := hy
  refine ⟨p+q,?_,by rw [map_add,k,k']; rfl⟩
  filter_upwards [h,h'] with t ht ht'
  rw [map_add,ht,ht']

lemma neg (hx : G.HasVelocity x v) : G.HasVelocity (fun t => -x t) (-v) := by
  obtain ⟨p,h,k⟩ := hx
  exact ⟨-p,h.mono (fun t ht => by rw [map_neg,ht]),by rw [map_neg,k]; rfl⟩

lemma sub (hx : G.HasVelocity x v) (hy : G.HasVelocity y w) :
    G.HasVelocity (fun t => x t - y t) (v-w) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma zero (G : GS K) : G.HasVelocity (fun _ => 0) 0 :=
  ⟨0, .of_forall (fun _ => map_zero _), map_zero _⟩

end HasVelocity

lemma hasVelocity_curve (p : G.pt (curvesConst K))
    (h : G.map (g := .id K) (curvesEval K 0) rfl p = 0) :
    ∃ v, G.HasVelocity (fun t => G.map (curvesEval K t) rfl p) v :=
  ⟨⟨_, by rw [map_map]; exact h⟩, p, .of_forall (fun _ => rfl), rfl⟩

end GS

namespace Sch.AffChart

section
variable {H : GS R} (c : H.space.AffChart)
  {x : ℝ → H.pt f} {v : (H.bc f).Lie}

lemma exists_curve (hc : c.contains (0 : H.pt f)) (hx : (H.bc f).HasVelocity x v) :
    ∃ p : (H.bc f).pt (curvesConst K),
      c.contains (f := (curvesConst K).comp f) p ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (H.bc f).map (g := .id K) (curvesEval K t) rfl p = x t) ∧
      (H.bc f).map _ (curvesJet_const K) p = v.val := by
  have h0 := hx.at_zero
  obtain ⟨p,h,k⟩ := hx
  have e : H.space.map (g := f) (f := (curvesConst K).comp f) (curvesEval K 0) rfl p =
      (0 : H.pt f) := h.self_of_nhds.trans h0
  obtain ⟨g,hg,he⟩ := c.hom.exists_unit (a := (curvesConst K).comp f) (f := f)
    p (curvesEval K 0) rfl (by rw [e]; exact (c.contains_iff_range _).mp hc)
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), g.val t ≠ 0 :=
    (DifferentiableAt.continuousAt g.property).eventually_ne hg.ne_zero
  obtain ⟨m,hm,hall⟩ := exists_modify hn
  refine ⟨(H.bc f).map (g := curvesConst K) (curvesModify hm) rfl p,
    (c.contains_iff_range _).mpr (he (curvesModify hm) rfl (curves_isUnit hall)), ?_, ?_⟩
  · filter_upwards [hm,h] with t ht ht'
    rw [GS.map_map, ← ht']
    exact GS.map_congr _ (congrArg (curvesEval K) ht) _
  · exact ((H.bc f).map_map_eq (curvesJet_modify hm) _).trans k

lemma hasDeriv_coord (hc : c.contains (0 : H.pt f)) (hx : (H.bc f).HasVelocity x v)
    (s : c.S) :
    HasDerivAt (fun t => c.coord s (x t)) (c.dlieAt hc s v) 0 := by
  obtain ⟨p,hp,h,k⟩ := c.exists_curve hc hx
  let g := c.coord (f := (curvesConst K).comp f) s p
  have e : c.dlieAt hc s v = deriv g.val 0 := by
    have he : (curvesJet K).comp ((curvesConst K).comp f) =
        (SplitSq.incl K K).comp f :=
      congrArg (RingHom.comp · f) (curvesJet_const K)
    rw [dlieAt_apply, ← k]
    exact congrArg TrivSqZeroExt.snd (c.coord_map hp _ he s)
  rw [e]
  apply (DifferentiableAt.hasDerivAt g.property).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  rw [← ht]
  exact c.coord_map hp (curvesEval K t) rfl s

end

lemma dlie_ext {H : GS R} (c : H.space.AffChart)
    (h : c.contains (0 : H.pt (.id R))) {v w : H.Lie}
    (e : ∀ s, c.dlie h s v = c.dlie h s w) : v = w :=
  H.lieTangent.injective (c.dsplit_ext h e)

variable (c : G.space.AffChart) (hc : c.contains (0 : G.pt (.id K)))
  {x : ℝ → G.pt (.id K)} {v : G.Lie}

lemma hasDeriv_coord' (hx : G.HasVelocity x v) (s : c.S) :
    HasDerivAt (fun t => c.coord s (x t)) (c.dlie hc s v) 0 :=
  c.hasDeriv_coord hc hx s

lemma exists_velocity (h0 : x 0 = 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), c.contains (x t))
    (hd : ∀ s, DifferentiableAt ℝ (fun t => c.coord s (x t)) 0) :
    ∃ v, G.HasVelocity x v := by
  obtain ⟨m,hm,hm'⟩ := exists_modify h
  let i := RingHom.pi fun t => c.lift (hm' t)
  have hi (s : c.S) : i s ∈ curves K := by
    refine (hd s).congr_of_eventuallyEq ?_
    filter_upwards [hm] with t ht
    exact (c.coord_of_contains (hm' t) s).symm.trans (congrArg (fun r => c.coord s (x r)) ht)
  let j := i.codRestrict (curves K) hi
  have hj : j.comp c.a = curvesConst K := RingHom.ext fun s => Subtype.ext <|
    funext fun t => RingHom.congr_fun (c.lift_a (hm' t)) s
  let p : G.pt (curvesConst K) := G.map j hj c.pt
  have hp : (fun t => G.map (curvesEval K t) rfl p) =ᶠ[𝓝 0] x := by
    filter_upwards [hm] with t ht
    exact (G.map_map j hj _ _ _).trans ((c.map_lift (hm' t)).trans (congrArg x ht))
  obtain ⟨v,hv⟩ := GS.hasVelocity_curve p (hp.self_of_nhds.trans h0)
  exact ⟨v,hv.congr hp⟩

lemma hasVelocity_iff : G.HasVelocity x v ↔
    x 0 = 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), c.contains (x t)) ∧
      (∀ s, HasDerivAt (fun t => c.coord s (x t)) (c.dlie hc s v) 0) := by
  constructor
  · intro h
    exact ⟨h.at_zero, h.continuousAt.tendsto.eventually
      (c.eventually_contains (by rw [h.at_zero]; exact hc)), c.hasDeriv_coord' hc h⟩
  · rintro ⟨h0,h,hd⟩
    obtain ⟨w,hw⟩ := c.exists_velocity h0 h fun s => (hd s).differentiableAt
    exact (c.dlie_ext hc fun s => (c.hasDeriv_coord' hc hw s).unique (hd s)) ▸ hw

end Sch.AffChart

lemma GS.HasVelocity.unique {x : ℝ → G.pt (.id K)} {v w : G.Lie}
    (hv : G.HasVelocity x v) (hw : G.HasVelocity x w) : v = w := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id K))
  exact c.dlie_ext hc fun s => (c.hasDeriv_coord' hc hv s).unique (c.hasDeriv_coord' hc hw s)

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
