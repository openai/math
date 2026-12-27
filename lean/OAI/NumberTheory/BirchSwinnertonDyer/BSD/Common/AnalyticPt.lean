module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-!
# Analytic families and affine space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

set_option autoImplicit false

namespace BSD.Common

open scoped Analytic

variable {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [NontriviallyNormedField K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
  {f : R →+* K} {a : E}

namespace Sch

variable {X Y : Sch R}

abbrev analyticModify {m : E → E} (h : m =ᶠ[𝓝 a] id) :
    analyticRing K a →+* analyticRing K a :=
  (RingHom.pi (fun t => analyticEval a (m t))).codRestrict _
    (fun g => AnalyticAt.congr g.property (h.symm.mono fun _ ht => congrArg g.val ht))

lemma analyticModify_eq {m : E → E} (h : m =ᶠ[𝓝 a] id) (g : analyticRing K a) :
    (analyticModify h g).val =ᶠ[𝓝 a] g.val :=
  h.mono fun _ ht => congrArg g.val ht

lemma analyticFamily_modify {m : E → E} (h : m =ᶠ[𝓝 a] id)
    (p : X.pt (analyticBase f a)) (t : E) :
    X.analyticFamily f a (X.map (analyticModify h) rfl p) t =
      X.analyticFamily f a p (m t) :=
  X.map_map_eq (show (analyticEval a t).comp (analyticModify h) = analyticEval a (m t) from rfl) p

lemma analyticFamily_app (u : X ⟶ Y) (p : X.pt (analyticBase f a)) (t : E) :
    Y.analyticFamily f a (u.app _ p) t = u.app f (X.analyticFamily f a p t) :=
  (u.naturality _ _ p).symm

lemma analyticRing_isUnit {g : analyticRing K a} (h : ∀ t, g.val t ≠ 0) : IsUnit g :=
  isUnit_iff_exists_inv.mpr
    ⟨⟨_, AnalyticAt.inv g.property (h a)⟩, Subtype.ext (funext fun t => mul_inv_cancel₀ (h t))⟩

omit [NormedSpace K E] in
lemma exists_modify {P : E → Prop} (h : ∀ᶠ t in 𝓝 a, P t) :
    ∃ m : E → E, m =ᶠ[𝓝 a] id ∧ ∀ t, P (m t) := by
  classical
  exact ⟨fun t => if P t then t else a,
    h.mono (fun _ ht => _root_.ite_eq_left ht), fun t => by dsimp only; split <;> [assumption; exact h.self_of_nhds]⟩

namespace NatHom

variable (u : X ⟶ Y)

lemma analyticLift_open [IsOpenImmersion u.scheme.left] (p : Y.pt (analyticBase f a))
    (h : Y.analyticFamily f a p a ∈ Set.range (u.app f)) :
    ∃ (m : E → E) (hm : m =ᶠ[𝓝 a] id),
      Y.map (g := analyticBase f a) (analyticModify hm) rfl p ∈ Set.range (u.app _) := by
  obtain ⟨g,hg,he⟩ := u.exists_unit p (analyticEval a a) rfl h
  have hn : ∀ᶠ t in 𝓝 a, g.val t ≠ 0 :=
    (AnalyticAt.continuousAt g.property).eventually_ne hg.ne_zero
  obtain ⟨m,hm,h⟩ := exists_modify hn
  exact ⟨m,hm,he (analyticModify hm) rfl (analyticRing_isUnit h)⟩

lemma analyticLift_closed [IsClosedImmersion u.scheme.left] (p : Y.pt (analyticBase f a))
    (h : ∀ᶠ t in 𝓝 a, Y.analyticFamily f a p t ∈ Set.range (u.app f)) :
    ∃ (m : E → E) (hm : m =ᶠ[𝓝 a] id),
      Y.map (g := analyticBase f a) (analyticModify hm) rfl p ∈ Set.range (u.app _) := by
  obtain ⟨m,hm,h⟩ := exists_modify h
  refine ⟨m,hm,u.range_app_joint _ (analyticEval a) (g := fun _ => f)
    (fun _ => rfl) (fun _ hz => Subtype.ext (funext hz)) (fun t => ?_)⟩
  rw [← analyticFamily, analyticFamily_modify]
  exact h t

variable {x : E → X.pt f}

lemma analytic_of_lift [Mono u.scheme.left] (p : Y.pt (analyticBase f a))
    (h : Y.analyticFamily f a p =ᶠ[𝓝 a] u.app f ∘ x)
    (hl : ∃ (m : E → E) (hm : m =ᶠ[𝓝 a] id),
      Y.map (g := analyticBase f a) (analyticModify hm) rfl p ∈ Set.range (u.app _)) :
    X.AnalyticPtAt x a := by
  obtain ⟨m,hm,q,hq⟩ := hl
  refine ⟨q,?_⟩
  filter_upwards [hm,h] with t e ht
  apply u.app_injective_of_mono f
  rw [← analyticFamily_app, hq, analyticFamily_modify, e]
  exact ht

lemma analytic_of_open [IsOpenImmersion u.scheme.left]
    (h : Y.AnalyticPtAt (u.app f ∘ x) a) : X.AnalyticPtAt x a := by
  obtain ⟨p,hp⟩ := h
  exact u.analytic_of_lift p hp (u.analyticLift_open p ⟨x a, hp.self_of_nhds.symm⟩)

lemma analytic_of_closed [IsClosedImmersion u.scheme.left]
    (h : Y.AnalyticPtAt (u.app f ∘ x) a) : X.AnalyticPtAt x a := by
  obtain ⟨p,hp⟩ := h
  exact u.analytic_of_lift p hp (u.analyticLift_closed p (hp.mono fun t ht => ⟨x t,ht.symm⟩))

lemma analyticPtAt_iff [IsImmersion u.scheme.left] :
    X.AnalyticPtAt x a ↔ Y.AnalyticPtAt (fun t => u.app f (x t)) a := by
  refine ⟨fun h => h.app u, fun h => ?_⟩
  obtain ⟨W,v,w,hv,hw,rfl⟩ := u.exists_factorization
  exact v.analytic_of_closed (w.analytic_of_open h)

end NatHom

lemma exists_eventually_lift {A B C : Type*} {x : A → C} {l : Filter A} [l.NeBot]
    {j : B → C} (h : ∀ᶠ t in l, x t ∈ Set.range j) :
    ∃ y : A → B, (fun t => j (y t)) =ᶠ[l] x := by
  obtain ⟨_,b,_⟩ := h.exists
  have : Nonempty B := ⟨b⟩
  exact ⟨_, h.mono (fun t ht => Function.invFun_eq (f := j) (b := x t) ht)⟩

namespace AffChart

variable (c : X.AffChart) {x : E → X.pt f}

lemma analyticPtAt_iff (hx : c.contains (x a)) :
    X.AnalyticPtAt x a ↔ (∀ᶠ t in 𝓝 a, c.contains (x t)) ∧
      ∀ s, AnalyticAt K (fun t => c.coord s (x t)) a := by
  by_cases h : ∀ᶠ t in 𝓝 a, c.contains (x t)
  swap
  · exact iff_of_false (fun k => h ((c.continuousAt_iff hx).mp k.continuousAt).1)
      (fun k => h k.1)
  obtain ⟨y,he⟩ := exists_eventually_lift
    (h.mono (fun _ ht => (c.contains_iff_range _).mp ht))
  have e s : (fun t => c.coord s (x t)) =ᶠ[𝓝 a] (fun t => (y t).val s) :=
    he.mono fun t ht => by dsimp only at ht ⊢; rw [← ht, coord_app]
  rw [and_iff_right h]
  have hy : (spec c.a).AnalyticPtAt y a ↔ X.AnalyticPtAt x a :=
    (c.hom.analyticPtAt_iff).trans ⟨fun k => k.congr he, fun k => k.congr he.symm⟩
  rw [← hy, analyticPtAt_spec]
  exact ⟨fun k s => (k s).congr (e s).symm, fun k s => (k s).congr (e s)⟩

end AffChart

lemma AnalyticPtAt.coord {x : E → X.pt f} (h : X.AnalyticPtAt x a)
    (c : X.AffChart) (hx : c.contains (x a)) (s : c.S) :
    AnalyticAt K (fun t => c.coord s (x t)) a :=
  ((c.analyticPtAt_iff hx).mp h).2 s

lemma analyticPtAt_prod {z : E → (X.prod Y).pt f} :
    (X.prod Y).AnalyticPtAt z a ↔
      X.AnalyticPtAt (fun t => (z t).1) a ∧ Y.AnalyticPtAt (fun t => (z t).2) a := by
  refine ⟨fun h => ⟨h.app (prodFst _ _), h.app (prodSnd _ _)⟩, ?_⟩
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  exact ⟨(p,q),(hp.and hq).mono (fun _ h => Prod.ext h.1 h.2)⟩

variable {ι : Type}

lemma analyticPtAt_pi [Finite ι] {X : ι → Sch R} {z : E → (pi X).pt f} :
    (pi X).AnalyticPtAt z a ↔ ∀ i, (X i).AnalyticPtAt (fun t => z t i) a := by
  refine ⟨fun h i => h.app (piπ X i), fun h => ?_⟩
  choose p hp using h
  exact ⟨p,(eventually_all.mpr hp).mono (fun _ ht => funext ht)⟩

lemma PtPullback.analyticPtAt_iff {P Z : Sch R} {p : P ⟶ X} {q : P ⟶ Y}
    {u : X ⟶ Z} {v : Y ⟶ Z} (h : PtPullback p q u v) {x : E → P.pt f} :
    P.AnalyticPtAt x a ↔ X.AnalyticPtAt (fun t => p.app f (x t)) a ∧
      Y.AnalyticPtAt (fun t => q.app f (x t)) a := by
  have := h.isImmersion_prodLift
  exact (prodLift p q).analyticPtAt_iff.trans analyticPtAt_prod

namespace AffineSpace

lemma analyticPtAt_iff_coord {x : E → (affineSpace R ι).pt f} :
    (affineSpace R ι).AnalyticPtAt x a ↔ ∀ i, AnalyticAt K (fun t => x t i) a := by
  constructor
  · rintro ⟨p,hp⟩ i
    exact AnalyticAt.congr (p i).property (hp.mono (fun _ ht => congrFun ht i))
  · exact fun h => ⟨fun i => ⟨_,h i⟩,.rfl⟩

lemma analyticPtAt_iff [Fintype ι] (f : R →+* K) {x : E → ι → K} :
    (affineSpace R ι).AnalyticPtAt (f := f) x a ↔ AnalyticAt K x a :=
  analyticPtAt_iff_coord.trans (analyticAt_pi_iff (f := fun i t => x t i)).symm

variable [TopologicalSpace S] [IsTopologicalRing S]

lemma pointTopology_eq (ι : Type) (g : R →+* S) :
    (affineSpace R ι).pointTopology g = (inferInstance : TopologicalSpace (ι → S)) := by
  refine le_antisymm (continuous_id_iff_le.mp ?_) (continuous_id_iff_le.mp ?_)
  · exact (continuous_iff_plotEval (X := affineSpace R ι)
      (f := g) (B := ι → S) (fun x => x)).mpr
      (fun {_} _ x => continuous_pi (fun i => (x i).continuous))
  · exact continuous_plotEval (X := affineSpace R ι) (f := g)
      (fun i => ⟨_,continuous_apply i⟩)

@[instance_reducible]
def homeo (ι : Type) (g : R →+* S) : (affineSpace R ι).pt g ≃ₜ (ι → S) where
  toEquiv := .refl _
  continuous_toFun := continuous_id_iff_le.mpr (pointTopology_eq _ _).le
  continuous_invFun := continuous_id_iff_le.mpr (pointTopology_eq _ _).ge

end AffineSpace

open MvPolynomial

lemma analyticAt_eval₂ {x : E → ι → K} (hx : ∀ i, AnalyticAt K (fun t => x t i) a)
    (f : R →+* K) (p : MvPolynomial ι R) :
    AnalyticAt K (fun t => eval₂Hom f (x t) p) a := by
  induction p using MvPolynomial.induction_on with
  | C => simp; exact analyticAt_const
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ i h => simp; exact h.mul (hx i)

lemma Generates.analyticPtAt_iff {g : R →+* S} {v : ι → S} (hv : Generates g v)
    {x : E → (spec g).pt f} :
    (spec g).AnalyticPtAt x a ↔ ∀ i, AnalyticAt K (fun t => evalCoords v (x t) i) a := by
  rw [analyticPtAt_spec]
  refine ⟨fun h i => h _, fun h s => ?_⟩
  obtain ⟨p,rfl⟩ := hv s
  simp_rw [← eval_evalCoords]
  exact analyticAt_eval₂ h f p

lemma AnalyticPtAt.eventually_spec [CompleteSpace K] {g : R →+* S} {x : E → (spec g).pt f}
    (h : (spec g).AnalyticPtAt x a) (hg : g.FiniteType) :
    ∀ᶠ b in 𝓝 a, (spec g).AnalyticPtAt x b := by
  obtain ⟨n,v,hv⟩ := exists_generates hg
  simp_rw [hv.analyticPtAt_iff] at h ⊢
  exact eventually_all.mpr (fun i => (isOpen_analyticAt _ _).mem_nhds (h i))

lemma AnalyticPtAt.eventually [CompleteSpace K] [LocallyOfFiniteType X.scheme.hom]
    {x : E → X.pt f} (h : X.AnalyticPtAt x a) :
    ∀ᶠ b in 𝓝 a, X.AnalyticPtAt x b := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains (x a)
  obtain ⟨y,he⟩ := exists_eventually_lift
    (((c.analyticPtAt_iff hc).mp h).1.mono (fun _ ht => (c.contains_iff_range _).mp ht))
  have hy : (spec c.a).AnalyticPtAt y a := c.hom.analytic_of_open (h.congr he.symm)
  filter_upwards [hy.eventually_spec c.finiteType, eventually_eventually_nhds.mpr he]
  exact fun b hb h' => (hb.app c.hom).congr h'

end Sch

namespace GS

lemma Ga.analyticPtAt_iff (f : R →+* K) {x : E → K} :
    (Ga R).AnalyticPtAt (f := f) x a ↔ AnalyticAt K x a := by
  constructor
  · rintro ⟨p,hp⟩
    exact AnalyticAt.congr p.property hp
  · exact fun h => ⟨⟨x,h⟩,.rfl⟩

lemma Gm.analyticPtAt_iff {x : E → (Gm R).pt f} :
    (Gm R).AnalyticPtAt x a ↔ AnalyticAt K (fun t => (x t).toMul.val) a := by
  constructor
  · rintro ⟨p,hp⟩
    exact AnalyticAt.congr p.toMul.val.property
      (hp.mono (fun t ht => congrArg (fun z => z.toMul.val) ht))
  · intro h
    let g : Sch.analyticRing K a := ⟨_,h⟩
    exact ⟨Additive.ofMul (Sch.analyticRing_isUnit (g := g) (fun _ => Units.ne_zero _)).unit,
      Eventually.of_forall (fun _ => Additive.toMul.injective (Units.ext rfl))⟩

variable {G H : GS R}

lemma analyticPtAt_prod {z : E → (G.prod H).pt f} :
    (G.prod H).AnalyticPtAt z a ↔
      G.AnalyticPtAt (fun t => (z t).1) a ∧ H.AnalyticPtAt (fun t => (z t).2) a :=
  Sch.analyticPtAt_prod (X := G.space) (Y := H.space)

lemma analyticPtAt_pi {ι : Type} [Finite ι] {G : ι → GS R} {z : E → (pi G).pt f} :
    (pi G).AnalyticPtAt z a ↔ ∀ i, (G i).AnalyticPtAt (fun t => z t i) a :=
  Sch.analyticPtAt_pi (X := fun i => (G i).space)

variable {x : E → G.pt f}

lemma NatHom.analyticPtAt_iff (u : G ⟶ H) [h : IsImmersion u.scheme.left] :
    G.AnalyticPtAt x a ↔ H.AnalyticPtAt (fun t => u.app f (x t)) a := by
  have : IsImmersion u.space.scheme.left := h
  exact u.space.analyticPtAt_iff

lemma AnalyticPtAt.eventually [CompleteSpace K] [G.LocallyFiniteType]
    (h : G.AnalyticPtAt x a) :
    ∀ᶠ b in 𝓝 a, G.AnalyticPtAt x b := by
  have : LocallyOfFiniteType G.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType G.scheme.hom)
  exact Sch.AnalyticPtAt.eventually h

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
