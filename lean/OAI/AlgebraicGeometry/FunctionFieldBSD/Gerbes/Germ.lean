module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Cover
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite

/-!
# Germs

* `p.r1 (X.v1 a)`: the étale germ of the raw function a. Equality iff
  equality of raw functions near `p.center`.
* Étale locally, germs represented by global raw functions.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Site Function Topology Filter

variable {X : Scheme.{0}} {ι : Type*}

-- Generalize the calculation in OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Hilbert90.germ_et, for lighter imports.
lemma _root_.OAI.NumberTheory.Transcendence.Site.G.global_eq_global_iff_ball
    {S : Site} {A : S.pt → Type*} (s t : ∀ q, A q) (p : S.pt) :
    G.global s p = G.global t p ↔ ∀ᶠ q in S.ball p, s q = t q := by
  constructor
  · obtain ⟨U, ⟨w⟩⟩ := S.inhabited p
    rw [G.global_eq_germ s w, G.global_eq_germ t w, G.germ_eq]
    rintro ⟨V,v,_,_,h⟩
    exact ⟨V,v,h⟩
  · rintro ⟨U,u,h⟩
    rw [G.global_eq_germ s u, G.global_eq_germ t u]
    exact G.germ_congr h

/-- Geometric points near x. -/
abbrev geomNear (x : X) : Filter X.GeomPt := comap OverPoint.center (𝓝 x)

lemma eventually_geomNear {x : X} {P : X.GeomPt → Prop} :
    (∀ᶠ q in geomNear x, P q) ↔
      ∃ U : X.Opens, x ∈ U ∧ ∀ q : X.GeomPt, q.center ∈ U → P q := by
  constructor
  · rintro ⟨_,h,h'⟩
    obtain ⟨U,hU,hU',hx⟩ := mem_nhds_iff.mp h
    exact ⟨⟨U,hU'⟩,hx,fun _ h ↦ h' (hU h)⟩
  · rintro ⟨U,hx,h⟩
    exact ⟨_,U.isOpen.mem_nhds hx,fun p ↦ h p⟩

lemma eval_v1_eq_iff (p : X.GeomPt) {a b} :
    p.r1 (X.v1 a) = p.r1 (X.v1 b) ↔
      ∀ᶠ q in geomNear p.center, q.r0 a = q.r0 b := by
  rw [eval_v1, eval_v1, G.global_eq_global_iff_ball, OverPoint.ball_eq]

lemma eval_e12_eq_iff (p : X.GeomPt) {a b} :
    p.r2 (X.e12 a) = p.r2 (X.e12 b) ↔
      ∀ᶠ q in geomNear p.center, q.r1 a = q.r1 b := by
  rw [eval_e12, eval_e12, G.global_eq_global_iff_ball, OverPoint.ball_eq]

lemma taut_gOver_germ (U : (EtSite X).Obj) {A : (EtSite X).pt → Type*}
    {B : (EtSite U.left).pt → Type*} (m : ∀ q : U.left.GeomPt, A (q.push U.hom) → B q)
    (s : (EtSite X).Fam A U) (q : U.left.GeomPt) :
    (EtSite.map U.hom).gOver (p := q) (A := A) m (G.germ s (q.taut U.hom)) =
      G.global (fun r : U.left.GeomPt ↦ m r (s _ (r.taut U.hom))) q := by
  have h : ((EtSite.map U.hom).over U).Global (fun r ↦ r.taut U.hom) :=
    OverSite.taut_global U
  rw [Geom.gOver_germ, (Sheets.global_iff_coact ..).mp h q, G.map_global]
  rfl

lemma lift_v1_germ [Finite ι] (p : X.GeomPt) (a : ι → X.R1) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (q : Y.GeomPt), Etale f ∧ q.push f = p ∧
      ∃ b : ι → Y.R0, ∀ i, q.r1 (Y.v1 (b i)) = q.r1 (f.r1 (a i)) := by
  obtain ⟨U,x,h⟩ := G.exists_common (B := fun _ ↦ (EtO X))
    Set.finite_univ (fun i ↦ p.r1 (a i))
  obtain ⟨q,hq⟩ := (OverPoint.Lift.sigmaEquiv U.hom).symm.surjective ⟨p,x⟩
  change Sigma.mk (β := fun p ↦ OverPoint.Lift p U.hom) (q.push U.hom) (q.taut U.hom) = _ at hq
  cases hq
  choose s hs using fun i ↦ h i (Set.mem_univ _)
  refine ⟨U.left,U.hom,q,U.prop,rfl,
    fun i ↦ .mk fun r ↦ r.mapO U.hom (s i _ (r.taut U.hom)), fun i ↦ ?_⟩
  rw [eval_v1, eval_r1, ← hs]
  simp only [r0_mk]
  exact (taut_gOver_germ (A := (EtO X)) (B := (EtO U.left)) U
    (fun r ↦ r.mapO U.hom) (s i) q).symm

lemma lift_e12_germ [Finite ι] (p : X.GeomPt) (a : ι → X.R2) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (q : Y.GeomPt), Etale f ∧ q.push f = p ∧
      ∃ b : ι → Y.R1, ∀ i, q.r2 (Y.e12 (b i)) = q.r2 (f.r2 (a i)) := by
  obtain ⟨U,x,h⟩ := G.exists_common (B := fun _ ↦ (G (EtO X)))
    Set.finite_univ (fun i ↦ p.r2 (a i))
  obtain ⟨q,hq⟩ := (OverPoint.Lift.sigmaEquiv U.hom).symm.surjective ⟨p,x⟩
  change Sigma.mk (β := fun p ↦ OverPoint.Lift p U.hom) (q.push U.hom) (q.taut U.hom) = _ at hq
  cases hq
  choose s hs using fun i ↦ h i (Set.mem_univ _)
  refine ⟨U.left,U.hom,q,U.prop,rfl,
    fun i ↦ .mk fun r ↦ r.mapG U.hom (s i _ (r.taut U.hom)), fun i ↦ ?_⟩
  rw [eval_e12, eval_r2, ← hs]
  rw [show ∀ z, (fun q : U.left.GeomPt ↦ q.r1 (.mk z)) = z from fun _ ↦ funext fun q ↦ r1_mk q _]
  exact (taut_gOver_germ (A := (G (EtO X))) (B := (G (EtO U.left))) U
    (fun r ↦ r.mapG U.hom) (s i) q).symm

end AlgebraicGeometry.Scheme
