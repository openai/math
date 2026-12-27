module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Chev.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Invariant place and stabilizer

On a nonproper group, an escaping valued point gives an invariant place
of the function field to itself. Its residue is algebraically smaller;
we get an infinite closed subgroup fixing it pointwise.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter

namespace BSD.Common.Chev

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable [IsAlgClosed k]

theorem universal_of_places (X : Sch k) [QuasiCompact X.scheme.hom]
    (surj : ∀ (L : Type) [Field L] [Algebra k L] (p : Pl k L k),
      Function.Surjective (X.mapPts p.ball.val)) :
    UniversallyClosed X.scheme.hom := by
  -- Valuative square to points as in OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties.
  refine .of_valuativeCriterion _ (fun D ↦ ?_)
  let a := spPreimage D.i₂
  have ea : spMap a = D.i₂ := spMap_spPreimage _
  let i := algebraMap D.R D.K
  let := (i.comp a).toAlgebra
  have e : D.i₁ ≫ X.scheme.hom = spMap (i.comp a) := by
    rw [spMap_comp, ea]
    exact D.commSq.w
  obtain ⟨x,hx⟩ := X.exists_probe_of_over _ e
  suffices ∃ z : X.pt a, X.map i (g := i.comp a) rfl z = x by
    obtain ⟨z,rfl⟩ := this
    exact ⟨⟨⟨X.probe z, (X.probe_map ..).symm.trans hx, (X.probe_over z).trans ea⟩⟩⟩
  let V : ValuationSubring D.K := ⟨i.range, ValuationRing.isInteger_or_isInteger D.R⟩
  obtain ⟨p,le⟩ := Pl.refine_vr (k := k) V (fun c ↦ ⟨a c,rfl⟩)
  have inj : Function.Injective i := IsFractionRing.injective D.R D.K
  choose j hj using show ∀ u : p.ball, ∃ r, i r = u from fun u ↦ le u.2
  let g : p.ball →+* D.R := {
    toFun := j
    map_zero' := inj (by rw [hj,map_zero]; rfl)
    map_one' := inj (by rw [hj,map_one]; rfl)
    map_add' _ _ := inj (by rw [hj,map_add,hj,hj]; rfl)
    map_mul' _ _ := inj (by rw [hj,map_mul,hj,hj]; rfl) }
  have hg : g.comp (algebraMap k _) = a := RingHom.ext fun c ↦ inj (hj _)
  obtain ⟨y,hy⟩ := surj _ p x
  refine ⟨X.map _ hg y, ?_⟩
  rw [X.map_map]
  exact (X.map_congr (show i.comp g = p.ball.val.toRingHom from RingHom.ext hj) y).trans hy

variable {G : GS k} [AlgebraicGeometry.IsIntegral G.space.scheme.left]

omit [IsAlgClosed k] in
/-- Translation-invariant place of the function field, equivariant as a relation. -/
def Invariant (p : Pl k (F G) (F G)) : Prop :=
  ∀ (h : G.pts k) {f r}, p.rel f r → p.rel (τ h f) (τ h r)

variable [G.FiniteType]

variable (p : Pl k L k) (x : G.pts L)

lemma escape_tests : Tests (X := G.space) (a := algebraMap k L) (gen G.space) (translatePoints x) :=
  translatePoints_tests x

/-- Push the place forward using translations of x, taking residues
as rational functions of the translation parameter. -/
def translatePlace : Pl k (F G) (F G) where
  rel f r := ∀ᶠ (a : G.space.pts k) in gen G.space, p.rel
    (ev (a := algebraMap k L) f (translatePoints x a)) (ev r a)
  const c := Eventually.of_forall fun a ↦ by
    rw [ev_const, ev_const]
    exact p.const _
  add := by
    intro f g r s h k
    filter_upwards [h,k,(escape_tests x).add f g,(tests _).add r s] with _ a b e d
    rw [e,d]; exact p.add a b
  mul := by
    intro f g r s h k
    filter_upwards [h,k,(escape_tests x).mul f g,(tests _).mul r s] with _ a b e d
    rw [e,d]; exact p.mul a b
  unique := by
    intro f r s h k
    exact (tests _).sep ((h.and k).mono fun _ a ↦ p.unique a.1 a.2)
  total f := by
    obtain ⟨c,e,h⟩ := (lead_translatePoints p x f).scalar
    rcases le_or_gt c 1 with le | gt
    · exact .inl (h le)
    right
    filter_upwards [e,(escape_tests x).inv f] with a b d
    rw [d,ev_zero]
    exact (p.total _).resolve_left (fun h ↦ gt.not_ge (b ▸ p.le_iff.mpr h))

lemma translatePlace_rel {f r : F G} : (translatePlace p x).rel f r ↔
    ∀ᶠ a in genG G, p.rel (evG f (translatePoints x a)) (evG r a) := Iff.rfl

lemma translatePlace_invariant : Invariant (translatePlace p x) := by
  intro h f r
  rw [translatePlace_rel,translatePlace_rel]
  intro e
  have E : ∀ᶠ a in genG G, evG (τ h f) (translatePoints x a) =
      evG f ((translatePoints x a) + G.extend k L h) :=
    (translatePoints_tests x).ffMap (G.translate h) f
  filter_upwards [(tendsto_add h).eventually e, ev_τ h r, E] with a ea er ef
  rw [er,ef,translatePoints,add_assoc, ← map_add]
  exact ea

lemma extend_of_trivial (h : ∀ f, f ∈ (translatePlace p x).ball) :
    ∃ z : G.pts p.ball, G.mapPts p.ball.val z = x := by
  obtain ⟨c,_⟩ := G.space.exists_affChart_nontrivial
  let := c.a.toAlgebra
  have : Algebra.FiniteType k c.S := c.finiteType
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := c.S)
  have he : ∀ᶠ a in genG G, ∀ t ∈ s, evG (c.toFF t) (translatePoints x a) ∈ p.ball := by
    refine (eventually_all_finset _).mpr (fun t _ ↦ ?_)
    obtain ⟨_,hr⟩ := h (c.toFF t)
    exact ((translatePlace_rel _ _).mp hr).mono fun _ e ↦ ⟨_,e⟩
  obtain ⟨a,ha,hc⟩ := (he.and ((translatePoints_tests x).coord c)).exists
  let i : c.S →ₐ[k] L := ⟨_, DFunLike.congr_fun (c.lift_a hc)⟩
  have hsub : (⊤ : Subalgebra k c.S) ≤ p.ball.comap i := by
    rw [← hs]
    refine Algebra.adjoin_le (fun t ht ↦ ?_)
    have e := ha t ht
    rw [evG,ev_coord _ _ hc,Sch.AffChart.coord,_root_.dite_eq_left hc] at e
    exact e
  let j := i.codRestrict p.ball (fun t ↦ hsub (Algebra.mem_top ..))
  refine ⟨G.mapPts j c.pt - G.extend k p.ball a, ?_⟩
  have e : G.mapPts (p.ball.val.comp j) c.pt = translatePoints x a := c.map_lift hc
  rw [map_sub,G.mapPts_mapPts,e,G.mapPts_extend,translatePoints,add_sub_cancel_right]

theorem exists_invariant (nonproper : ¬ IsProper G.scheme.hom) :
    ∃ p : Pl k (F G) (F G), Invariant p ∧ ∃ f, f ∉ p.ball := by
  by_contra! h
  have uc : UniversallyClosed G.scheme.hom := universal_of_places G.space
    (fun L _ _ p x ↦ extend_of_trivial p x (h _ (translatePlace_invariant p x)))
  have := G.separated_field
  exact nonproper ⟨⟩

/-! ## Stabilizer of the residue field -/

variable (q : Pl k (F G) (F G))

/-- Pointwise fixedness of the residue field. -/
def Fixes (h : G.pts k) : Prop := ∀ r ∈ q.image, τ h r = r

omit [IsAlgClosed k] [G.FiniteType] in
lemma Fixes.sub {x y : G.pts k} (hx : Fixes q x) (hy : Fixes q y) : Fixes q (x - y) := by
  intro r hr
  calc
    _ = τ (x - y) (τ y r) := by rw [hy r hr]
    _ = r := by rw [← τ_add, sub_add_cancel, hx r hr]

/-- Indexing the closed tests. -/
structure Test where
  P : Patch G.space
  r : F G
  hr : r ∈ q.image
  rat : P.At G.space.eta r
  z : G.pts k
  c : k
  reg : P.At (a := algebraMap k k) z c

def bad (i : Test q) : G.space.OpenSub :=
  ((i.P.pull (G.translate i.z)).sub (Patch.const _ i.c)).unitDom

def locus : Set G.scheme.left := ⋂ i : Test q, ((bad q i).opens : Set G.scheme.left)ᶜ

omit [Algebra k L] [IsAlgClosed k] in
lemma Patch.diff_unitDom {X : Sch k} (P Q : Patch X) {a : k →+* L} (x : X.pt a) :
    (P.sub Q).unitDom.contains x ↔ ∃ u v, P.At x u ∧ Q.At x v ∧ u ≠ v := by
  rw [unitDom_contains]
  constructor
  · rintro ⟨_,⟨h,rfl⟩,hu⟩
    obtain ⟨h₁,h₂⟩ := (Sch.OpenSub.contains_inf ..).mp h
    exact ⟨_,_,P.atPt_at h₁,Q.atPt_at h₂, sub_ne_zero.mp hu.ne_zero⟩
  · rintro ⟨_,_,h,k,n⟩
    exact ⟨_,h.sub k,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr n)⟩

omit [IsAlgClosed k] [G.FiniteType] in
lemma mem_locus (h : G.pts L) :
    G.space.support (f := algebraMap k L) h ∈ locus q ↔
      ∀ (i : Test q) (s : L),
        i.P.At (a := algebraMap k L) (h + G.extend k L i.z) s → s = algebraMap k L i.c := by
  rw [locus,Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  change G.space.support _ ∉ (bad q i).opens ↔ _
  rw [← Sch.OpenSub.contains_local,bad,Patch.diff_unitDom]
  constructor
  · exact fun e s hs ↦ of_not_not fun ne ↦ e ⟨_,_,hs,Patch.const_at _ _,ne⟩
  · rintro e ⟨s,t,hs,ht,n⟩
    exact n ((e s hs).trans ((Patch.const_at _ _).unique ht))

lemma rational_locus (h : G.pts k) :
    G.space.support (f := algebraMap k k) h ∈ locus q ↔ Fixes q h := by
  rw [mem_locus]
  have eq (a : G.pts k) :
      h + G.extend k k a = (G.translate h).app _ a := by
    rw [translate_app,G.extend_self,add_comm]
  simp only [eq]
  constructor
  · intro e r hr
    obtain ⟨P,hP⟩ := exists_patch r
    apply (tests G.space).sep
    filter_upwards [(tests _).atPatch hP, (tests _).atPatch (hP.pull_eta (G.translate h))]
      with z hz hz'
    exact e ⟨P,r,hr,hP,z,_,hz⟩ _ hz'
  · intro fix i s hs
    have a : ev (τ h i.r) (a := algebraMap k k) i.z = s :=
      ev_eq (i.rat.pull_eta (G.translate h)) hs
    rw [fix _ i.hr] at a
    exact a.symm.trans (ev_eq i.rat i.reg)

omit [IsAlgClosed k] [G.FiniteType] in
lemma image_translate (hq : Invariant q) (t : G.pts k) {r} (hr : r ∈ q.image) :
    τ t r ∈ q.image := by
  obtain ⟨_,h⟩ := hr
  exact ⟨_,hq t h⟩

lemma generic_locus (hq : Invariant q) (a b : F G →ₐ[k] L)
    (e : ∀ r ∈ q.image, a r = b r) :
    G.space.support (f := algebraMap k L) (show G.pts L from
      G.mapPts b (eta G) - G.mapPts a (eta G)) ∈ locus q := by
  let x := G.mapPts a (eta G)
  let y := G.mapPts b (eta G)
  change G.space.support (f := algebraMap k L) (show G.pts L from y - x) ∈ _
  rw [mem_locus]
  intro i s hs
  by_contra n
  -- An open set where values differ.
  let U := ((i.P.move y).sub (i.P.move x)).unitDom
  let z := -x + G.extend k L i.z
  have hz : U.contains (a := algebraMap L L) z := by
    have h₁ : (i.P.move y).At (a := algebraMap L L) z s := by
      rw [Patch.move_at, show y + z = y - x + G.extend k L i.z from
        by rw [sub_eq_add_neg, add_assoc]]
      exact hs
    have h₂ : (i.P.move x).At (a := algebraMap L L) z (algebraMap k L i.c) := by
      rw [Patch.move_at, show x + z = G.extend k L i.z by simp [z]]
      exact i.reg.map _ _
    exact (Patch.diff_unitDom ..).mpr ⟨_,_,h₁,h₂,n⟩
  obtain ⟨t, ht⟩ := (density U hz).exists
  change G.pts k at t
  obtain ⟨u,v,hu,hv,ne⟩ := (Patch.diff_unitDom ..).mp ht
  have H (j : F G →ₐ[k] L) :
      (i.P.move (G.mapPts j (eta G))).At (a := algebraMap L L) (G.extend k L t) (j (τ t i.r)) := by
    rw [Patch.move_at, ← eta_comp_τ]
    exact i.rat.eta_map (j.comp (τ t))
  apply ne
  rw [hu.unique (H b), hv.unique (H a), e _ (image_translate q hq t i.hr)]

theorem exists_stabilizer (hq : Invariant q) (miss : ∃ f, f ∉ q.ball) :
    ∃ (H : GS k) (i : H ⟶ G), H.IsSmooth ∧ IsClosedImmersion i.scheme.left ∧
      Infinite (H.pts k) ∧ ∀ h : H.pts k, Fixes q (i.onPts k h) := by
  obtain ⟨H,i,_,_,range⟩ := G.exists_subgroup_ac (locus q)
    (isClosed_iInter (fun i ↦ (bad q i).opens.isOpen.isClosed_compl))
    ((rational_locus q _).mpr (fun _ _ ↦ τ_zero _))
    (fun x y hx hy ↦ (rational_locus q _).mpr
      (Fixes.sub q ((rational_locus q _).mp hx) ((rational_locus q _).mp hy)))
  have := GS.FiniteType.of_closed i
  have : IsClosedImmersion i.space.scheme.left :=
    inferInstanceAs (IsClosedImmersion i.scheme.left)
  refine ⟨H,i,inferInstance,inferInstance,?_,?_⟩
  case refine_2 =>
    intro h
    rw [← rational_locus, ← range]
    exact (Sch.range_app_field i.space _).mp ⟨h,rfl⟩
  have fin : Algebra.trdeg k G.space.ff < Cardinal.aleph0 := by
    rw [G.space.dim_eq_trdeg.2]; simp
  obtain ⟨Ω, _, _, a,b,e,f,hf⟩ := q.pair fin miss
  let d := G.mapPts b (eta G) - G.mapPts a (eta G)
  have hd : G.space.support (f := algebraMap k Ω) d ∈ locus q := generic_locus q hq a b e
  obtain ⟨x,hx⟩ := (Sch.range_app_field i.space _).mpr (range.symm ▸ hd)
  refine ⟨fun fin ↦ ?_⟩
  obtain ⟨y,rfl⟩ := (H.space.map_bijective_finite_ac fin (algebraMap k Ω)).2 x
  let h := i.onPts k y
  rw [i.space.naturality] at hx
  change G.extend k Ω h = d at hx
  have eb : b = a.comp (τ h) := by
    apply eta_inj
    rw [eta_comp_τ, hx]
    simp [d]
  exact hf (τ h f) (DFunLike.congr_fun eb f)

end BSD.Common.Chev

end OAI.NumberTheory.BirchSwinnertonDyer
