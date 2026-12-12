module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Action

/-!
# Finite lift reduction

The projected arithmetic group has finite index since one can detect
the cosets as disjoint opens in an algebraic fiber of finite type.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

omit [Needs] [DomainLaws] in
lemma finite_image_local {U : Type} [Var U] {V : Type} (f : U → V) {A : Set U}
    (hA : ZLC A) (h : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ A → f y = f x) :
    (f '' A).Finite := by
  have aux (Z : Set U) (hZ : Comp A Z) : (f '' Z).Finite := by
    have : ConnectedSpace Z := isConnected_iff_connectedSpace.mp
      (hZ.zi.connected_of_zlc (hZ.zlc hA))
    have hf : IsLocallyConstant (fun x : Z => f x.val) :=
      (IsLocallyConstant.iff_eventually_eq _).mpr fun x =>
        (continuous_subtype_val.continuousAt.eventually (h _ (hZ.subset x.property))).mono
          fun y hy => hy (hZ.subset y.property)
    apply Set.Subsingleton.finite
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hf.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
  apply ((finite_comp A).biUnion (t := fun Z => f '' Z) aux).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨Z,hZ,hxz⟩ := exists_mem_comp hx
  exact mem_biUnion hZ ⟨x,hxz,rfl⟩

/-- Projection lifts possible above x. -/
def stamp (x : T.X) : Set S.pure.dom := {b | ∃ a, T.π a = x ∧ S.r a = b}

lemma stamp_π (a) : T.stamp (T.π a) =
    {b | ∃ g ∈ T.Γ, S.pure.act (S.p g) (S.r a) = b} := by
  ext b
  constructor
  · rintro ⟨a',e,rfl⟩
    obtain ⟨g,hg,rfl⟩ := (DomainLaws.proj_fiber ..).mp e.symm
    exact ⟨g,hg,(S.r_act (S.jac.Gamma_moves _ hg) _).symm⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨_,T.π_act hg a,S.r_act (S.jac.Gamma_moves _ hg) _⟩

lemma finite_stamp (y) : (T.stamp '' (T.R ⁻¹' {y})).Finite := by
  apply finite_image_local _ (zc_singleton.preimage T.morph).zlc
  intro x hx
  obtain ⟨a,rfl⟩ := T.π_surj x
  apply (DomainLaws.cover T.crispJ s).isOpenMap.nhds_le a
  change ∀ᶠ b in 𝓝 a, T.R (T.π b) = y → T.stamp (T.π b) = T.stamp (T.π a)
  obtain ⟨U,ho,ha,hi⟩ := (DomainLaws.cover T.crispS s).isLocalHomeomorph.isLocallyInjective (S.r a)
  filter_upwards [(S.r_hol a).continuousAt.eventually (ho.mem_nhds ha)] with b hb e
  have h : S.r b = S.r a := hi hb ha
    ((T.Rπ b).symm.trans (e.trans ((show T.R (T.π a) = y from hx).symm.trans (T.Rπ a))))
  rw [T.stamp_π,T.stamp_π,h]

lemma free_inj {g h} (hg : g ∈ T.Λ) (hh : h ∈ T.Λ)
    {y} (e : S.pure.act g y = S.pure.act h y) : g = h := by
  have hg' := S.pure.Gamma_moves _ hg
  have hh' := S.pure.Gamma_moves _ hh
  apply inv_mul_eq_one.mp
  apply DomainLaws.free T.crispS (x := y) (mul_mem (inv_mem hg) hh)
  rw [PointedDomain.act_mul (inv_mem hg') hh',← e,← PointedDomain.act_mul (inv_mem hg') hg',
    inv_mul_cancel,PointedDomain.act_one]

/-- Finitely many cosets. -/
lemma cosets : ∃ F : Set T.Λ, F.Finite ∧
    ∀ l : T.Λ, ∃ g ∈ T.Γ, ∃ m ∈ F, S.p g * l.val = m.val := by
  let b (l : T.Λ) := S.pure.act l.val S.pure.pt
  let f l := T.stamp (T.π (S.zero (b l)))
  have hf : (range f).Finite := (T.finite_stamp (T.σ S.pure.pt)).subset (by
    rintro _ ⟨l,rfl⟩
    exact ⟨T.π (S.zero (b l)),show T.R _ = _ by
      rw [T.Rπ,S.r_zero]
      exact T.σ_act l.property _,rfl⟩)
  refine ⟨_,hf.image (Function.invFun f),fun l => ?_⟩
  let m := Function.invFun f (f l)
  have hm : b m ∈ f l :=
    (show f m = f l from Function.invFun_eq ⟨_,rfl⟩).le ⟨_,rfl,S.r_zero _⟩
  simp only [f,T.stamp_π,S.r_zero] at hm
  obtain ⟨g,hg,e⟩ := hm
  exact ⟨g,hg,m,⟨_,mem_range_self l,rfl⟩,
    T.free_inj (mul_mem (T.p_mem hg) l.property) m.property
      ((PointedDomain.act_mul (S.pure.Gamma_moves _ (T.p_mem hg))
        (S.pure.Gamma_moves _ l.property) S.pure.pt).trans e)⟩

omit [Needs] in
private lemma compact_nhds {a : PointedDomain} (x : a.dom) : ∃ K ∈ 𝓝 x, IsCompact K := by
  obtain ⟨d,e,h⟩ := (DomainLaws.manifold a).exists_dim x
  obtain ⟨K,hK,sub,hc⟩ := LocallyCompactSpace.local_compact_nhds (e x) _
    (e.open_target.mem_nhds (e.map_source h))
  exact ⟨e.symm '' K,
    ((e.eventually_left_inv h).and ((e.continuousAt h).eventually hK)).mono
      (fun _ u => ⟨_,u.2,u.1⟩),
    hc.image_of_continuousOn (fun _ z => (e.symm.continuousAt (sub z)).continuousWithinAt)⟩

/-- Locally around y in Y, any x over that neighborhood has some lift
whose projection to the small domain lies in K. -/
lemma compact_lift (y : T.Y) :
    ∃ K : Set S.pure.dom, IsCompact K ∧
      ∀ᶠ z in 𝓝 y, ∀ x, T.R x = z → ∃ a, T.π a = x ∧ S.r a ∈ K := by
  obtain ⟨b,rfl⟩ := T.σ_surj y
  obtain ⟨K,hK,hc⟩ := compact_nhds b
  obtain ⟨F,hF,h⟩ := T.cosets
  refine ⟨⋃ m ∈ F, S.pure.act m.val '' K,?_,?_⟩
  · exact hF.isCompact_biUnion (fun _ _ => hc.image
      (continuous_iff_continuousAt.mpr fun _ => (DomainLaws.hol_act ..).continuousAt))
  apply (DomainLaws.cover T.crispS s).isOpenMap.nhds_le b
  rw [Filter.mem_map]
  apply mem_of_superset hK
  intro c hc x e
  obtain ⟨a,rfl⟩ := T.π_surj x
  obtain ⟨l,hl,el⟩ := (DomainLaws.proj_fiber ..).mp (e.symm.trans (T.Rπ a))
  obtain ⟨g,hg,m,hm,em⟩ := h ⟨l,hl⟩
  change S.p g * l = _ at em
  exact ⟨_,T.π_act hg a, mem_biUnion hm ⟨c,hc,by
    rw [S.r_act (S.jac.Gamma_moves _ hg),← em,
      PointedDomain.act_mul (S.pure.Gamma_moves _ (T.p_mem hg)) (S.pure.Gamma_moves _ hl),el]⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
