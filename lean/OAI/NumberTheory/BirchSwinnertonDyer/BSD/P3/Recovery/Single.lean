module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.HorizonAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eventual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative

/-!
# Compact degree one after enlarging; Laurent degree zero
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}

/-! ## Passing to larger sets of places -/

section

open Filter Stable

lemma sees_big (F : Level) :
    ∀ᶠ S in atTop, Sees (.glob S) F := by
  filter_upwards [GalS.eventually_factor_hom (K:=ℚ)
    (H:=F.G) ⟨F.res,F.continuous_res⟩] with S ⟨a,e⟩
  refine ⟨fun t => (isOpen_discrete t).preimage F.continuous_res, fun {x y} h => ?_⟩
  exact (congrArg (· x) e.symm).trans
    ((congrArg a (Node.Agree.glob_iff.mp h)).trans (congrArg (· y) e))

lemma reach_big (R : ℝ) :
    ∀ᶠ S in atTop, R ≤ Node.reach S :=
  let ⟨_,_,h⟩ := Node.exists_reach ∅ R
  eventually_atTop.mpr ⟨_,fun _ s => h.trans (Node.reach_mono s)⟩

lemma Through.inflate (h : Through M F) {T} (s : S ⊆ T) :
    Through (inflateRep s M) F := h

lemma short_big (w : Window) :
    ∀ᶠ T in atTop, Short (.glob T) w := by
  obtain ⟨R,h⟩ := w.support_bound
  filter_upwards [reach_big (2*R+1)] with _ e
  exact Near.span h ((lt_add_one _).trans_le e)

lemma place_big (v : Place ℚ) : ∀ᶠ T : Horizon in atTop, v ∈ Splaces ℚ T := by
  cases v with
  | finite p =>
    filter_upwards [eventually_ge_atTop ({p.p} : Horizon)] with _ h
    exact h (Finset.mem_singleton_self _)
  | infinite _ => exact Eventually.of_forall fun _ => trivial

lemma repertoire_big (B : Block C) (size : 4 ≤ B.J.card)
    (M : FRep (GalS ℚ S)) :
    ∀ᶠ T in atTop, ∀ s : S ⊆ T, ∃ F L, Repertoire B (inflateRep s M) F L := by
  obtain ⟨F,h⟩ := through_exists M
  obtain ⟨L,_,t⟩ := exists_tone F
  filter_upwards [sees_big F,reach_big L] with _ see le s
  exact ⟨F,L,size,see,h.inflate s,le,t C⟩

lemma compact_one_big (D : Sheet C) (B : Block C) (size : 4 ≤ B.J.card)
    (M : FRep (GalS ℚ S)) :
    ∀ᶠ T in atTop, ∀ s : S ⊆ T,
      Epi ((rational T).alpha D B.J (inflateRep s M) 1) := by
  filter_upwards [repertoire_big B size M] with _ h s
  obtain ⟨_,_,r⟩ := h s
  exact r.epi_compact_one D

end

/-! ## Laurent comparison in degree zero -/

section

private lemma plays_eq {z x : El ((Host D B.J M).X 0)}
    (e : ap ((quot D B.J M).f 0) z = ap ((quot D B.J M).f 0) x)
    (v₀ : PlacesOf S)
    (az : ∀ i, spot (cell F v₀ 1) (ray (B:=B) v₀ i z) = 0)
    (ax : view v₀ x = 0) : z = x := by
  rw [← sub_eq_zero, ← map_sub, exact_el ((packSES _ _ _).f 0)] at e
  obtain ⟨u,eu⟩ := e
  have : u = 0 := by
    refine (QG S M).vert_ext (B:=B) fun i => ?_
    rw [map_zero]
    apply spot_mero (cell F v₀ 1)
    rw [← ray_loc v₀ i, eu, map_sub,map_sub,az]
    rw [ray,LinearMap.comp_apply,ax,map_zero,map_zero,sub_self]
  rw [← sub_eq_zero, ← eu, this,map_zero]

private lemma closed (y : El ((Orchestra D M).X 0))
    (hy : Solves (wq D M) 0 (ap ((wq D M).f 0) y))
    (v₀ : PlacesOf S) (z : recv v₀ y = 0) :
    IsCycle (Orchestra D M) 0 y := by
  obtain ⟨r,k⟩ := (solves_local (padSES _ _)).mp hy
  rw [zero_add] at k
  rw [isCycle_iff _ 0 1 (by simp),← k]
  have := arLocAt_mono M v₀
  have : r = 0 := by
    apply injective_ap ((atRoom D M v₀).f 1)
    rw [← recv_wLoc v₀,k,recv_d,z,map_zero,map_zero]
  rw [this,map_zero]

lemma Repertoire.play_single {L : ℝ}
    (rep : Repertoire B M F L) {v v₀ : PlacesOf S} (ne : v ≠ v₀)
    {x} (hx : IsCycle (Laur D B.J M v) 0 x) :
    ∃ y, IsCycle (RoomW D M v) 0 y ∧ ap ((sing D B.J M v).f 0) y = x := by
  let x₁ := ap (((Seats D B.J M).ι v).f 0) x
  have zero : view v₀ x₁ = 0 := pickup_ne _ ne _
  obtain ⟨y,hy⟩ := rep.joint_zero v₀ ((hx.map ((Seats D B.J M).ι v)).map (quot ..))
  have e := plays_eq hy.played v₀ hy.zero zero
  have cy : IsCycle _ _ y := by
    apply closed y hy.solves v₀
    apply vertex_zero (B:=B) (hy.heard v₀)
    rw [← view_plays,e]
    exact zero
  refine ⟨recv v y,cy.map ((row D M).π v),?_⟩
  rw [← view_plays,e]
  exact pickup_ι ..

open Filter

lemma single_play (size : 4 ≤ B.J.card) (v : Place ℚ) :
    ∀ x, IsCycle (Laur D B.J M v) 0 x →
    ∃ y, IsCycle (RoomW D M v) 0 y ∧ ap ((sing D B.J M v).f 0) y = x := by
  obtain ⟨w,ne⟩ := exists_ne v
  obtain ⟨T,s,hv,hw,k⟩ := ((eventually_ge_atTop S).and ((place_big v).and
    ((place_big w).and (repertoire_big B size M)))).exists
  obtain ⟨_,_,r⟩ := k s
  let P (X : Station (.laur v)) :=
    ∀ x, IsCycle (X.complex D B.J) 0 x →
      ∃ y, IsCycle _ 0 y ∧ ap ((X.eval D B.J).f 0) y = x
  change P ((rational S).L M v)
  rw [← rational.enlarge_L s]
  exact fun _ hx => r.play_single (v:=⟨v,hv⟩) (v₀:=⟨w,hw⟩)
    (fun e => ne (congrArg Subtype.val e.symm)) hx

lemma laurent_zero (D : Sheet C) (B : Block C) (size : 4 ≤ B.J.card)
    (M : FRep (GalS ℚ S)) (v : Place ℚ) :
    IsIso ((rational S).laurentAlpha D B.J M v 0) := by
  rw [Atlas.isIso_laurentAlpha_iff,isIso_iff_mono_and_epi,
    mono_homologyMap_iff,epi_homologyMap_iff]
  constructor
  · intro x hx k
    have h := vertex_zero (B:=B) (heard_room hx)
      (no_boundary (Station.isZero_neg _ _ _ (by decide)) k)
    rw [h]; exact isClass_zero ..
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := single_play size v x hx
    refine ⟨y,hy,?_⟩
    rw [sub_self]; exact isClass_zero ..

lemma local_deep (size : 4 ≤ B.J.card) {v : Place ℚ} {x}
    (hx : IsCycle (Laur D B.J M v) 0 x) (i : B.J) :
    Deep 0 ((QL S M v).vert i x) := by
  obtain ⟨y,hy,rfl⟩ := single_play size v x hx
  exact vertex_deep (heard_room hy) i

private lemma into {U : Type*} [Category* U] [Abelian U] {X Y Z : U}
    (f : X ⟶ Z) (g : Y ⟶ Z) [Mono g] (h : ∀ x, ∃ y, ap g y = ap f x) :
    ∃ i, i ≫ g = f := by
  have e : f ≫ cokernel.π g = 0 := by
    apply ap_ext; intro x
    obtain ⟨y,r⟩ := h x
    rw [ap_comp,← r,← ap_comp,cokernel.condition,ap_zero,ap_zero]
  exact ⟨_, (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel g)).fac (KernelFork.ofι f e) .zero⟩

lemma local_regular (B : Block C) (size : 4 ≤ B.J.card)
    (D : Sheet C) (M : FRep (GalS ℚ S)) (v : Place ℚ)
    (i : B.J) :
    ∃ f, f ≫ Pro.const.map ((band D (B.vertex (n:=.laur v) i) M.ab).jetι 0) =
      ((QL S M v).K D B).iCycles 0 ≫ (QL S M v).tooth D i := by
  refine into _ _ fun x => ?_
  rw [ap_comp]
  exact Wide.Band.dark_iff.mp (local_deep size (isCycle_iCycles _ 0 x) i)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
