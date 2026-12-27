module
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles
public import OAI.NumberTheory.BirchSwinnertonDyer.System
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Index

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Topology Topology Function TopologicalSpace _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient BSD.Plate

variable {X Y E D A : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace A]
  {p : E → X} {q : D → Y} {x y : X}

namespace IsCoveringMap
open _root_.IsCoveringMap

variable (hp : IsCoveringMap p)

def pathSys : PathSys (fun x ↦ (p ⁻¹' {x} : Set E)) where
  along := hp.monodromy
  along_refl := congrFun hp.monodromy_refl
  along_trans := hp.monodromy_trans_apply

theorem pathSys_along (γ : PathQ x y) (u) :
    hp.pathSys.along γ u = hp.monodromy γ u := rfl

theorem pathSys_monodromy (x : X) :
    hp.pathSys.monodromy x = hp.monodromyPerm x :=
  MonoidHom.ext fun _ ↦ Equiv.ext fun _ ↦ rfl

/-- Endpoint criterion. -/
theorem monodromy_eq_iff (γ : PathQ x y) (u : p ⁻¹' {x}) (v : p ⁻¹' {y}) :
    hp.monodromy γ u = v ↔ ∃ Γ : PathQ (u:E) (v:E), Γ.push hp.continuous = γ.cast u.2 v.2 :=
  ⟨by rintro rfl; exact ⟨_, hp.map_liftPathQuotient γ u⟩,
   fun ⟨Γ,h⟩ ↦ hp.monodromy_eq_of_map_eq Γ h⟩

/-- Stabilizer = image on fundamental groups. -/
theorem monodromy_eq_self_iff (γ : FundamentalGroup X x) (u : p ⁻¹' {x}) :
    hp.monodromy γ u = u ↔
    γ ∈ (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ (show p u = x from u.2)).range := by
  rcases u with ⟨u,h⟩
  change p u = x at h
  subst x
  rw [hp.monodromy_eq_iff]
  apply exists_congr
  intro Γ
  rw [FundamentalGroup.mapOfEq_apply, cast_rfl_rfl, cast_rfl_rfl]
  rfl

theorem joined_iff (u : p ⁻¹' {x}) (v : p ⁻¹' {y}) :
    Joined (u:E) (v:E) ↔ ∃ γ : PathQ x y, hp.monodromy γ u = v := by
  refine ⟨?_, ?_⟩
  · rcases u with ⟨u,h⟩; rcases v with ⟨v,k⟩
    change p u = x at h; change p v = y at k
    subst x y
    rintro ⟨Γ⟩
    exact ⟨_,hp.monodromy_map (.mk Γ)⟩
  · rintro ⟨γ,rfl⟩
    exact PathQ.joined (hp.liftPathQuotient γ u)

include hp
theorem surjective_of_pathConnected [PathConnectedSpace X] [Nonempty E] :
    Surjective p := by
  obtain ⟨u⟩ : Nonempty E := inferInstance
  intro x
  exact ⟨_, (hp.monodromy (PathQ.some (p u) x) ⟨u,rfl⟩).2⟩

theorem pathConnectedSpace_iff [PathConnectedSpace X] (u : p ⁻¹' {x}) :
    PathConnectedSpace E ↔ ∀ v, ∃ γ : PathQ x x, hp.monodromy γ u = v := by
  refine ⟨fun _ v ↦ (hp.joined_iff ..).mp (PathConnectedSpace.joined ..), fun h ↦ ?_⟩
  have H (e : E) : Joined (u:E) e := by
    let γ := PathQ.some (p e) x
    let v := hp.monodromy γ ⟨e,rfl⟩
    exact ((hp.joined_iff ..).mpr (h v)).trans
      ((hp.joined_iff (x := p e) ⟨e,rfl⟩ v).mpr ⟨γ,rfl⟩).symm
  exact ⟨⟨u⟩,fun a b ↦ (H a).symm.trans (H b)⟩

theorem taut_flat :
    (hp.pathSys.comap hp.continuous).Flat (fun u ↦ ⟨u,rfl⟩) :=
  fun _ _ γ ↦ hp.monodromy_map γ


section Lifts
variable {f : A → X} {g : A → E}

theorem flat_lift (hf : Continuous f) (hg : Continuous g) (h : ∀ a, p (g a) = f a) :
    (hp.pathSys.comap hf).Flat (fun a ↦ ⟨g a,h a⟩) := by
  have : p ∘ g = f := funext h
  subst f
  rw [PathSys.comap_comp hp.pathSys hp.continuous hg]
  exact hp.taut_flat.comap hg

theorem flat_of_continuous {hf : Continuous f} {s : ∀ a, p ⁻¹' {f a}}
    (hs : Continuous (fun a ↦ (s a : E))) : (hp.pathSys.comap hf).Flat s :=
  hp.flat_lift hf hs (fun a ↦ (s a).2)

variable [LocallyPathConnectedSpace A]

theorem exists_lift_iff [PathConnectedSpace A] (hf : Continuous f) (a : A)
    (u : p ⁻¹' {f a}) :
    (∃ g, Continuous g ∧ p ∘ g = f ∧ g a = u) ↔ (hp.pathSys.comap hf).Fixed u := by
  constructor
  · rintro ⟨g,hg,rfl,ha⟩
    rw [← show (⟨g a,rfl⟩ : p ⁻¹' {(p ∘ g) a}) = u from Subtype.ext ha]
    exact (hp.flat_lift hf hg (fun _ ↦ rfl)).fixed a
  · intro h
    obtain ⟨g,ha,hg⟩ := (hp.existsUnique_continuousMap_lifts_of_range_le
      (f := ⟨f,hf⟩) (a₀ := a) (e₀ := u) u.2 (by
        rintro _ ⟨γ,rfl⟩
        exact (hp.monodromy_eq_self_iff _ u).mp (h γ))).exists
    exact ⟨g,g.continuous,hg,ha⟩

private theorem cont_aux [PathConnectedSpace A] {hf : Continuous f} {s}
    (hs : (hp.pathSys.comap hf).Flat s) :
    Continuous (fun a ↦ (s a : E)) := by
  obtain ⟨a⟩ : Nonempty A := inferInstance
  obtain ⟨g,hg,rfl,ha⟩ := (hp.exists_lift_iff hf a (s a)).mpr (hs.fixed a)
  rw [← (hp.flat_lift hf hg (fun _ ↦ rfl)).ext hs (x := a) (Subtype.ext ha)]
  exact hg

theorem continuous_of_flat {hf : Continuous f} {s}
    (hs : (hp.pathSys.comap hf).Flat s) :
    Continuous (fun a ↦ (s a : E)) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply ContinuousOn.continuousAt _ ((IsOpen.pathComponent a).mem_nhds (mem_pathComponent_self a))
  rw [_root_.continuousOn_iff_continuous_domRestrict]
  have := (IsOpen.pathComponent a).locallyPathConnectedSpace
  have pc : PathConnectedSpace (pathComponent a) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  apply hp.cont_aux (A := pathComponent a) (hf := hf.comp continuous_subtype_val)
    (s := fun u ↦ s u)
  rw [PathSys.comap_comp]
  exact hs.comap continuous_subtype_val

end Lifts


theorem locallyPathConnectedSpace [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace E := by
  choose e he _ using hp.isLocalHomeomorph
  have (u : E) : LocallyPathConnectedSpace (e u).source :=
    ((e u).open_target.isOpenEmbedding_subtypeVal.comp
      (e u).toHomeomorphSourceTarget.isOpenEmbedding).locallyPathConnectedSpace
  have h : IsOpenMap (fun z : Σ u, (e u).source => (z.2 : E)) :=
    isOpenMap_sigma.mpr fun _ ↦ (e _).open_source.isOpenMap_subtype_val
  exact (h.isQuotientMap (continuous_sigma_iff.mpr fun _ ↦ continuous_subtype_val)
    (fun u ↦ ⟨⟨u,u,he u⟩,rfl⟩)).locallyPathConnectedSpace

section Natural

variable (hq : IsCoveringMap q) {f : X → Y} {g : E → D}

/-- Naturality on fibers for a map `g` over `f`. -/
theorem pathSys_maps (hf : Continuous f) (hg : Continuous g) (w : ∀ u, q (g u) = f (p u)) :
    hp.pathSys.Maps (hq.pathSys.comap hf)
      (fun _ v ↦ ⟨g v,(w v).trans (congrArg f v.2)⟩) := by
  have h := hq.flat_lift (hf.comp hp.continuous) hg w
  rw [PathSys.comap_comp] at h
  intro x y γ u
  generalize he : hp.pathSys.along γ u = v
  obtain ⟨Γ,hΓ⟩ := (hp.monodromy_eq_iff γ u v).mp he
  rcases u with ⟨u,hu⟩; rcases v with ⟨v,hv⟩
  change p u = x at hu; change p v = y at hv
  subst x y
  rw [cast_rfl_rfl] at hΓ
  subst γ
  exact (h Γ).symm

/-- Recover a continuous map from its effect on fibers. -/
theorem continuous_of_pathSys_maps [LocallyPathConnectedSpace X] {hf : Continuous f} {φ}
    (h : hp.pathSys.Maps (hq.pathSys.comap hf) φ) :
    Continuous (fun u ↦ (φ (p u) ⟨u,rfl⟩ : D)) := by
  have := hp.locallyPathConnectedSpace
  apply hq.continuous_of_flat (hf := hf.comp hp.continuous)
    (s := fun u ↦ φ (p u) ⟨u,rfl⟩)
  rw [PathSys.comap_comp]
  exact (h.comap hp.continuous).flat hp.taut_flat

end Natural

end IsCoveringMap

namespace BSD.Plate

theorem TopPB.pathSys_maps {a : E → D} {f : X → Y}
    (h : TopPB a p q f) (hq : IsCoveringMap q) :
    (hq.pull h).pathSys.Maps (hq.pathSys.comap h.continuous_bottom) (fun x ↦ h.fiber x) :=
  (hq.pull h).pathSys_maps hq h.continuous_bottom h.continuous_fst h.w

namespace PathSys

variable {F : X → Type} (t : PathSys F)

/-- Total space realizing a path system over an openly locally
contractible space by a covering. The topology is final with respect
to all flat sections over locally path connected tests. -/
structure Total (t : PathSys F) where
  base : X
  val : F base

def proj (u : t.Total) : X := u.base

def fiber (x : X) : F x ≃ (t.proj ⁻¹' {x}) :=
  Equiv.ofBijective (fun v ↦ ⟨⟨x,v⟩,rfl⟩) (by
    constructor
    · intro u v h
      cases h
      rfl
    · rintro ⟨⟨y,v⟩,h⟩
      change y = x at h
      subst y
      exact ⟨v,rfl⟩)

@[simp] theorem fiber_val (x : X) (v) : (t.fiber x v).1 = ⟨x,v⟩ := rfl

instance : TopologicalSpace t.Total where
  IsOpen U :=
    ∀ ⦃A : Type⦄ [TopologicalSpace A] [LocallyPathConnectedSpace A]
      ⦃f : A → X⦄ ⦃hf : Continuous f⦄ ⦃s⦄,
      (t.comap hf).Flat s → IsOpen ((fun a ↦ Total.mk (f a) (s a)) ⁻¹' U)
  isOpen_univ := fun _ _ _ _ _ _ _ ↦ isOpen_univ
  isOpen_inter := fun _ _ hu hv _ _ _ _ _ _ h ↦ (hu h).inter (hv h)
  isOpen_sUnion := by
    intro U hu _ _ _ _ _ _ h
    rw [preimage_sUnion]
    exact isOpen_biUnion (fun u h' ↦ hu u h' h)

theorem continuous_proj : Continuous t.proj := by
  constructor
  intro U hu A _ _ f hf s _
  exact hu.preimage hf

theorem continuous_section [LocallyPathConnectedSpace A]
    {f : A → X} {hf : Continuous f} {s} (hs : (t.comap hf).Flat s) :
    Continuous (fun a ↦ (⟨f a,s a⟩ : t.Total)) :=
  ⟨fun _ hu ↦ hu hs⟩

/-- Agreement of flat sections is open. -/
theorem Flat.isOpen_eq [LocallyPathConnectedSpace X] {t : PathSys F} {u v}
    (hu : t.Flat u) (hv : t.Flat v) : IsOpen {x | u x = v x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x (hx : u x = v x)
  refine ⟨_, ?_,.pathComponent x, mem_pathComponent_self x⟩
  rintro y ⟨p⟩
  change u y = v y
  rw [← hu (.mk p),hx,hv (.mk p)]

theorem isOpen_section {U : Set X} (hU : IsOpen U)
    {s : ∀ x : U, F x} (hs : (t.comap continuous_subtype_val).Flat s) :
    IsOpen {u : t.Total | ∃ h, u.val = s ⟨u.base,h⟩} := by
  intro A _ _ f hf r hr
  change IsOpen {a | ∃ h, r a = s ⟨f a,h⟩}
  have h := hU.preimage hf
  let V := f ⁻¹' U
  have : LocallyPathConnectedSpace V := h.locallyPathConnectedSpace
  let g (a : V) : U := ⟨_,a.2⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hs' : (t.comap (hf.comp continuous_subtype_val)).Flat (fun a ↦ s (g a)) := by
    have e := hs.comap hg
    rw [← comap_comp] at e
    exact e
  rw [comap_comp] at hs'
  convert h.isOpenMap_subtype_val _ ((hr.comap continuous_subtype_val).isOpen_eq hs') using 1
  ext a
  exact ⟨fun ⟨ha,e⟩ ↦ ⟨⟨a,ha⟩,e,rfl⟩, by rintro ⟨⟨b,hb⟩,e,rfl⟩; exact ⟨hb,e⟩⟩


variable [OpenLC X]

theorem isCoveringMap_proj : IsCoveringMap t.proj := by
  intro x
  obtain ⟨U,hx,hU,hc⟩ := (OpenLC.basis x).ex_mem
  have := hU.locallyPathConnectedSpace
  let r : PathSys (fun a : U ↦ F a) := t.comap continuous_subtype_val
  let e (a : U) : F x ≃ F a := r.equiv (PathQ.some ⟨x,hx⟩ a)
  have flat (v) : r.Flat (fun a ↦ e a v) := fun _ _ p ↦
    (r.along_trans (PathQ.some (⟨x,hx⟩:U) _) p v).symm.trans
      (r.trivial.along_eq _ (PathQ.some _ _) _)
  let base := U.restrictPreimage t.proj
  let coord u := (e (base u)).symm u.1.val
  let : TopologicalSpace (F x) := ⊥
  have : DiscreteTopology (F x) := ⟨rfl⟩
  have c (v) : IsOpen (coord ⁻¹' {v}) := by
    convert (t.isOpen_section hU (flat v)).preimage continuous_subtype_val using 1
    ext u
    change (e (base u)).symm _ = v ↔ ∃ h, u.1.val = e ⟨u.1.base,h⟩ v
    rw [Equiv.symm_apply_eq]
    exact ⟨fun g ↦ ⟨u.2,g⟩, fun ⟨_,g⟩ ↦ g⟩
  have cont : Continuous coord := by
    constructor
    intro S _
    rw [← biUnion_of_singleton S, preimage_iUnion₂]
    exact isOpen_biUnion (fun v _ ↦ c v)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F x)
  refine ⟨inferInstance,U,hx,hU,hU.preimage t.continuous_proj,?_⟩

  exact ⟨{
    toFun u := (base u, coord u)
    invFun z := ⟨⟨z.1,e z.1 z.2⟩,z.1.2⟩
    left_inv u := Subtype.ext (congrArg (Total.mk u.1.base)
      ((e (base u)).apply_symm_apply _))
    right_inv z := Prod.ext rfl ((e z.1).symm_apply_apply z.2)
    continuous_toFun := t.continuous_proj.restrictPreimage.prodMk cont
    continuous_invFun := continuous_prod_of_discrete_right.mpr fun v ↦
      (t.continuous_section (flat v)).subtype_mk _ }, fun _ ↦ rfl⟩

open unitInterval

theorem maps_fiber :
    t.Maps t.isCoveringMap_proj.pathSys (fun x ↦ t.fiber x) := by
  apply maps_of_interval
  intro p hp
  apply maps_of_flat
  intro a u
  have : LocallyPathConnectedSpace I :=
    (isQuotientMap_projIcc (h := (zero_le_one' ℝ))).locallyPathConnectedSpace
  obtain ⟨s,hs,rfl⟩ := (t.comap hp).trivial.exists_flat u
  exact ⟨s,rfl,hs,t.isCoveringMap_proj.flat_of_continuous (t.continuous_section hs)⟩

theorem isFiniteCover_proj (h : ∀ x, Finite (F x)) : IsFiniteCover t.proj :=
  ⟨t.isCoveringMap_proj, fun x ↦ Finite.of_equiv _ (t.fiber x)⟩


end PathSys

/-- Realize an arbitrary monodromy action. -/
theorem exists_cover_of_monodromy [OpenLC X] [PathConnectedSpace X] {S : Type}
    (ρ : FundamentalGroup X x →* Equiv.Perm S) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X) (hp : IsCoveringMap p)
      (e : S ≃ (p ⁻¹' {x})), ∀ γ v, e (ρ γ v) = hp.monodromy γ (e v) := by
  let t := PathSys.ofMonodromy ρ
  refine ⟨t.Total, inferInstance, t.proj, t.isCoveringMap_proj, t.fiber x, fun γ v ↦ ?_⟩
  rw [show ρ γ v = t.along γ v from
    congr($((PathSys.monodromy_ofMonodromy ρ).symm) γ v)]
  exact t.maps_fiber γ v

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.isFiniteCover_of_finite [PathConnectedSpace X]
    (hp : IsCoveringMap p) (h : (p ⁻¹' {x}).Finite) : IsFiniteCover p :=
  ⟨hp, fun y ↦ by
    have : Finite (p ⁻¹' {x}) := h
    exact Finite.of_equiv _ (hp.pathSys.equiv (PathQ.some x y))⟩


variable [OpenLC X] [PathConnectedSpace X]

theorem exists_cover_of_subgroup (H : Subgroup (FundamentalGroup X x)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsCoveringMap p) (u : p ⁻¹' {x}),
      (∀ γ : FundamentalGroup X x, hp.monodromy γ u = u ↔ γ ∈ H) ∧
        (H.FiniteIndex → IsFiniteCover p) := by
  obtain ⟨E,tE,p,hp,e,h⟩ :=
    exists_cover_of_monodromy (MulAction.toPermHom (FundamentalGroup X x) (_ ⧸ H))
  let u := e (QuotientGroup.mk 1)
  have m (γ : FundamentalGroup X x) : hp.monodromy γ u = e (QuotientGroup.mk γ) := by
    unfold u
    rw [← h]
    change e (QuotientGroup.mk (γ * 1)) = _
    rw [mul_one]
  have c := (hp.pathConnectedSpace_iff u).mpr fun v ↦ by
    obtain ⟨w,rfl⟩ := e.surjective v
    obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨γ,m γ⟩
  refine ⟨E,tE,c,p,hp,u,fun γ ↦ ?_, fun _ ↦ hp.isFiniteCover_of_finite (x := x)
    (Finite.of_equiv _ e)⟩
  rw [m,eq_comm]
  dsimp only [u]
  rw [e.injective.eq_iff,QuotientGroup.eq,inv_one,one_mul]


theorem exists_finiteCover_of_subgroup (H : Subgroup (FundamentalGroup X x))
    [H.FiniteIndex] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsFiniteCover p) (u : p ⁻¹' {x}),
      ∀ γ : FundamentalGroup X x, hp.isCoveringMap.monodromy γ u = u ↔ γ ∈ H := by
  obtain ⟨E,t,c,p,_,u,h,hf⟩ := exists_cover_of_subgroup H
  exact ⟨E,t,c,p,hf inferInstance,u,h⟩

namespace PathSys
variable {F : X → Type} (t : PathSys F)

omit [OpenLC X] [PathConnectedSpace X] in
theorem comap_trivial_iff [PathConnectedSpace E] (hp : IsCoveringMap p) (u : p ⁻¹' {x}) :
    (t.comap hp.continuous).Trivial ↔
    ∀ (γ : PathQ x x), hp.monodromy γ u = u → ∀ v, t.along γ v = v := by
  rcases u with ⟨u,h⟩
  change p u = x at h
  subst x
  constructor
  · intro h γ hγ
    obtain ⟨Γ,hΓ⟩ := (hp.monodromy_eq_iff ..).mp hγ
    rw [cast_rfl_rfl] at hΓ
    rw [← hΓ]
    exact h Γ
  · intro h
    apply trivial_of_fixed (x := u)
    intro v Γ
    exact h _ (hp.monodromy_map Γ) v


/-- A finite system is trivialized by a connected finite cover. -/
theorem exists_finiteCover_trivial (x : X) [Finite (F x)] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsFiniteCover p), Surjective p ∧ (t.comap hp.continuous).Trivial := by
  obtain ⟨E,tE,c,p,hp,u,h⟩ := exists_finiteCover_of_subgroup (t.monodromy x).ker
  refine ⟨E,tE,c,p,hp,hp.isCoveringMap.surjective_of_pathConnected,
    (t.comap_trivial_iff hp.isCoveringMap u).mpr ?_⟩
  intro γ hγ v
  have e : t.monodromy x γ = 1 := (h γ).mp hγ
  exact congr($e v)

end PathSys

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
