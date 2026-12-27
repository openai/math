module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RExact
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Resolution over local homeomorphisms and closed embeddings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}
  {U : Set X} {V : Set Y}

namespace Map

/-- Reflection by an open-near-support family. -/
theorem injective_R_local' (u : A.Map f B i)
    (o : IsOpen V) (inj : ∀ y ∈ V, Function.Injective (u y))
    (cover : ∀ y ∈ V, ∀ W ∈ 𝓝 y, ∀ᶠ z in 𝓝 (f y),
      z ∈ f '' W ∨ Subsingleton (A.R.stalk z))
    (y) (hy : y ∈ V) : Function.Injective (u.R y) := by
  let P x (a b : A.R.stalk x) :=
    a = b ∨ ∃ y ∈ V, ∃ e : x = f y, u.R y (A.R.move e a) = u.R y (A.R.move e b)
  refine fun _ _ e => A.box.same P ?_ ?_ ?_ _ _ _ (.inr ⟨y,hy,rfl,e⟩)
  · rintro x a b (rfl|⟨w,hw,rfl,m⟩)
    · obtain ⟨s,g,rfl⟩ := A.R.realize a
      exact ⟨s,s,g,g,rfl,rfl,.of_forall fun _ => .inl rfl⟩
    · obtain ⟨s,g,rfl⟩ := A.R.realize a
      obtain ⟨t,h,rfl⟩ := A.R.realize b
      refine ⟨s,t,g,h,rfl,rfl,?_⟩
      have k := (u.R.good g).eq (u.R.good h) m
      filter_upwards [cover w hw _ (inter_mem (o.mem_nhds hw) k)] with z hz
      rcases hz with ⟨v,⟨hv,m⟩,rfl⟩|z0
      · exact .inr ⟨v,hv,rfl,m⟩
      · exact .inl (z0.allEq ..)
  · rintro x a b (rfl|⟨w,hw,rfl,m⟩)
    · rfl
    · exact inj w hw (by rw [← u.projR_R,← u.projR_R]; exact congrArg _ m)
  · rintro x r ih a b (rfl|⟨w,hw,rfl,m⟩)
    · rfl
    · refine ih _ _ (.inr ⟨w,hw,rfl,?_⟩)
      have k := congrArg (B.hR w) m
      simpa using k

theorem injective_R_eventually (u : A.Map f B i) (openMap : IsOpenMap f) {y}
    (inj : ∀ᶠ z in 𝓝 y, Function.Injective (u z)) :
    Function.Injective (u.R y) := by
  obtain ⟨V,m,o,hy⟩ := mem_nhds_iff.mp inj
  exact u.injective_R_local' o m
    (fun _ _ _ h => mem_of_superset (openMap.image_mem_nhds h) (fun _ => Or.inl)) y hy

theorem surjective_R_eventually (u : A.Map f B i) (loc : IsLocallyInjective f) {y}
    (surj : ∀ᶠ z in 𝓝 y, Function.Surjective (u z)) :
    Function.Surjective (u.R y) := by
  obtain ⟨V,o,hy,m⟩ := loc y
  obtain ⟨W,h,p,ky⟩ := mem_nhds_iff.mp surj
  exact u.surjective_R_local (o.inter p) (m.mono Set.inter_subset_left)
    (fun _ k => h k.2) y ⟨hy,ky⟩

theorem bijective_R_eventually (u : A.Map f B i) (loc : IsLocalHomeomorph f) {y}
    (bij : ∀ᶠ z in 𝓝 y, Function.Bijective (u z)) :
    Function.Bijective (u.R y) :=
  ⟨u.injective_R_eventually loc.isOpenMap (bij.mono fun _ => And.left),
    u.surjective_R_eventually loc.isLocallyInjective (bij.mono fun _ => And.right)⟩

theorem Injective.R_of_open {u : A.Map f B i} (h : u.Injective) (loc : IsOpenMap f) :
    u.R.Injective :=
  fun _ => u.injective_R_eventually loc (.of_forall h)

theorem Surjective.R_of_local {u : A.Map f B i} (h : u.Surjective)
    (loc : IsLocallyInjective f) : u.R.Surjective :=
  fun _ => u.surjective_R_eventually loc (.of_forall h)

theorem Bijective.R_of_local {u : A.Map f B i} (h : u.Bijective)
    (loc : IsLocalHomeomorph f) : u.R.Bijective :=
  fun _ => u.bijective_R_eventually loc (.of_forall h)

theorem injective_of_injective_R (u : A.Map f B i) {y} (h : Function.Injective (u.R y)) :
    Function.Injective (u y) :=
  fun _ _ e => A.injective_η (f y) (h (by rw [u.R_η,u.R_η,e]))

theorem surjective_of_surjective_R (u : A.Map f B i) {y} (h : Function.Surjective (u.R y)) :
    Function.Surjective (u y) := by
  intro b
  obtain ⟨a,e⟩ := h (B.η y b)
  exact ⟨A.projR _ a,by rw [← u.projR_R,e,B.projR_η]⟩

end Map

theorem pullRCompare_bijective (A : Sheaf X) (loc : IsLocalHomeomorph f) :
    (A.pullRCompare f).Bijective :=
  (show (A.toPull f).Bijective from fun _ => Function.bijective_id).R_of_local loc

theorem RCompare_bijective (A : Sheaf X) (o : IsOpen U) :
    Function.Bijective (A.RCompare U) :=
  (A.pullRCompare_bijective (f:=.subtype U)
    o.isOpenEmbedding_subtypeVal.isLocalHomeomorph).Γ

theorem surjective_toPull_RΓ (A : Sheaf X) (inj : Function.Injective f) :
    Function.Surjective (A.toPull f).RΓ :=
  (show (A.toPull f).Surjective from fun _ => Function.surjective_id).RΓ_of_injective inj

theorem RCompare_surjective (A : Sheaf X) (U : Set X) :
    Function.Surjective (A.RCompare U) := by
  intro b
  obtain ⟨a,e⟩ := A.surjective_toPull_RΓ (f:=.subtype U) Subtype.val_injective b
  exact ⟨A.R.res U a,e⟩

theorem R_off (A : Sheaf X) (c : IsClosed U) (off : ∀ x ∉ U, Subsingleton (A.stalk x)) :
    ∀ x ∉ U, Subsingleton (A.R.stalk x) :=
  A.box.subsingleton_local c.isOpen_compl off

namespace Map

variable {u : A.Map f B i}

theorem Injective.R_of_closed (h : u.Injective) (c : IsClosedEmbedding f)
    (off : ∀ x ∉ Set.range f, Subsingleton (A.stalk x)) :
    u.R.Injective := by
  intro y
  refine u.injective_R_local' isOpen_univ (fun z _ => h z) ?_ y trivial
  intro z _ W hw
  rw [c.isInducing.nhds_eq_comap] at hw
  obtain ⟨U,m,e⟩ := hw
  filter_upwards [m] with x hx
  by_cases fz : x ∈ Set.range f
  · obtain ⟨v,rfl⟩ := fz
    exact .inl ⟨v,e hx,rfl⟩
  · exact .inr (A.R_off c.isClosed_range off x fz)

theorem Bijective.R_of_closed (h : u.Bijective) (c : IsClosedEmbedding f)
    (off : ∀ x ∉ Set.range f, Subsingleton (A.stalk x)) :
    u.R.Bijective := by
  refine bijective_iff.mpr ⟨h.injective.R_of_closed c off,h.surjective.R_of_local ?_⟩
  exact fun _ => ⟨_,isOpen_univ,trivial,c.injective.injOn⟩

theorem Injective.Γ_of_off (h : u.Injective)
    (off : ∀ x ∉ Set.range f, Subsingleton (A.stalk x)) :
    Function.Injective u.Γ := by
  intro s t e
  ext x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y,rfl⟩ := hx
    have := DFunLike.congr_fun e y
    exact h y this
  · exact (off x hx).allEq ..

theorem Injective.RΓ_of_closed (h : u.Injective) (c : IsClosedEmbedding f)
    (off : ∀ x ∉ Set.range f, Subsingleton (A.stalk x)) :
    Function.Injective u.RΓ :=
  (h.R_of_closed c off).Γ_of_off (A.R_off c.isClosed_range off)

theorem Bijective.RΓ_of_closed (h : u.Bijective) (c : IsClosedEmbedding f)
    (off : ∀ x ∉ Set.range f, Subsingleton (A.stalk x)) :
    Function.Bijective u.RΓ :=
  ⟨h.injective.RΓ_of_closed c off, h.surjective.RΓ_of_injective c.injective⟩

theorem Bijective.RΓ_of_homeo (h : u.Bijective) (homeo : IsHomeomorph f) :
    Function.Bijective u.RΓ :=
  h.RΓ_of_closed homeo.isClosedEmbedding (fun x hx => (hx (homeo.surjective x)).elim)


end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
