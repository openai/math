module

public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Neighborhood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-!
Analytic sheaf associated to étale germs
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Plate.Et

open NB
open scoped Analytic

variable {R : Type} [CommRing R] {σ : R →+* ℂ} {X Y Z : QP R}
variable {x : X.space.pt σ} {y : Y.space.pt σ} {z : Z.space.pt σ}
variable {T U V : Theory (QP R)} {n : ℤ}

/-- A raw family of germs, not necessarily continuous. -/
abbrev Raw (T : Theory (QP R)) (X : QP R) (σ : R →+* ℂ) :=
  ∀ x : X.space.pt σ, stalk T x

/-- Pull back a raw family. -/
def pull (f : X ⟶ Y) (s : Raw T Y σ) : Raw T X σ :=
  fun _ => stalkPull T f rfl (s _)

lemma pull_eq (f : X ⟶ Y) (h : f.hom.app σ x = y) (s : Raw T Y σ) :
    pull f s x = stalkPull T f h (s y) := by subst y; rfl


lemma pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) (s : Raw T Z σ) :
    pull f (pull g s) = pull (f ≫ g) s :=
  funext fun _ => (pull_comp T f g rfl rfl rfl _).symm

/-- A family represented near x by a section of T. -/
def Rep (s : Raw T X σ) (x : X.space.pt σ) (a : T.obj X) : Prop :=
  ∀ᶠ z in 𝓝 x, s z = res T z a

lemma tendsto (f : X ⟶ Y) (h : f.hom.app σ x = y) :
    Tendsto (f.hom.app σ) (𝓝 x) (𝓝 y) := by
  subst y
  exact (f.hom.continuous_app σ).continuousAt

lemma Rep.pull {s : Raw T Y σ} {a} (hs : Rep s y a) (f : X ⟶ Y)
    (h : f.hom.app σ x = y) :
    Rep (pull f s) x (T.pull f a) := by
  filter_upwards [(tendsto f h).eventually hs] with z hz
  unfold Et.pull
  rw [hz, pull_res]

/-- Locally represented by a section over an étale neighborhood. -/
def Good (x : X.space.pt σ) (s : Raw T X σ) : Prop :=
  ∃ (i : NB x) (a : T.obj i.dom), Rep (pull i.π s) i.pt a


variable {s t : Raw T X σ}

lemma Rep.good {a} (h : Rep s x a) : Good x s :=
  ⟨top x, _, h.pull (𝟙 X) rfl⟩

lemma good_res (x : X.space.pt σ) (a : T.obj X) :
    Good x (fun z => res T z a) :=
  Rep.good (a := a) (.of_forall fun _ => rfl)

lemma Good.congr (h : Good x s) (e : ∀ᶠ z in 𝓝 x, s z = t z) :
    Good x t := by
  obtain ⟨i,a,ha⟩ := h
  refine ⟨i,a,?_⟩
  filter_upwards [ha, (tendsto i.π i.maps).eventually e] with z hz ez
  unfold pull
  rw [← ez]
  exact hz

lemma map_nhds (i : NB x) : Filter.map (i.π.hom.app σ) (𝓝 i.pt) = 𝓝 x := by
  rw [(i.π.hom.isLocalHomeomorph_app σ).map_nhds_eq, i.maps]

lemma Good.eventually (h : Good x s) : ∀ᶠ z in 𝓝 x, Good z s := by
  obtain ⟨i,a,ha⟩ := h
  rw [← map_nhds i, eventually_map]
  filter_upwards [eventually_eventually_nhds.mpr ha] with z hz
  exact ⟨⟨_,i.π,z,rfl,i.et⟩,a,hz⟩

lemma good_zero (T : Theory (QP R)) (x : X.space.pt σ) :
    Good x (0 : Raw T X σ) :=
  Rep.good (a := 0) (.of_forall fun _ => (map_zero _).symm)


lemma Good.d (h : Good x s) : Good x (fun z => (stalk T z).d (s z)) := by
  obtain ⟨i,a,ha⟩ := h
  refine ⟨i,(T.obj _).d a,?_⟩
  filter_upwards [ha] with z hz
  unfold pull at hz ⊢
  rw [← DG.Hom.d_apply₀,hz,DG.Hom.d_apply₀]

lemma Good.part (h : Good x s) (n) : Good x (fun z => (stalk T z).part n (s z)) := by
  obtain ⟨i,a,ha⟩ := h
  refine ⟨i,(T.obj _).part n a,?_⟩
  filter_upwards [ha] with z hz
  unfold pull at hz ⊢
  rw [← DG.Hom.part_apply₀,hz,DG.Hom.part_apply₀]

lemma Good.map (h : Good x s) (u : T.Hom U n) : Good x (fun z => stalkMap u z (s z)) := by
  obtain ⟨i,a,ha⟩ := h
  refine ⟨i,u.app _ a,?_⟩
  filter_upwards [ha] with z hz
  unfold pull at hz ⊢
  rw [← map_pull,hz,map_res]

lemma Good.two {r : Raw U X σ} (h : Good x s) (k : Good x r) :
    ∃ i : NB x, ∃ a b, Rep (pull i.π s) i.pt a ∧ Rep (pull i.π r) i.pt b := by
  obtain ⟨i,a,ha⟩ := h
  obtain ⟨j,b,hb⟩ := k
  obtain ⟨l,u,⟨v⟩⟩ := common i j
  have A := ha.pull _ u.maps
  have B := hb.pull _ v.maps
  rw [pull_pull,u.comm] at A
  rw [pull_pull,v.comm] at B
  exact ⟨l,_,_,A,B⟩

lemma Good.pair {r : Raw U X σ} (h : Good x s) (k : Good x r) (p : T.Pair U V) :
    Good x (fun z => stalkPair p z (s z) (r z)) := by
  obtain ⟨i,a,b,ha,hb⟩ := h.two k
  refine ⟨i,p.app _ a b,?_⟩
  filter_upwards [ha,hb] with z h₁ h₂
  unfold pull at h₁ h₂ ⊢
  rw [← pair_pull,h₁,h₂,pair_res]

lemma Good.sub (h : Good x s) (k : Good x t) : Good x (s-t) := by
  obtain ⟨i,a,b,ha,hb⟩ := h.two k
  refine ⟨i,a-b,?_⟩
  filter_upwards [ha,hb] with z h₁ h₂
  unfold pull at h₁ h₂ ⊢
  rw [Pi.sub_apply,map_sub,h₁,h₂,map_sub]

lemma Good.zero (h : Good x s) (e : s x = 0) :
    ∀ᶠ z in 𝓝 x, s z = 0 := by
  obtain ⟨i,a,ha⟩ := h
  have h0 := Filter.Eventually.self_of_nhds ha
  rw [pull_eq i.π i.maps,e,map_zero] at h0
  obtain ⟨k,f,hf⟩ := (sink T i.pt).detect _ h0.symm
  change T.pull f.arrow a = 0 at hf
  have ef : f.arrow = k.π := f.comm
  rw [ef] at hf
  let j := i.join k
  have h1 : Rep (pull j.π s) j.pt 0 := by
    have := ha.pull k.π k.maps
    rw [pull_pull] at this
    exact hf ▸ this
  rw [← map_nhds j,eventually_map]
  filter_upwards [h1] with z hz
  apply (pull_bijective T j.π (x := z) rfl j.et).injective
  rw [map_zero] at hz ⊢
  exact hz

lemma Good.pull {s : Raw T Y σ} (h : Good y s) (f : X ⟶ Y) (hf : f.hom.app σ x = y) :
    Good x (pull f s) := by
  obtain ⟨i,a,ha⟩ := h
  obtain ⟨j,g,hg,hg'⟩ := exists_lift f hf i
  have := ha.pull g hg'
  rw [pull_pull,hg,← pull_pull] at this
  exact ⟨j,_,this⟩


lemma exists_good (a : stalk T x) : ∃ s, Good x s ∧ s x = a := by
  obtain ⟨i,t,rfl⟩ := germ_surj T a
  obtain ⟨W,hw,hi,inj⟩ := (i.π.hom.isLocalHomeomorph_app σ).isLocallyInjective i.pt
  have aux (z : X.space.pt σ) : ∃ v : stalk T z, ∀ w ∈ W, ∀ h : i.π.hom.app σ w = z,
      stalkPull T i.π h v = res T w t := by
    by_cases hz : z ∈ i.π.hom.app σ '' W
    · obtain ⟨w,ww,e⟩ := hz
      obtain ⟨v,hv⟩ := (pull_bijective T i.π e i.et).surjective (res T w t)
      refine ⟨v,fun w' ww' e' => ?_⟩
      obtain rfl := inj ww ww' (e.trans e'.symm)
      exact hv
    · exact ⟨0, fun w ww e => (hz ⟨w,ww,e⟩).elim⟩
  choose s hs using aux
  refine ⟨s, ⟨i,t,?_⟩, ?_⟩
  · filter_upwards [hw.mem_nhds hi] with w ww
    exact hs _ w ww rfl
  · apply (pull_bijective T i.π i.maps i.et).injective
    rw [pull_germ_self]
    exact hs _ i.pt hi i.maps

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
