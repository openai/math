module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Body
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable [P.Saturated]
open SharedCat

variable (i : Index)
variable {X Y : Ban 𝕜 P}

/-- Length of the image at exponential precision. -/
theorem erk_map (f : X ⟶ Y) :
    erk ((asFunctor i).map f) = Ban.rk f :=
  erk_of_slope i f (Ban.ocost_limit f)

theorem elen_obj (X : Ban 𝕜 P) : elen ((asFunctor i).obj X) = X.rank := by
  simpa using erk_map i (𝟙 X)

theorem elen_ne_top (hX : X.Finite) : elen ((asFunctor i).obj X) ≠ ∞ := by
  rw [elen_obj]
  exact hX.rank_ne_top

theorem map_eq_zero (f : X ⟶ Y) :
    (asFunctor i).map f = 0 ↔ f = 0 := by
  rw [← erk_eq_zero, erk_map, Ban.rk_eq_zero]

instance : (asFunctor i : Ban 𝕜 P ⥤ _).Faithful where
  map_injective h := by rw [← sub_eq_zero, ← map_eq_zero i, Functor.map_sub, h, sub_self]

theorem esize_asSub (S : X.Space) : esize (asSub i S) = S.rank := by
  change erk ((asFunctor i).map S.ι) = _
  rw [erk_of_mono, elen_obj]

/-- Compatibility with finite-dimensional range, in particular for arrows
with finite source *or* finite target. -/
theorem image_map_of_rk (f : X ⟶ Y) (hf : Ban.rk f ≠ ∞) :
    imageSubobject ((asFunctor i).map f) = asSub i (Ban.range f) := by
  have e : esize (imageSubobject ((asFunctor i).map f)) = Ban.rk f := erk_map ..
  refine eq_of_le_of_esize_le (image_map_le i le_rfl) ?_ ?_
  · rw [esize_asSub, e]; exact le_rfl
  · rwa [e]

theorem image_map (hX : X.Finite) (f : X ⟶ Y) :
    imageSubobject ((asFunctor i).map f) = asSub i (Ban.range f) :=
  image_map_of_rk i f (Ban.rk_ne_top hX f)

theorem epi_map (hX : X.Finite) {f : X ⟶ Y} (hf : Ban.range f = ⊤) :
    Epi ((asFunctor i).map f) := by
  rw [← Subobject.image_eq_top_iff, image_map i hX, hf, asSub_top]

theorem kernel_map (hX : X.Finite) (f : X ⟶ Y) :
    kernelSubobject ((asFunctor i).map f) = asSub i (Ban.ker f) := by
  symm
  apply eq_of_le_of_esize_le (asSub_ker_le ..) _ (esize_ne_top _ (elen_ne_top i hX))
  have e := esize_kernel_add_erk ((asFunctor i).map f)
  rw [erk_map, elen_obj, Ban.rank_nullity hX f] at e
  rw [esize_asSub]
  exact ((ENNReal.add_left_inj (Ban.rk_ne_top hX f)).mp e).le

theorem mono_map (hX : X.Finite) (f : X ⟶ Y) [Mono f] : Mono ((asFunctor i).map f) := by
  rw [← Subobject.kernel_eq_bot_iff, kernel_map i hX, Ban.ker_eq_bot_of_mono, asSub_bot]

theorem push_asSub {S : X.Space} (hS : S.Finite) (f : X ⟶ Y) :
    (asSub i S).push ((asFunctor i).map f) = asSub i (S.push f) := by
  rw [asSub, ← Subobject.image_comp, ← Functor.map_comp, image_map i hS]
  rfl

variable {i}

/-- A family of bodies representing a subgroup at precision. -/
def Models (F : ℕ → X.obj.Part) (S : Subobject ((asFunctor i).obj X)) : Prop :=
  (carrier S).part = Part.star i.U weight F

theorem Models.tendsto {F G : ℕ → X.obj.Part} {S T : Subobject ((asFunctor i).obj X)}
    (hf : Models F S) (hg : Models G T) :
    Tendsto (fun n => h (F n) (G n) / n) i.U (𝓝 (h S.part T.part)) := by
  rw [← h_carrier, hf, hg, h_star]
  exact i.tendsto _

variable (i)

theorem models_pad (hX : X.Finite) (S : X.Space) :
    Models (pad S) (asSub i S) := by
  rw [Models]
  change (carrier (imageSubobject (asMap i (HasRate.const S.ι)))).part = _
  rw [carrier_image, Subobject.part_sup,
    Subobject.part_push, zone_eq_orb i hX, zone_eq_orb i (S.finite hX)]
  rw [add_comm, orb, orb, starHom, ← Part.star_image, ← Part.star_add]
  unfold pad
  simp [Ban.Space.image_ball]

theorem models_feasible (hX : X.Finite)
    {V W : ℕ → Ban 𝕜 P} {f : ∀ n, V n ⟶ W n} {o : ∀ n, V n ⟶ X}
    (hf : IsGood f) (ho : IsGood o) :
    Models (fun n => feasible (o n) (f n) (Real.exp (-(n:ℝ))) + X.ball (Real.exp (-(n:ℝ))))
      ((kernelSubobject (asMap i hf)).push (asMap i ho)) := by
  exact carrier_feasible hf ho hX

variable {i}

theorem tendsto_pad_ordered (hX : X.Finite) {S T : X.Space} (hst : T ≤ S) :
    Tendsto (fun n => h (pad S n) (pad T n) / n) atTop (𝓝 (S.rank - T.rank)) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  let i : Index := ⟨u,hu⟩
  have he : S.rank - T.rank = h (asSub i S).part (asSub i T).part := by
    apply ENNReal.sub_eq_of_eq_add (b := T.rank) (T.finite hX).rank_ne_top
    rw [← esize_asSub i S, ← esize_asSub i T, esize_eq, esize_eq]
    exact h_trans_subobject (asSub_mono i hst) bot_le
  rw [he]
  exact (models_pad i hX S).tendsto (models_pad i hX T)

/-- The rate of capacity of a closed subspace is its rank. -/
theorem tendsto_pad_ball (hX : X.Finite) (S : X.Space) :
    Tendsto (fun n => h (pad S n) (X.ball (Real.exp (-(n:ℝ)))) / n)
      atTop (𝓝 S.rank) := by
  simpa [pad_bot] using tendsto_pad_ordered hX (S := S) bot_le

theorem negl_of_models_le {F G : ℕ → X.obj.Part}
    (hyp : ∀ i, ∃ S T : Subobject ((asFunctor i).obj X), Models F S ∧ Models G T ∧ S ≤ T) :
    Negl (fun n => h (F n) (G n)) := by
  rw [Negl, tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨S,T,hS,hT,hST⟩ := hyp ⟨u, hu⟩
  rw [← h_eq_zero.mpr (Subobject.part_mono hST)]
  exact hS.tendsto hT

variable {A : Type*} {l : Filter A}

theorem approx_of_squeeze (hX : X.Finite) {S : X.Space} {F : A → ℕ → X.obj.Part}
    {T : A → X.Space} (hT : Tendsto (fun a => (T a).rank) l (𝓝 S.rank))
    (hyp : ∀ᶠ a in l, T a ≤ S ∧
      ∀ i, ∃ U, Models (F a) U ∧ asSub i (T a) ≤ U ∧ U ≤ asSub i S) :
    Approx S l F := by
  have hz : Tendsto (fun a => S.rank - (T a).rank) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub (a := S.rank) tendsto_const_nhds hT
      (Or.inr (S.finite hX).rank_ne_top)
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε), hyp] with a ha H
  have hFS : Negl (fun n => h (F a n) (pad S n)) := by
    apply negl_of_models_le
    intro i
    obtain ⟨U,m,-,le⟩ := H.2 i
    exact ⟨_,_,m,models_pad i hX _, le⟩
  have hTF : Negl (fun n => h (pad (T a) n) (F a n)) := by
    apply negl_of_models_le
    intro i
    obtain ⟨U,m,le,-⟩ := H.2 i
    exact ⟨_,_,models_pad i hX _,m, le⟩
  have ht := (tendsto_pad_ordered hX H.1).add hTF
  rw [add_zero] at ht
  filter_upwards [hFS.eventually (ge_mem_nhds hε),ht.eventually (ge_mem_nhds ha)] with n h₁ h₂
  refine ⟨le_trans ?_ h₂, h₁⟩
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (h_triangle ..) _

/-- Precision respects increasing joins in a finite space. -/
theorem asSub_iSup_directed (i : Index) (hX : X.Finite)
    {J : Sort*} (S : J → X.Space) (hd : Directed (· ≤ ·) S) :
    asSub i (⨆ j, S j) = ⨆ j, asSub i (S j) := by
  symm
  refine eq_of_le_of_esize_le (iSup_le fun j => asSub_mono i (le_iSup S j)) ?_
    (esize_ne_top _ (elen_ne_top i hX))
  rw [esize_asSub, Ban.Space.rank_iSup S hd]
  refine iSup_le fun j => ?_
  rw [← esize_asSub i]
  exact esize_mono (le_iSup (fun j => asSub i (S j)) j)

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
