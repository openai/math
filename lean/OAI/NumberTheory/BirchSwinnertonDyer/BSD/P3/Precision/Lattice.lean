module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank

/-!
# The subspace lattice in exponential precision

The precision map on subspaces reflects order; for finite spaces it
preserves all joins and finite meets.
-/

public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CategoryTheory.Subobject CategoryTheory.Subobject Filter
open scoped ENNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] [P.Saturated]
variable {X Y : Ban 𝕜 P} (i : Index)

omit [P.Saturated] in
theorem strictMono_ι (S : X.Space) : IsStrictMono (fun _ => S.ι) :=
  ⟨1, fun _ _ _ => by rw [one_mul]; exact le_rfl⟩

theorem strictEpi_π (S : X.Space) : IsStrictEpi (fun _ => S.π) :=
  ⟨2, fun _ _ hr => S.quot_le_image (by linarith)⟩

instance (S : X.Space) : Epi ((asFunctor i).map S.π) := by
  rw [asFunctor_map]
  exact epi_asMap i _ (strictEpi_π S)

/-- Precision realizes the closed subspace also as kernel of
projection to the quotient. -/
theorem kernel_map_π (S : X.Space) :
    kernelSubobject ((asFunctor i).map S.π) = asSub i S := by
  symm
  refine exact_asMap i (HasRate.const S.ι) (HasRate.const S.π) (strictMono_ι S) (strictEpi_π S) (fun _ => ?_)
  rw [Ban.Space.image_ι, ← Ban.sub_ker, Ban.Space.ker_π]

theorem image_map_le_iff (f : X ⟶ Y) (T : Y.Space) :
    imageSubobject ((asFunctor i).map f) ≤ asSub i T ↔ Ban.range f ≤ T := by
  rw [← kernel_map_π, image_le_kernel_iff, ← Functor.map_comp, map_eq_zero,
    Ban.Space.comp_π_eq_zero_iff]

@[simp] theorem asSub_le_asSub {S T : X.Space} : asSub i S ≤ asSub i T ↔ S ≤ T := by
  rw [asSub, image_map_le_iff, Ban.Space.range_ι]

theorem asSub_injective : Function.Injective (asSub (X := X) i) :=
  fun _ _ e => le_antisymm ((asSub_le_asSub i).mp e.le) ((asSub_le_asSub i).mp e.ge)

theorem pull_asSub (hX : X.Finite) (f : X ⟶ Y) (T : Y.Space) :
    (asSub i T).pull ((asFunctor i).map f) = asSub i (T.pull f) := by
  nth_rw 1 [← kernel_map_π]
  rw [← kernel_comp, ← Functor.map_comp, kernel_map i hX, Ban.ker_comp, Ban.Space.ker_π]

theorem asSub_inf (S T : X.Space) (hS : S.Finite) :
    asSub i (S ⊓ T) = asSub i S ⊓ asSub i T := by
  rw [show asSub i S = imageSubobject ((asFunctor i).map S.ι) from rfl,
    ← push_pull, pull_asSub i hS, push_asSub i ((T.pull S.ι).finite hS)]
  apply congrArg
  apply Ban.Space.ext
  rw [Ban.Space.sub_inf, Ban.Space.sub_push, Ban.Space.sub_pull, push_pull,
    Ban.Space.image_ι, ← Ban.Space.sub_inf, (S ⊓ T).closed.closure_eq]

theorem asSub_sup (hX : X.Finite) (S T : X.Space) :
    asSub i (S ⊔ T) = asSub i S ⊔ asSub i T := by
  nth_rw 1 [show asSub i S = kernelSubobject ((asFunctor i).map S.π) from
    (kernel_map_π i S).symm]
  rw [← pull_push, push_asSub i (T.finite hX), pull_asSub i hX, Ban.Space.pull_push_of_epi,
    Ban.Space.ker_π]

theorem asSub_iSup (hX : X.Finite) {J : Type*} (S : J → X.Space) :
    asSub i (⨆ j, S j) = ⨆ j, asSub i (S j) := by
  classical
  rw [iSup_eq_iSup_finset S, iSup_eq_iSup_finset (fun j => asSub i (S j)),
    asSub_iSup_directed i hX]
  · refine iSup_congr (fun s => ?_)
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s _ ih =>
      rw [Finset.iSup_insert, Finset.iSup_insert, asSub_sup i hX, ih]
  · apply directed_of_isDirected_le
    intro s t h
    exact iSup₂_le fun j hj => le_iSup₂_of_le j (h hj) le_rfl

private theorem h_asSub (hX : X.Finite) (S T : X.Space) :
    h (asSub i S).part (asSub i T).part = S.rank - (S ⊓ T).rank := by
  rw [← h_inf_self, ← Subobject.part_inf, ← asSub_inf _ _ _ (S.finite hX)]
  symm
  apply ENNReal.sub_eq_of_eq_add (b := (S ⊓ T).rank) ((S ⊓ T).finite hX).rank_ne_top
  rw [← esize_asSub i S, ← esize_asSub i (S ⊓ T), esize_eq, esize_eq]
  exact h_trans_subobject (asSub_mono i inf_le_left) bot_le

/-- Asymptotic comparison of padded bodies. -/
theorem tendsto_pad (hX : X.Finite) (S T : X.Space) :
    Tendsto (fun n => h (pad S n) (pad T n) / n)
      atTop (𝓝 (S.rank - (S ⊓ T).rank)) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  rw [← h_asSub ⟨u,hu⟩ hX]
  exact (models_pad ⟨u,hu⟩ hX S).tendsto (models_pad _ hX T)

variable {i}

theorem Models.add {F G : ℕ → X.obj.Part} {S T : Subobject ((asFunctor i).obj X)}
    (hf : Models F S) (hg : Models G T) : Models (fun n => F n + G n) (S ⊔ T) := by
  rw [Models, Part.star_add, ← hf, ← hg, ← part_sup]
  rw [carrier, ofGrade, push_sup, pull_sup]
  rfl

namespace Compare
variable {W : P.RAb} {A : Type*} {l : Filter A}
    {F G F' G' : A → ℕ → W.Part} {x y : ℝ≥0∞}

omit [P.Saturated]

private abbrev cost (F G : A → ℕ → W.Part) (a : A × ℕ) :=
  h (F a.1 a.2) (G a.1 a.2) / a.2

private abbrev Fits (l : Filter A) (F G : A → ℕ → W.Part) :=
  Tendsto (cost F G) (l.curry atTop) (𝓝 0)

private theorem cost_triangle (F G H : A → ℕ → W.Part) (a : A × ℕ) :
    cost F H a ≤ cost F G a + cost G H a := by
  unfold cost
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (h_triangle ..) _

private theorem Fits.trans (h : Fits l F G) (h' : Fits l G F') : Fits l F F' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun a => cost F G a + cost G F' a) _ _ by simpa using h.add h')
    (fun _ => bot_le) (cost_triangle F G F')

private theorem Fits.plus (h : Fits l F G) (h' : Fits l F' G') :
    Fits l (fun a n => F a n + F' a n) (fun a n => G a n + G' a n) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun a => cost F G a + cost F' G' a) _ _ by simpa using h.add h')
    (fun _ => bot_le) (fun a => ?_)
  unfold cost
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (h_add_add_le ..) _

private theorem transfer
    (h : Fits l F F') (h' : Fits l F' F)
    (g : Fits l G G') (g' : Fits l G' G)
    (t : Tendsto (cost F G) (l.curry atTop) (𝓝 x)) :
    Tendsto (cost F' G') (l.curry atTop) (𝓝 x) := by
  have low : Tendsto (fun a => cost F G a - (cost F F' a + cost G' G a))
      (l.curry atTop) (𝓝 x) := by
    simpa using ENNReal.Tendsto.sub t (h.add g') (Or.inr (by simp))
  have high : Tendsto (fun a => cost F' F a + (cost F G a + cost G G' a))
      (l.curry atTop) (𝓝 x) := by
    simpa using h'.add (t.add g)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low high (fun a => ?_) (fun a => ?_)
  · rw [tsub_le_iff_right, add_left_comm]
    exact (cost_triangle F F' G a).trans (add_le_add le_rfl (cost_triangle F' G' G a))
  · exact (cost_triangle F' F G' a).trans (add_le_add le_rfl (cost_triangle F G G' a))

private theorem snd : Tendsto Prod.snd (l.curry (atTop : Filter ℕ)) atTop :=
  fun _ hu => eventually_curry_iff.mpr (.of_forall fun _ => hu)

end Compare

namespace Approx

open Compare

variable {A : Type*} {l : Filter A}
    {S T : X.Space} {F G : A → ℕ → X.obj.Part}

omit [P.Saturated] in
private theorem fits_iff :
    Approx S l F ↔ Fits l (fun _ => pad S) F ∧ Fits l F (fun _ => pad S) := by
  simp_rw [Fits, ENNReal.tendsto_nhds_zero]
  constructor
  · intro h
    have t (ε) (he : 0 < ε) : ∀ᶠ a in l.curry (atTop : Filter ℕ),
        cost (fun _ => pad S) F a ≤ ε ∧ cost F (fun _ => pad S) a ≤ ε :=
      eventually_curry_iff.mpr (h ε he)
    exact ⟨fun _ he => (t _ he).mono fun _ => And.left,
      fun _ he => (t _ he).mono fun _ => And.right⟩
  · rintro ⟨h,g⟩ ε he
    exact eventually_curry_iff.mp ((h _ he).and (g _ he))

omit [P.Saturated] in
theorem self : Approx S l (fun _ => pad S) := by
  intro ε he
  filter_upwards with _
  filter_upwards with n
  simp

omit [P.Saturated] in
theorem bot : Approx (⊥ : X.Space) l (fun _ n => X.ball (Real.exp (-(n:ℝ)))) := by
  simp [Approx, pad_bot]

theorem sup (hX : X.Finite) (f : Approx S l F) (g : Approx T l G) :
    Approx (S ⊔ T) l (fun a n => F a n + G a n) := by
  obtain ⟨f₁,f₂⟩ := fits_iff.mp f
  obtain ⟨g₁,g₂⟩ := fits_iff.mp g
  have a i := models_pad i hX (S ⊔ T)
  have b i : Models (fun n => pad S n + pad T n) (asSub i (S ⊔ T)) := by
    rw [asSub_sup i hX]
    exact (models_pad i hX S).add (models_pad i hX T)
  have h := negl_of_models_le (fun i => ⟨_,_,a i,b i,le_rfl⟩)
  have h' := negl_of_models_le (fun i => ⟨_,_,b i,a i,le_rfl⟩)
  have ht : Fits l (fun _ => pad (S ⊔ T)) (fun _ n => pad S n + pad T n) :=
    h.comp snd
  exact fits_iff.mpr ⟨ht.trans (f₁.plus g₁), (f₂.plus g₂).trans (h'.comp snd)⟩

/-- Transfer of asymptotic volume difference to approximants. -/
theorem tendsto_h (hX : X.Finite) (f : Approx S l F) (g : Approx T l G) :
    Tendsto (fun x => h (F x.1 x.2) (G x.1 x.2) / x.2)
      (l.curry atTop) (𝓝 (S.rank - (S ⊓ T).rank)) :=
  transfer (fits_iff.mp f).1 (fits_iff.mp f).2 (fits_iff.mp g).1 (fits_iff.mp g).2
    ((tendsto_pad hX S T).comp snd)

theorem curry_neBot {B : Type*} (l : Filter A) (r : Filter B)
    [l.NeBot] [r.NeBot] : (l.curry r).NeBot := by
  constructor
  intro h
  have t : ∀ᶠ _ in l.curry r, False := by simp [h]
  obtain ⟨_,ha⟩ := (eventually_curry_iff.mp t).exists
  exact ha.exists.choose_spec

theorem le_iff (hX : X.Finite) [l.NeBot] (f : Approx S l F) (g : Approx T l G) :
    S ≤ T ↔ Tendsto (fun x => h (F x.1 x.2) (G x.1 x.2) / x.2)
      (l.curry atTop) (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [inf_eq_left.mpr h] using f.tendsto_h hX g
  · let i : Index := default
    rw [← asSub_le_asSub i, ← Subobject.part_le_iff, ← h_eq_zero,
      h_asSub i hX]
    have := curry_neBot l (atTop : Filter ℕ)
    exact tendsto_nhds_unique (f.tendsto_h hX g) h

theorem unique (hX : X.Finite) [l.NeBot] (f : Approx S l F) (g : Approx T l F) :
    S = T := by
  apply le_antisymm
  · rw [f.le_iff hX g]
    simp [tendsto_const_nhds]
  · rw [g.le_iff hX f]
    simp [tendsto_const_nhds]

theorem tendsto_ball (hX : X.Finite) (f : Approx S l F) :
    Tendsto (fun x => h (F x.1 x.2) (X.ball (Real.exp (-(x.2:ℝ)))) / x.2)
      (l.curry atTop) (𝓝 S.rank) := by
  simpa using f.tendsto_h hX bot

theorem sup_finset (hX : X.Finite) {J : Type*}
    (s : Finset J) (S : J → X.Space) (F : J → A → ℕ → X.obj.Part)
    (g : ∀ i ∈ s, Approx (S i) l (F i)) :
    Approx (⨆ i ∈ s, S i) l (fun a n =>
      (∑ i ∈ s, F i a n) + X.ball (Real.exp (-(n:ℝ)))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bot (X := X) (l := l))
  | @insert i s hi ih =>
      simp_rw [Finset.iSup_insert, Finset.sum_insert hi, add_assoc]
      exact (g i (Finset.mem_insert_self ..)).sup hX
        (ih (fun j hj => g j (Finset.mem_insert_of_mem hj)))

theorem sup_finset_of_nonempty (hX : X.Finite) {J : Type*}
    {s : Finset J} (hne : s.Nonempty) (S : J → X.Space) (F : J → A → ℕ → X.obj.Part)
    (g : ∀ i ∈ s, Approx (S i) l (F i)) :
    Approx (⨆ i ∈ s, S i) l (fun a n => ∑ i ∈ s, F i a n) := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using g i (by simp)
  | cons i s hi _ ih =>
      simp_rw [Finset.cons_eq_insert, Finset.iSup_insert, Finset.sum_insert hi]
      exact (g i (by simp)).sup hX
        (ih (fun j hj => g j (by simp [hj])))

end Approx

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
