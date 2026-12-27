module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiGL
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare

/-!
# The linear invariant primitive on the pad

The finite-level radial primitives are tensorial, so the limiting one is
as well. Its invariance under GL is deduced first for staggered-grid words
by routing at finite levels, then by limit and determinant balancing.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace World.Pad

namespace Trial
variable {S : World} {I : Span}

variable {R : Type} [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]

/-! ## Finite primitives -/

section
variable {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B]

def skyPrim (S : World) (A : Type) [Finite A] [Nonempty A] : Primitive (S.Sky A) :=
  W.radial (S.beacon A 0)

lemma sky_perm (e : A ≃ B) (f : R → S.Sky A) :
    (skyPrim S B).mass (Sky.perm e ∘ f) = (skyPrim S A).mass f := by
  unfold skyPrim
  rw [← S.perm_beacon e]
  exact (Sky.preserves_perm e).radial_mass (Sky.isometry_perm e) _ _

end

section
variable {α : Type} [Finite α] {β : Type} [Finite β]

abbrev Lift (I : Span) (n : ℕ) :=
  Ambient.insertBand (S:=S) I (b:=window α n)

lemma near_mass (I : Span) (n : ℕ) (f : R → S.Sky (Labels (window α n))) :
    (near S I α n).mass (Lift I n ∘ f) = (skyPrim _ _).mass f :=
  (Ambient.preserves_insertBand I).radial_mass (Ambient.isometry_insertBand I) _ _

lemma far_converges (S : World) (I : Span) (α : Type) [Finite α] :
    Primitive.Converges (near S I α) through (far S I α) :=
  Primitive.converges_ul _ _

lemma prim_mass (f : R → S.Pad I α) :
    (prim _ _ _).mass f = (far _ _ _).mass (val ∘ f) :=
  Primitive.pull_mass _ _ _ _

lemma prim_limit {f : Torus → S.Pad I α} (hf : ∀ z, NiceAt f z)
    {s : Set Torus} (hs : MeasurableSet s) :
    Tendsto (fun n => (near _ _ _ n).mass (val ∘ f) s) through
      (𝓝 ((prim _ _ _).mass f s)) := by
  rw [prim_mass]
  refine (far_converges ..).test _ hs ((measure_mono (subset_univ _)).trans_lt
    (dir_mass_lt_top isCompact_univ (fun z _ =>
      isometry_val.lipschitzWith.lipAt.comp_nice (hf z))))

lemma dyn_limit [T2Space R] {f : R → S.Pad I α} {s : Set R} (hs : MeasurableSet s)
    (hf : ∀ z ∈ s, NiceAt f z) (hd : (dir _).mass f s < ∞)
    (g : ∀ n, R → S.Sky (Labels (window α n)))
    (hl : ∀ n z w, dist (g n z) (g n w) ≤ dist (f z) (f w))
    (ht : ∀ z, Tendsto (fun n => Lift I n (g n z)) through (𝓝 (f z).val)) :
    Tendsto (fun n => (skyPrim _ _).mass (g n) s) through (𝓝 ((prim _ _ _).mass f s)) := by
  rw [prim_mass]
  refine ((far_converges ..).tendsto (g:=fun n => Lift I n ∘ g n)
    (.of_forall fun n z w => by simpa [Lift] using hl n z w) ht hs
    (fun z hz => isometry_val.lipschitzWith.lipAt.comp_nice (hf z hz)) ?_).congr
    (fun n => by rw [near_mass])
  rw [dir_eq_of_dist_eq (f:=fun x => (f x).val) (g:=f) (by simp)]
  exact hd

lemma view_le (b : α → Band) (x y : S.Pad I α) :
    dist (x.view b) (y.view b) ≤ dist x y := by
  simpa using (lipschitz_view b).dist_le_mul x y

lemma view_limit [T2Space R] {f : R → S.Pad I α} {s : Set R} (hs : MeasurableSet s)
    (hf : ∀ z ∈ s, NiceAt f z) (hd : (dir _).mass f s < ∞) :
    Tendsto (fun n => (skyPrim _ _).mass (view (window α n) ∘ f) s)
      through (𝓝 ((prim _ _ _).mass f s)) :=
  dyn_limit hs hf hd _ (fun _ _ _ => view_le ..)
    (fun z => (f z).approx_window.tends.mono_left through_le)

/-! ## Relabelling and tensor compatibility -/

lemma torus_dir {f : Torus → S.Pad I α} (hf : ∀ z, NiceAt f z)
    {s : Set Torus} : (dir _).mass f s < ∞ :=
  (measure_mono (subset_univ _)).trans_lt (dir_mass_lt_top isCompact_univ fun z _ => hf z)

lemma global_rule {p : S.Pad I α → S.Pad I β} (hp : W.Preserves p) (hd : Isometry p)
    (h : ∀ f : Torus → S.Pad I α, (∀ z, NiceAt f z) → ∀ s, MeasurableSet s →
      (prim _ _ _).mass (p ∘ f) s = (prim _ _ _).mass f s)
    (f : R → S.Pad I α) :
    (prim _ _ _).mass (p ∘ f) = (prim _ _ _).mass f := by
  have he : ((prim _ _ _).pull hp hd).toCharge = (prim _ _ _).toCharge := by
    refine W.charge_ext_torus fun f hf => ?_
    rw [Primitive.pull_mass]
    exact Measure.ext (h _ hf)
  rw [← Primitive.pull_mass _ hp hd,he]

lemma mass_perm (e : α ≃ β) (f : R → S.Pad I α) :
    (prim _ _ _).mass (perm e ∘ f) = (prim _ _ _).mass f := by
  refine global_rule (preserves_perm e) (isometry_perm e) ?_ f
  intro f hf s hs
  have hg z := (isometry_perm e).lipschitzWith.lipAt.comp_nice (hf z)
  refine tendsto_nhds_unique_of_eventuallyEq
    (view_limit hs (fun z _ => hg z) (torus_dir hg))
    (view_limit hs (fun z _ => hf z) (torus_dir hf)) (.of_forall fun n => ?_)
  dsimp only
  rw [show view (window β n) ∘ perm e ∘ f = Sky.perm _ ∘ (view (window α n) ∘ f)
    from funext fun z => view_perm e _ _,sky_perm]

omit [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] in
lemma ten_nice {f : R → S.Pad I α} {g : R → S.Pad I β} {z}
    (hf : NiceAt f z) (hg : NiceAt g z) :
    NiceAt (fun z => ten (f z) (g z)) z :=
  (W.tensor_lip (p:=ten) (fun _ _ _ _ => dist_sq_ten ..)).lipAt.comp_nice (hf.prodMk hg)

lemma torus_ten {f : Torus → S.Pad I α} {g : Torus → S.Pad I β}
    {u : Set Torus} (hu : MeasurableSet u) (hf : ∀ z, NiceAt f z)
    (hg : ∀ z, NiceAt g z) :
    (prim _ _ _).mass (fun z => ten (f z) (g z)) u =
      (prim _ _ _).mass f u + (prim _ _ _).mass g u := by
  refine tendsto_nhds_unique_of_eventuallyEq (prim_limit (fun z => ten_nice (hf z) (hg z)) hu)
    ((prim_limit hf hu).add (prim_limit hg hu)) (.of_forall fun n => ?_)
  have he := Ambient.insertBand_pairBand I (window (α ⊕ β) n) (S.beacon _ 0) (S.beacon _ 0)
  rw [Sky.pairBand_beacon] at he
  change pin S I _ n = Ambient.ten (pin S I α n) (pin S I β n) at he
  dsimp only [near]
  rw [he]
  exact Ambient.preserves_ten.radial_mass (fun _ _ _ _ => Ambient.dist_sq_ten ..) _ _ hu
    (fun z _ => isometry_val.lipschitzWith.lipAt.comp_nice (hf z))
    (fun z _ => isometry_val.lipschitzWith.lipAt.comp_nice (hg z))

lemma mass_ten {f : R → S.Pad I α} {g : R → S.Pad I β}
    {u : Set R} (hu : MeasurableSet u) (hf : ∀ z ∈ u, NiceAt f z)
    (hg : ∀ z ∈ u, NiceAt g z) :
    (prim _ _ _).mass (fun z => ten (f z) (g z)) u =
      (prim _ _ _).mass f u + (prim _ _ _).mass g u := by
  rw [← Measure.add_apply]
  refine measure_eq_local hu fun z hz => ?_
  obtain ⟨p,hp⟩ := W.patch_exists (T:=Torus) z
  obtain ⟨F,hF,r⟩ := W.extend_one p isCompact_singleton (singleton_subset_iff.mpr hp)
    (by simpa using hf z hz) (f z)
  obtain ⟨G,hG,r'⟩ := W.extend_one p isCompact_singleton (singleton_subset_iff.mpr hp)
    (by simpa using hg z hz) (g z)
  obtain ⟨_,h1,r1⟩ := r.exists_nhds
  obtain ⟨_,h2,r2⟩ := r'.exists_nhds
  refine ⟨_,inter_mem h1 h2,fun t ht _ h => ?_⟩
  have r1 := r1.mono (h.trans inter_subset_left)
  have r2 := r2.mono (h.trans inter_subset_right)
  rw [Measure.add_apply,(r1.post₂ r2 ten).mass _ ht,r1.mass _ ht,r2.mass _ ht]
  exact torus_ten (p.measurable_image ht r1.source) hF hG

end

/-! ## Full linear invariance -/

variable {α : Type} [Fintype α] [DecidableEq α]

section
variable {g : Matrix α α ℝ} {f : Torus → S.Pad I α} {s : Set Torus}

lemma grid_act (hg : GridWord g) (hs : MeasurableSet s) (hf : ∀ z, NiceAt f z) :
    (prim _ _ _).mass (act g ∘ f) s = (prim _ _ _).mass f s := by
  obtain ⟨p,-,hp⟩ := route hg
  have hn z := (isometry_act g).lipschitzWith.lipAt.comp_nice (hf z)
  have h := dyn_limit hs (fun z _ => hn z) (torus_dir hn)
    (fun n => Sky.perm (p n) ∘ view (window α n) ∘ f)
    (fun n z w => by simpa using view_le (window α n) (f z) (f w))
    (fun z => (hp (f z).approx_window.toConv).tends.mono_left through_le)
  simp_rw [sky_perm] at h
  exact tendsto_nhds_unique h (view_limit hs (fun z _ => hf z) (torus_dir hf))

lemma unimod_act (hg : |g.det| = 1) (hs : MeasurableSet s) (hf : ∀ z, NiceAt f z) :
    (prim _ _ _).mass (act g ∘ f) s = (prim _ _ _).mass f s := by
  have hd : g.det ≠ 0 := by intro h; simp [h] at hg
  obtain ⟨w,hw,ht⟩ := GridWord.approx hg
  have hn z := (isometry_act g).lipschitzWith.lipAt.comp_nice (hf z)
  refine tendsto_nhds_unique ((Primitive.Converges.const _ atTop).tendsto (g:=fun n => act (w n) ∘ f)
    (.of_forall fun _ _ _ => by simp) (fun _ => tendsto_act ht hd tendsto_const_nhds)
    hs (fun z _ => hn z) (torus_dir hn)) ?_
  exact tendsto_const_nhds.congr fun n => (grid_act (hw n) hs hf).symm

lemma all_act (g : Matrix α α ℝ) (hs : MeasurableSet s) (hf : ∀ z, NiceAt f z) :
    (prim _ _ _).mass (act g ∘ f) s = (prim _ _ _).mass f s := by
  by_cases hd : g.det = 0
  · rw [show act g ∘ f = f from funext fun _ => act_singular hd _]
  let o := f (Classical.arbitrary _)
  have h := unimod_act (balanced_det hd) hs fun z => ten_nice (hf z) (niceAt_const (y:=o))
  have he : act (blockSum g g⁻¹) ∘ (fun z => ten (f z) o) =
      fun z => ten ((act g ∘ f) z) (act g⁻¹ o) :=
    funext fun z => act_blockSum hd (by simp [hd]) _ _
  rw [he, torus_ten hs (fun z => (isometry_act g).lipschitzWith.lipAt.comp_nice (hf z))
    (fun z => niceAt_const),torus_ten hs hf (fun z => niceAt_const),
    Primitive.mass_const,Primitive.mass_const,Measure.coe_zero,Pi.zero_apply,add_zero,add_zero] at h
  exact h

end

lemma mass_act (g : Matrix α α ℝ) (f : R → S.Pad I α) :
    (prim _ _ _).mass (act g ∘ f) = (prim _ _ _).mass f :=
  global_rule (preserves_act g) (isometry_act g) (fun _ hf _ hs => all_act g hs hf) f

end Trial
end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
