module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.MaskAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Accessor

/-!
# Masked readings and their pressure increments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

open MeasureTheory

variable {ι I K L D : Type} [Fintype I]

namespace Zoom

section
variable [Field K]

/-- Centered mask observation at a sequence of centers. -/
def mask (z : Zoom ι) (c : ι → Base) (P : Page) (M : Mask Plane I)
    (x : L → K) : Reel ι K L :=
  fun i ↦ M.fac (z.t i) (fun v ↦ P.place (v + (c i).plane)) x

variable (z : Zoom ι) (c : ι → Base) (P : Page) (M : Mask Plane I) (x : L → K)

@[simp] lemma mask_apply (i) :
    z.mask c P M x i = M.fac (z.t i) (fun v ↦ P.place (v + (c i).plane)) x := rfl

lemma mask_shift (d : Plane) (i) :
    z.mask c P (M.shift d) x i =
      M.fac (z.t i) (fun v ↦ P.place (v + d + (c i).plane)) x :=
  Mask.fac_shift ..

@[simp] lemma pull_mask (r : D → L) :
    Reel.pull r (z.mask c P M x) = z.mask c P M (fun d ↦ x (r d)) :=
  funext fun _ ↦ Mask.pull_fac ..

@[simp] lemma shift_mask (d) :
    Reel.shift d (z.mask c P M x) = z.mask (c+d) P M x := by
  ext; simp only [Reel.shift_apply,mask_apply,Mask.map_fac,Pi.add_apply,map_add,
    ← add_assoc,P.place_add_ofBase]

@[simp] lemma attach_mask (d) (r : D → L) :
    Reel.attach d r (z.mask c P M x) = z.mask (c+d) P M (fun k ↦ x (r k)) := by
  simp [Reel.attach_def]

end

end Zoom

variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Finite L] [Nonempty L] {F : Reel ι K L} {c : ι → Base}
  {P : Page} {U : Cell} {M : Mask Plane I} {x : L → K} {b : ℝ}

namespace Zoom

variable {z : Zoom ι}

/-- A mask forces a spectral valuation lower bound on its cells.
Works equally well with varying masks. -/
lemma Live.force_mask_var {μ : ι → Mask Plane I}
    (v : z.Live F) (h : z.Holds F (locs c) x)
    (proper : ∀ᶠ i in z.ul, (μ i).Proper)
    (dvd : ∀ᶠ i in z.ul, z.mask c P (μ i) x i ∣ F i)
    (bound : ∀ᶠ i in z.ul, ∀ q ∈ U, b ≤ (μ i).profile q) :
    Deep b ((z.alg F c).pr.proj P U (z.eval F c x)) := by
  exact (let _ := proper
    (BN.unlocked _ (BN.released K) z F).mask_force v h
      (dvd.mono fun i d => by rw [Reel.pull_apply,BN.Masking.obs,Mask.pull_fac]; exact d) bound)

lemma Live.force_mask
    (v : z.Live F) (h : z.Holds F (locs c) x) (proper : M.Proper)
    (dvd : ∀ᶠ i in z.ul, z.mask c P M x i ∣ F i)
    (bound : ∀ q ∈ U, b ≤ M.profile q) :
    Deep b ((z.alg F c).pr.proj P U (z.eval F c x)) :=
  v.force_mask_var h (.of_forall fun _ ↦ proper) dvd (.of_forall fun _ ↦ bound)

end Zoom

open scoped RealInnerProductSpace

lemma Cell.separate {x y : Plane} (e : x ≠ y) :
    ∃ U V : Cell, x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  have lt : ⟪y-x,x⟫ < ⟪y-x,y⟫ := by
    rw [← sub_pos, ← inner_sub_right, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e.symm))
  obtain ⟨b,xby,hb⟩ := (Set.Ioo_infinite lt).exists_notMem_finset ({0} : Finset ℝ)
  have n : b ≠ 0 := by simpa using hb
  exact ⟨_, _, (Cell.mem_cut n).mpr xby.1,
    (Cell.mem_cut (neg_ne_zero.mpr n)).mpr (by rw [inner_neg_left]; exact neg_lt_neg xby.2),
    Cell.disjoint_cut _ n⟩

lemma Cell.exists_mem_subset {x : Plane} {s : Set Plane} (h : s ∈ 𝓝 x) :
    ∃ U : Cell, x ∈ U ∧ (U : Set Plane) ⊆ s := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  have sep (y : Metric.sphere x r) : x ≠ y.val :=
    (dist_pos.mp (hr.trans_eq (Metric.mem_sphere.mp y.property).symm)).symm
  choose U V hx hy dis using fun y ↦ Cell.separate (sep y)
  obtain ⟨t,cover⟩ := (isCompact_sphere x r).elim_finite_subcover
    (fun y ↦ (V y : Set Plane)) (fun y ↦ (V y).isOpen)
    (fun y m ↦ Set.mem_iUnion.mpr ⟨⟨y,m⟩, hy ⟨y,m⟩⟩)
  have m := (Cell.mem_finset_inf t U).mpr (fun y _ ↦ hx y)
  refine ⟨_,m, fun y n ↦ hb ?_⟩
  by_contra h
  have le : r ≤ dist y x := not_lt.mp h
  obtain ⟨z,mz,e⟩ := (t.inf U).convex.isPreconnected.intermediate_value m n
    (f := fun w ↦ dist w x) (by fun_prop) ⟨by simpa using hr.le, le⟩
  obtain ⟨i,mi,v⟩ := Set.mem_iUnion₂.mp (cover e)
  exact Cell.disjoint_iff.mp (dis i) ((Cell.mem_finset_inf t U).mp mz i mi) v

lemma Zoom.Live.deepAt_mask {z : Zoom ι}
    (v : z.Live F) (h : z.Holds F (locs c) x) (proper : M.Proper)
    (dvd : ∀ᶠ i in z.ul, z.mask c P M x i ∣ F i)
    (q : Plane) :
    (z.alg F c).DeepAt P q (M.profile q) (z.eval F c x) := by
  intro a lt
  obtain ⟨V,m,e⟩ := Cell.exists_mem_subset
    ((M.continuous_profile.tendsto q) (le_mem_nhds lt))
  exact ⟨_,m,v.force_mask h proper dvd (fun _ n ↦ e n)⟩

namespace Lens

variable {l : Lens ι K}

/-- Germ pricing rule with an integrable majorant for the deficit. -/
lemma Good.mask_fee
    (hF : l.Good F) (h : l.Holds F (locs c) x)
    (deep : ∀ i, Deep b (x i))
    (proper : M.Proper)
    (finite : Integrable (fun q ↦ max (M.profile q - b) 0) Lam)
    {g : Plane → ℝ} (hg : Integrable g Lam)
    (bound : ∀ᵐ q ∂Lam, 0 ≤ g q ∧
      (l.alg F c).DeepAt P q (M.profile q - g q) (l.eval F c x)) :
    l.Range F (l.mask c P M x) 0 (∫ q, g q ∂Lam) := by
  exact (by
    have e : l.mask c P M x = Reel.pull x (BN.Masking.obs l.toZoom c P fun _ => M) :=
      funext fun i => (Mask.pull_fac _ _ _ id _).symm
    rw [e]
    exact (BN.unlocked _ (BN.released K) _ _).mask_range hF h deep proper finite hg bound)

lemma Good.mask
    (hF : l.Good F) (h : l.Holds F (locs c) x)
    (deep : ∀ i, Deep b (x i))
    (proper : M.Proper)
    (finite : Integrable (fun q ↦ max (M.profile q - b) 0) Lam)
    (P : Page) :
    l.Range F (l.mask c P M x) 0 (∫ q, max (M.profile q - b) 0 ∂Lam) := by
  refine hF.mask_fee h deep proper finite finite (.of_forall fun q ↦ ⟨le_max_right ..,
    .of_deep (((l.eval F c).deep deep).mono ?_)⟩)
  linarith [le_max_left (M.profile q - b) 0]

lemma Good.mask_free
    (hF : l.Good F) (h : l.Holds F (locs c) x)
    (deep : ∀ i, Deep b (x i))
    (proper : M.Proper)
    (finite : Integrable (fun q ↦ max (M.profile q - b) 0) Lam)
    (bound : ∀ᵐ q ∂Lam, (l.alg F c).DeepAt P q (M.profile q) (l.eval F c x)) :
    l.Range F (l.mask c P M x) 0 0 := by
  simpa using hF.mask_fee (P := P) h deep proper finite (g := fun _ ↦ 0)
    (by simp) (by simpa using bound)

end Lens

lemma Mask.integrable_excess {C : ℝ} (h : M.profile 0 < b)
    (bdd : ∀ q, M.profile q ≤ C) :
    Integrable (fun q ↦ max (M.profile q - b) 0) Lam := by
  let s := {q | b < M.profile q}
  have i : Integrable (s.indicator (fun _ ↦ max (C - b) 0)) Lam := by
    have f : Lam s < ⊤ :=
      Lam_finite (mem_of_superset ((M.continuous_profile.tendsto _) (ge_mem_nhds h))
        fun q m ↦ not_lt.mpr (show M.profile q ≤ b from m))
    exact (integrable_indicator_iff
      (measurableSet_lt measurable_const M.continuous_profile.measurable)).mpr
      (integrableOn_const f.ne)
  refine i.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right ..)]
  by_cases m : q ∈ s
  · rw [Set.indicator_of_mem m]
    exact max_le_max (sub_le_sub_right (bdd q) _) le_rfl
  · rw [Set.indicator_of_notMem m, max_le_iff]
    exact ⟨sub_nonpos.mpr (not_lt.mp m), le_rfl⟩

omit [Fintype I] in
private lemma mask_id (μ : Mask Plane I) :
    μ.map (Pair.mapX id) = μ := by
  have e (c : Clause Plane) : c.map (Pair.mapX id) = c := by
    rw [show (@Pair.mapX Plane Plane id) = id from rfl]
    cases c
    simp [Clause.map]
  exact Mask.ext (e _) (funext fun _ ↦ e _)

omit [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L] in
lemma Zoom.Interp.mask (z : Zoom ι) (c : ι → Base) (P : Page) (x : L → K)
    {r : ℝ} {A B C : Mask Plane I}
    (hA : A.Proper) (hB : B.Proper) (hC : C.Proper)
    (hi : Mask.Interp r A B C)
    (hc : ∀ j q, (C.clause j).profile q =
      (1-r) * (A.clause j).profile q + r * (B.clause j).profile q)
    (hp : ∀ q, C.profile q = (1-r) * A.profile q + r * B.profile q) :
    z.Interp r (z.mask c P A x) (z.mask c P B x) (z.mask c P C x) := by
  refine .of_forall fun i ↦ ?_
  have hb := Mask.interp_base (z.t i) hA hB hC (by positivity) hc hp
  have e := Mask.fac_interp (z.t i) x (f := id) (g := id) (h := id)
    (by simpa only [mask_id] using hi) hb
  have g : Isometry fun v : Plane ↦ P.place (v + (c i).plane) :=
    P.isometry.comp (isometry_add_right _)
  simpa only [Zoom.mask_apply,Mask.map_fac,id_eq] using e.isometry g

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
