module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Palette

/-!
# Rank properties on good bands

The rank measure of sector projectors, with explicit intensity for
root boxes, bounds for tilted slabs, and the leaf proportionality law.
Also detection by restrictions supported wholly to one side.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

lemma Rays.photometric (C : Context) : Photometric C := by
  exact Ribbon.Valid.photometric C

namespace Ribbon.Valid

open _root_.CategoryTheory CategoryTheory Time Rays Depth.RankCat Filter Topology

variable {C : Context} {X Y : Ribbon} {p p' : Nat.Primes}
    (hx : X.Valid C) (hy : Y.Valid C) (hp : X.ShortAt p)
    (k l : ℝ)

lemma bandPrism_over (s : Times) :
    ((hx.bandPrism hp k l).cut s).over (C.inBlock (X.axes C)) :=
  (photometric C).over hx hp k l s

lemma bandUnclip_over {s} (g : X.Clip Y s) :
    (hx.bandUnclip hy hp k l g).over (C.inBlock (X.axes C)) := by
  obtain ⟨f,h,o⟩ := hx.bandTrim_split_over hy p k l g.toShrink
  rw [hx.bandUnclip_eq hy hp k l g h]
  exact o.comp (hx.bandPrism_over hp k l s)

/-- Rank formula on root boxes. -/
lemma bandPrism_box {s : ℝ → Set ℝ} (hs : ∀ i ∈ X.leaves, (s i).OrdConnected) :
    rk ((hx.bandPrism hp k l).cut (X.rootBox s)) =
      X.brightness C k l * ∏ i ∈ X.leaves, (X.star.spoke i).inMass (s i) :=
  (photometric C).box hx hp k l hs

lemma bandPrism_interval {i} (hi : i ∈ X.leaves)
    {w : Set ℝ} (hw : w.OrdConnected) :
    rk ((hx.bandPrism hp k l).cut {t | t i - t X.star.root ∈ w}) =
      X.flare C k l i * (X.star.spoke i).inMass w := by
  rw [← X.rootBox_only hi w, (photometric C).box, X.exposure_only _ _ _ hi]
  intro j _
  split <;> infer_instance

/-- Tilted slab rank bound in terms of the density across the first
coordinate. The second may be another leaf or the root. -/
lemma bandPrism_Icc {i j} (hi : i ∈ X.leaves) (hj : j ∈ X.star.face)
    (ne : i ≠ j) {M : ℝ} (hM : ∀ g t, X.star.spoke i g t ≤ M)
    {a b : ℝ} (le : a ≤ b) :
    rk ((hx.bandPrism hp k l).cut {t | t i - t j ∈ Set.Icc a b}) ≤
      X.flare C k l i * M * (b - a) :=
  (photometric C).slab hx hp k l hi hj ne hM le

/-- Generic slab bound if there are uniform upper bounds for
densities and profile heights. -/
lemma bandPrism_slab {i j} (hi : i ∈ X.star.face) (hj : j ∈ X.star.face)
    (ne : i ≠ j) {L M : ℝ} (hL : ∀ i ∈ X.leaves, X.flare C k l i ≤ L)
    (hM : ∀ i ∈ X.leaves, ∀ g t, X.star.spoke i g t ≤ M)
    (a : ℝ) {ε : ℝ} (pos : 0 ≤ ε) :
    rk ((hx.bandPrism hp k l).cut (slab i j a ε)) ≤ L * M * (2 * ε) := by
  have h {i j} (hi : i ∈ X.leaves) (hj : j ∈ X.star.face) (ne : i ≠ j) (a : ℝ) :
      rk ((hx.bandPrism hp k l).cut (slab i j a ε)) ≤ L * M * (2 * ε) := by
    unfold slab
    refine (bandPrism_Icc _ _ _ _ hi hj ne (hM _ hi) (by linarith)).trans ?_
    have hm := ((X.star.spoke i 1).nonneg 0).trans (hM _ hi _ _)
    rw [show a + ε - (a - ε) = 2 * ε by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hL _ hi) hm) (by positivity)
  by_cases e : i = X.star.root
  · rw [show slab i j a ε = slab j i (-a) ε by
      ext; exact ⟨fun ⟨l,r⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨l,r⟩ => ⟨by linarith, by linarith⟩⟩]
    exact h (X.mem_leaves.mpr ⟨hj,e ▸ ne.symm⟩) hi ne.symm _
  · exact h (X.mem_leaves.mpr ⟨hi,e⟩) hj ne a

/-- Vanishing slab rank. -/
lemma bandPrism_thin {i j} (hi : i ∈ X.star.face) (hj : j ∈ X.star.face)
    (ne : i ≠ j) (a : ℝ) :
    Tendsto (fun ε => rk ((hx.bandPrism hp k l).cut (slab i j a ε))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L,hL⟩ := (X.leaves.finite_toSet.image (X.flare C k l)).bddAbove
  choose m hm using fun i : X.leaves => (hx.arithmetic _ (X.mem_leaves.mp i.property)).bound
  obtain ⟨M,hM⟩ := (Set.finite_range m).bddAbove
  have w : Tendsto (fun ε : ℝ => L * M * (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (this.const_mul 2).const_mul (L * M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
    (.of_forall fun _ => rk_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (pos : 0 < ε)
  exact bandPrism_slab _ _ _ _ hi hj ne (fun i hi => hL ⟨_, hi, rfl⟩)
    (fun i hi g t => (le_abs_self _).trans
      ((hm ⟨i,hi⟩ g t).trans (hM (Set.mem_range_self _)))) a pos.le

lemma bandPrism_free : (hx.bandPrism hp k l).Free := by
  intro U i hi j hj ne a f h
  rw [← rk_eq_zero]
  refine le_antisymm (ge_of_tendsto (bandPrism_thin hx hp k l hi hj ne a) ?_)
    (rk_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with ε pos
  exact le_trans (le_of_eq (congrArg rk (h ε pos).symm)) (rk_comp_le_right ..)

include hp

lemma finitePrism_free : (hx.finitePrism p).Free :=
  SectorProj.free_of_interval (hx.finitePrism_strict hp) (hx.bandPrism_free hp)

variable {k l} {s : Times}

/-- Detection by restrictions supported wholly to one side. -/
lemma bandTrim_detect {U}
    (f : U ⟶ (X.raysBand C p).B k l)
    (hs : IsSector X.star.face s)
    (h : ∀ {Y} (hy : Y.Valid C) (g : X.Shrink Y),
      Y.times ⊆ s ∨ Disjoint s Y.times → f ≫ hx.bandTrim hy p k l g = 0) :
    f = 0 := by
  exact hx.band_side hp f hs fun _ hy g _ d => h hy g (d.imp_right Set.disjoint_right.mpr)

lemma bandPrism_compare (hp' : Y.ShortAt p') {k' l'}
    (h : X.star.face ⊆ Y.star.face) {c : ℝ} (hc : 0 ≤ c)
    (boxes : ∀ s : ℝ → Set ℝ, (∀ i ∈ X.leaves, (s i).OrdConnected) →
      rk ((hy.bandPrism hp' k' l').cut (X.rootBox s)) =
        rk ((hx.bandPrism hp k l).cut (X.rootBox s)) * c)
    (hs : IsSector X.star.face s) :
    rk ((hy.bandPrism hp' k' l').cut s) =
      rk ((hx.bandPrism hp k l).cut s) * c :=
  (photometric C).compare hx hy hp hp' h hc boxes hs

variable (k l)

/-- Probability form of box rank, for boxes on only some leaves. -/
lemma bandPrism_partial {J : Finset ℝ} (hJ : J ⊆ X.leaves)
    {w : ℝ → Set ℝ} (hw : ∀ i ∈ J, (w i).OrdConnected) :
    rk ((hx.bandPrism hp k l).cut
        {t | ∀ i ∈ J, t i - t X.star.root ∈ w i}) =
      (X.density C * max (l-k) 0) *
        ∏ i ∈ J, (X.star.spoke i).inMass (w i) / (X.star.spoke i).mass := by
  let w' i := if i ∈ J then w i else Set.univ
  have ord (i) (_ : i ∈ X.leaves) : (w' i).OrdConnected := by
    by_cases h : i ∈ J
    · simpa [w', h] using hw _ h
    · rw [show w' i = _ from ite_eq_right h]
      infer_instance
  have e : {t | ∀ i ∈ J, t i - t X.star.root ∈ w i} = X.rootBox w' := by
    ext t
    constructor
    · intro h i _
      by_cases hi : i ∈ J
      · simpa [w', hi] using h i hi
      · simp [w', hi]
    · intro h i hi
      simpa [w', hi] using h i (hJ hi)
  rw [e, hx.bandPrism_box _ _ _ ord, ← hx.brightness_mass, mul_assoc]
  congr 1
  rw [← Finset.prod_sdiff hJ, ← Finset.prod_sdiff hJ (f := fun i => (X.star.spoke i).mass),
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [w', (Finset.mem_sdiff.mp hi).2]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [show w' i = _ from ite_eq_left hi]
    by_cases hz : (X.star.spoke i).mass = 0
    · rw [hz, zero_mul]
      exact le_antisymm ((Spoke.inMass_le ..).trans_eq hz) (Spoke.inMass_nonneg ..)
    · rw [mul_div_cancel₀ _ hz]

variable {k l}

/-- If spokes agree on the retained axes, nominal dimension scaling
is enough to check scaling of all retained sector ranks. -/
lemma bandPrism_density (hp' : Y.ShortAt p') {k' l'}
    (h : X.star.face ⊆ Y.star.face) (r : X.star.root = Y.star.root)
    (w : ∀ i ∈ X.leaves, X.star.spoke i = Y.star.spoke i)
    {c : ℝ} (hc : 0 ≤ c)
    (d : Y.density C * max (l'-k') 0 = X.density C * max (l-k) 0 * c)
    (hs : IsSector X.star.face s) :
    rk ((hy.bandPrism hp' k' l').cut s) =
      rk ((hx.bandPrism hp k l).cut s) * c := by
  refine bandPrism_compare hx hy hp hp' h hc ?_ hs
  intro v hv
  have h' : X.leaves ⊆ Y.leaves := by
    intro i hi
    obtain ⟨a,b⟩ := X.mem_leaves.mp hi
    exact Y.mem_leaves.mpr ⟨h a, r ▸ b⟩
  rw [rootBox, hx.bandPrism_partial _ _ _ Finset.Subset.rfl hv, r,
    hy.bandPrism_partial _ _ _ h' hv, d, mul_right_comm _ c]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by rw [w i hi]

variable (hp' : Y.ShortAt p) (k l)

/-- Nominal sprout scaling (the many-leaf law). -/
lemma bandPrism_sprout
    (h : X.star.face ⊆ Y.star.face) (r : X.star.root = Y.star.root)
    (w : ∀ i ∈ X.leaves, X.star.spoke i = Y.star.spoke i)
    (co : X.coeff = Y.coeff)
    (nx : ∀ i ∉ X.star.face, X.base i = C.R.ref)
    (ny : ∀ i ∉ Y.star.face, Y.base i = C.R.ref)
    (hs : IsSector X.star.face s) :
    rk ((hy.bandPrism hp' k l).cut s) =
      rk ((hx.bandPrism hp k l).cut s) *
        ∏ i ∈ Y.star.face \ X.star.face, (Y.star.spoke i).mass / C.R.b := by
  refine bandPrism_density hx hy hp hp' h r w
    (Finset.prod_nonneg fun _ _ => div_nonneg (Spoke.mass_nonneg _) C.R.b_pos.le) ?_ hs
  have h' : X.leaves ⊆ Y.leaves := by
    rw [leaves, leaves, r]; exact Finset.erase_subset_erase _ h
  have e : Y.leaves \ X.leaves = Y.star.face \ X.star.face := by
    ext i
    by_cases hi : i = X.star.root
    · subst i
      simp [leaves, ← r, X.star.root_mem]
    · simp [leaves, ← r, hi]
  rw [Y.density_nominal C ny, X.density_nominal C nx, co,
    Finset.prod_congr (s₁:=X.leaves) rfl
      (fun i hi => congrArg (fun z : Spoke => z.mass / C.R.b) (w i hi)),
    ← Finset.prod_sdiff h', e]
  ring

/-- The nominal leaf law. -/
lemma bandPrism_leaf {j} (h : Y.star.face = insert j X.star.face) (hj : j ∉ X.star.face)
    (r : X.star.root = Y.star.root)
    (w : ∀ i ∈ X.leaves, X.star.spoke i = Y.star.spoke i)
    (co : X.coeff = Y.coeff)
    (nx : ∀ i ∉ X.star.face, X.base i = C.R.ref)
    (ny : ∀ i ∉ Y.star.face, Y.base i = C.R.ref)
    (hs : IsSector X.star.face s) :
    rk ((hy.bandPrism hp' k l).cut s) =
      rk ((hx.bandPrism hp k l).cut s) * ((Y.star.spoke j).mass / C.R.b) := by
  rw [bandPrism_sprout hx hy hp k l hp' (by rw [h]; exact Finset.subset_insert ..)
    r w co nx ny hs]
  simp [h, hj]

/-- Leaf law with a nonstandard spectator width.
No condition on the bases on the face itself. -/
lemma bandPrism_activate {j} (h : Y.star.face = insert j X.star.face) (hj : j ∉ X.star.face)
    (r : X.star.root = Y.star.root)
    (w : ∀ i ∈ X.leaves, X.star.spoke i = Y.star.spoke i)
    (co : X.coeff = Y.coeff)
    (hw : ∀ i ∉ Y.star.face, X.width i = Y.width i) (pos : 0 < X.width j)
    (hs : IsSector X.star.face s) :
    rk ((hy.bandPrism hp' k l).cut s) =
      rk ((hx.bandPrism hp k l).cut s) * ((Y.star.spoke j).mass / X.width j) := by
  refine bandPrism_density hx hy hp hp' (by rw [h]; exact Finset.subset_insert ..)
    r w (div_nonneg (Spoke.mass_nonneg _) pos.le) ?_ hs
  let d := X.support C.R.ref ∪ Y.support C.R.ref
  have sx : X.axes C ⊆ d :=
    hx.coe_support.ge.trans (Finset.coe_subset.mpr Finset.subset_union_left)
  have sy : Y.axes C ⊆ d :=
    hy.coe_support.ge.trans (Finset.coe_subset.mpr Finset.subset_union_right)
  have jne : j ≠ X.star.root := ne_of_mem_of_not_mem X.star.root_mem hj |>.symm
  have jy : j ∈ Y.star.face := by simp [h]
  have jd : j ∈ d \ X.star.face := Finset.mem_sdiff.mpr
    ⟨sy ((Y.face_live C.R.ref) jy), hj⟩
  have yl : Y.leaves = insert j X.leaves := by
    ext i; by_cases e : i = j <;> simp [e, leaves, h, ← r, jne]
  have ds : (d \ X.star.face).erase j = d \ Y.star.face := by
    ext i; by_cases e : i = j <;> simp [e,h]
  rw [X.density_split C sx, Y.density_split C sy, yl,
    Finset.prod_insert (by simp [leaves,hj]),
    ← Finset.prod_erase_mul _ _ jd, ds, co,
    Finset.prod_congr (s₁:=X.leaves) rfl
      (fun i hi => congrArg (fun z : Spoke => z.mass / C.R.b) (w i hi)),
    Finset.prod_congr (s₁:=d \ Y.star.face) rfl
      (fun i hi => congrArg (· / C.R.b) (hw i (Finset.mem_sdiff.mp hi).2))]
  have algebra (A m b p q t u : ℝ) (hu : 0 < u) :
      A * (m / b * p) * q * t = A * p * (q * (u / b)) * t * (m / u) := by
    rw [← mul_div_assoc, eq_div_iff hu.ne']
    ring
  exact algebra _ _ _ _ _ _ _ pos

end Ribbon.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
