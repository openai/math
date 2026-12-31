module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Meridian patch calculations

Proof of `PatchTheory` for the compact meridian analysis (ADS
`ttorus` §6, especially “The mean equation”; also `tglide`
“Linear response to an interior source”). The same patch is
used across all four tori in the group.

Jet estimates for chart changes. Also geometric facts about the
thin tube; in particular we can glue lifts by detecting the image
of an infinitesimal box up to positive-valuation errors.
Finally we harvest these facts for three different tensor actions;
in particular, the source density action uses absolute determinant.

Internal to the Mer implementation. Import `Patch` for the interface.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix
open ZoomCalc hiding thin
open AxK T Filter
open Cal (D)
open T.Atlas.Geometry

variable [Request] [Design] [Block]

/-! ## Jet bounds

`Tuned` means analytic (as a germ), with prices through order one.
`Tuned₂` for through order two. Under coordinate changes of price
zero in all derivatives (from holomorphy and price bounds on
width-zero discs) we should be able to transfer these estimates with
no loss if the price sequence is nonincreasing.
-/

section
variable {n m : ℕ} {a b c : ℝ} {x : KV n}
  {E F : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  {f g : KV n → E}

lemma D_congr (e : f =ᶠ[nhdsZ x] g) (i) : D i f x = D i g x := difZ_congr e _

lemma D_germ (e : f =ᶠ[nhdsZ x] g) (i) : D i f =ᶠ[nhdsZ x] D i g :=
  (eventually_eventually_nhdsZ e).mono fun _ h => D_congr h i

lemma One.congr (h : One a b f x) (e : f =ᶠ[nhdsZ x] g) : One a b g x where
  bound := of_eventually_nhdsZ e ▸ h.bound
  der i := D_congr e i ▸ h.der i

lemma Two.congr (h : Two a b c f x) (e : f =ᶠ[nhdsZ x] g) : Two a b c g x where
  toOne := h.toOne.congr e
  der₂ i j := D_congr (D_germ e j) i ▸ h.der₂ i j

lemma One.extend (h : One a b f x) : ∃ c ≤ b, Two a b c f x := by
  obtain ⟨p, hp⟩ := exists_price (fun i j => D i (D j f) x)
  exact ⟨min b p, min_le_left .., h, (hp.mono (min_le_right b p))⟩

structure Tuned (a b : ℝ) (f : KV n → E) (x : KV n) : Prop extends One a b f x where
  hol : HolAt f x

structure Tuned₂ (a b c : ℝ) (f : KV n → E) (x : KV n) : Prop extends Two a b c f x where
  hol : HolAt f x

lemma Tuned.congr (h : Tuned a b f x) (e : f =ᶠ[nhdsZ x] g) : Tuned a b g x :=
  ⟨h.toOne.congr e, h.hol.congr e⟩

lemma Tuned₂.congr (h : Tuned₂ a b c f x) (e : f =ᶠ[nhdsZ x] g) : Tuned₂ a b c g x :=
  ⟨h.toTwo.congr e, h.hol.congr e⟩

omit [Cart E] in
lemma Tuned₂.short (h : Tuned₂ a b c f x) : Tuned a b f x :=
  ⟨h.toOne, h.hol⟩

variable [ArcTheory]

lemma holAt_D (h : HolAt f x) (i) : HolAt (D i f) x := h.holAt_difZ_const _

lemma Tuned₂.shift (h : Tuned₂ a b c f x) (i) : Tuned b c (D i f) x :=
  ⟨⟨h.der i, fun j => h.der₂ j i⟩, holAt_D h.hol i⟩

omit [Cart E] [ArcTheory] in
lemma tuned₂ (hf : HolAt f x) (hv : Price a (f x)) (h : ∀ i, Tuned b c (D i f) x) :
    Tuned₂ a b c f x :=
  ⟨⟨⟨hv, fun i => (h i).bound⟩, fun j i => (h i).der j⟩, hf⟩

lemma D_add (hf : HolAt f x) (hg : HolAt g x) (i) :
    D i (fun y => f y + g y) x = D i f x + D i g x := hf.difZ_add hg _

lemma D_linear (hf : HolAt f x) (L : E →ₗ[K] F) (i) :
    D i (fun y => L (f y)) x = L (D i f x) := hf.difZ_linear L _

lemma D_smul {r : KV n → K} (hr : HolAt r x) (hf : HolAt f x) (i) :
    D i (fun y => r y • f y) x = D i r x • f x + r x • D i f x := hr.difZ_smul hf _

omit [ArcTheory] in
lemma D_const (v : E) (i : Fin n) : D i (fun _ : KV n => v) = fun _ => 0 :=
  funext fun _ => difZ_const ..

omit [ArcTheory] in
lemma Tuned₂.const {v : E} (h : Price a v) : Tuned₂ a b c (fun _ => v) x := by
  refine tuned₂ (.const _) h fun i => ?_
  rw [D_const]
  exact ⟨⟨.zero, fun _ => by rw [D_const]; exact .zero⟩, .const _⟩

lemma Tuned.add (hf : Tuned a b f x) (hg : Tuned a b g x) :
    Tuned a b (fun y => f y + g y) x where
  hol := hf.hol.add hg.hol
  bound := hf.bound.add hg.bound
  der i := by rw [D_add hf.hol hg.hol]; exact (hf.der i).add (hg.der i)

lemma Tuned₂.add (hf : Tuned₂ a b c f x) (hg : Tuned₂ a b c g x) :
    Tuned₂ a b c (fun y => f y + g y) x := by
  refine tuned₂ (hf.hol.add hg.hol) (hf.bound.add hg.bound) fun i =>
    ((hf.shift i).add (hg.shift i)).congr ?_
  filter_upwards [hf.hol.eventually, hg.hol.eventually] with _ u v using (D_add u v i).symm

lemma Tuned.linear (hf : Tuned a b f x) (L : E →ₗ[K] F)
    (h : ∀ {r v}, Price r v → Price r (L v)) :
    Tuned a b (fun y => L (f y)) x where
  hol := hf.hol.linear L
  bound := h hf.bound
  der i := by rw [D_linear hf.hol]; exact h (hf.der i)

lemma Tuned₂.linear (hf : Tuned₂ a b c f x) (L : E →ₗ[K] F)
    (h : ∀ {r v}, Price r v → Price r (L v)) :
    Tuned₂ a b c (fun y => L (f y)) x := by
  refine tuned₂ (hf.hol.linear L) (h hf.bound) fun i => ((hf.shift i).linear L h).congr ?_
  exact hf.hol.eventually.mono fun _ u => (D_linear u L i).symm

section
variable {ι : Type} {s : Finset ι} {u : ι → KV n → E}

lemma Tuned.sum (h : ∀ i ∈ s, Tuned a b (u i) x) : Tuned a b (fun y => ∑ i ∈ s, u i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (Tuned₂.const (c := 0) .zero).short
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma Tuned₂.sum (h : ∀ i ∈ s, Tuned₂ a b c (u i) x) :
    Tuned₂ a b c (fun y => ∑ i ∈ s, u i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

end

variable {r : KV n → K} {a' b' c' p q t : ℝ}

lemma Tuned.smul (hr : Tuned a' b' r x) (hf : Tuned a b f x)
    (hp : p ≤ a'+a) (hu : q ≤ b'+a) (hv : q ≤ a'+b) :
    Tuned p q (fun y => r y • f y) x where
  hol := hr.hol.smul hf.hol
  bound := (hr.bound.smul hf.bound).mono hp
  der i := by
    rw [D_smul hr.hol hf.hol]
    exact (((hr.der i).smul hf.bound).mono hu).add ((hr.bound.smul (hf.der i)).mono hv)

lemma Tuned₂.smul (hr : Tuned₂ a' b' c' r x) (hf : Tuned₂ a b c f x)
    (hp : p ≤ a'+a) (hu : q ≤ b'+a) (hv : q ≤ a'+b)
    (h₁ : t ≤ c'+a) (h₂ : t ≤ b'+b) (h₃ : t ≤ a'+c) :
    Tuned₂ p q t (fun y => r y • f y) x := by
  refine tuned₂ (hr.hol.smul hf.hol) ((hr.bound.smul hf.bound).mono hp) fun i =>
    (((hr.shift i).smul hf.short hu h₁ h₂).add (hr.short.smul (hf.shift i) hv h₂ h₃)).congr ?_
  filter_upwards [hr.hol.eventually, hf.hol.eventually] with _ u v using (D_smul u v i).symm

lemma Tuned₂.neg (hf : Tuned₂ a b c f x) : Tuned₂ a b c (fun y => -f y) x :=
  hf.linear (-LinearMap.id) fun h => h.neg

lemma Tuned₂.sub (hf : Tuned₂ a b c f x) (hg : Tuned₂ a b c g x) :
    Tuned₂ a b c (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Tuned₂.coord (hf : Tuned₂ a b c f x) (i) :
    Tuned₂ a b c (fun y => Cart.coord (f y) i) x :=
  hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)
    (fun h => Cart.price_iff.mp h i)

/-- Holomorphic on the width-zero disc at x at cost zero. -/
structure Calm (f : KV n → E) (x : KV n) : Prop where
  hol : Hol f (disc 0 x)
  bound : ∀ y ∈ disc 0 x, Price 0 (f y)

omit [ArcTheory] [Cart E] [AddCommGroup E] [Module K E] in
lemma Calm.price (h : Calm f x) : Price 0 (f x) := h.bound x mem_disc_self

omit [ArcTheory] [Cart E] [AddCommGroup E] [Module K E] in
lemma Calm.atZ (h : Calm f x) : HolAt f x := ⟨_, h.hol⟩

lemma Calm.D (h : Calm f x) (i) : Calm (D i f) x where
  hol := h.hol.hol_difZ_const (.disc _ _) _
  bound _ hy := by
    have hv : Price 0 (Pi.single i 1 : KV n) := by
      intro j
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    simpa using! h.hol.price_difZ_disc h.bound hy hv

lemma Calm.tuned (h : Calm f x) : Tuned 0 0 f x :=
  ⟨⟨h.price, fun i => (h.D i).price⟩, h.atZ⟩

lemma Calm.tuned₂ (h : Calm f x) : Tuned₂ 0 0 0 f x :=
  Mer.tuned₂ h.atZ h.price (fun i => (h.D i).tuned)

lemma Calm.dist (h : Calm f x) {y z} (hy : y ∈ disc 0 x) (hz : z ∈ disc 0 x)
    (hp : Price a (y-z)) : Price a (f y - f z) := by
  simpa using h.hol.price_sub_disc h.bound hy hz hp

lemma Calm.disc_map (h : Calm f x) (ha : 0 ≤ a) :
    Set.MapsTo f (disc a x) (disc a (f x)) := by
  intro y hy
  obtain ⟨b, hb, hp⟩ := mem_disc.mp hy
  exact ⟨b, hb, h.dist (disc_anti ha hy) mem_disc_self hp⟩

/-- Width-zero change of coordinates; images may include large translations. -/
structure Steady (f : KV n → KV m) (x : KV n) : Prop where
  hol : Hol f (disc 0 x)
  maps {w} : 0 ≤ w → Set.MapsTo f (disc w x) (disc w (f x))

variable {z : KV n → KV m}

lemma Calm.steady (h : Calm z x) : Steady z x := ⟨h.hol, h.disc_map⟩

lemma Steady.D (h : Steady z x) (i) : Calm (D i z) x where
  hol := h.hol.hol_difZ_const (.disc _ _) _
  bound y hy := by
    have hc : Calm (fun y => z y - z x) x :=
      ⟨h.hol.sub (.const _), fun _ hy => (mem_disc.mp (h.maps le_rfl hy)).price⟩
    have hd := (hc.D i).bound y hy
    rwa [Cal.D_zoom, (h.hol.at_disc hy).difZ_sub (.const _), difZ_const, sub_zero] at hd

variable [Cal.ZoomTheory] {u : KV m → E}

lemma D_comp (hu : HolAt u (z x)) (hz : HolAt z x) (i) :
    D i (fun y => u (z y)) x = ∑ j, D i z x j • D j u (z x) :=
  (hu.difZ_comp hz _).trans (Cal.difZ_eq_sum_D hu _)

lemma Tuned.comp (hu : Tuned a b u (z x)) (hz : Steady z x) :
    Tuned a b (fun y => u (z y)) x where
  hol := hu.hol.comp ⟨_, hz.hol⟩
  bound := hu.bound
  der i := by
    rw [D_comp hu.hol ⟨_, hz.hol⟩]
    apply Price.sum
    intro j _
    simpa using ((hz.D i).price.apply j).smul (hu.der j)

lemma Tuned₂.comp (hu : Tuned₂ a b c u (z x)) (hz : Steady z x) (hc : c ≤ b) :
    Tuned₂ a b c (fun y => u (z y)) x := by
  have ht : HolAt z x := ⟨_, hz.hol⟩
  refine tuned₂ (hu.hol.comp ht) hu.bound fun i => Tuned.congr
    (f := fun y => ∑ j, D i z y j • D j u (z y)) (Tuned.sum fun j _ => ?_) ?_
  · exact Tuned.smul
      ((hz.D i).tuned.linear (LinearMap.proj j) (fun h => h.apply j))
      ((hu.shift j).comp hz) (by rw [zero_add]) (by rwa [zero_add]) (by rw [zero_add])
  · filter_upwards [ht.eventually, ht.contAtZ.tendsto.eventually hu.hol.eventually]
      with _ v w using (D_comp w v i).symm

omit [Cal.ZoomTheory] in
lemma Tuned₂.act (hf : Tuned₂ a b c f x) (hb : b ≤ a) (hc : c ≤ b)
    (L : KV n → E →ₗ[K] F)
    (h : ∀ {v}, Price 0 v → Calm (fun y => L y v) x) :
    Tuned₂ a b c (fun y => L y (f y)) x := by
  let := Fintype.ofFinite (Cart.Index E)
  have e : (fun y => L y (f y)) = fun y => ∑ i, Cart.coord (f y) i • L y (Cart.unit i) := by
    funext y
    simpa using congrArg (L y) (Cart.sum_coord (f y)).symm
  rw [e]
  apply Tuned₂.sum
  intro i _
  exact (hf.coord i).smul (h (Cart.price_unit i)).tuned₂ (by rw [add_zero])
    (by rw [add_zero]) (by rwa [add_zero]) (by rw [add_zero])
    (by rwa [add_zero]) (by rw [add_zero]; exact hc.trans hb)

end

/-! ## The thin tube -/

namespace PatchCalc

variable {x : KV 2} {p y : KV 4}

lemma cone_tube : cone ⊆ tube := by
  rintro y ⟨u, v⟩
  exact ⟨by simpa using u.shadows.add (Shadows.ofNat 3), v.shadows⟩

lemma tube_ann : tube ⊆ kSourceAnn := by
  intro y hy
  exact ⟨le_trans (by norm_num) (((Shadows.ofNat 8).div (.ofNat 3) (by norm_num)).lt
    hy.1 (by norm_num)).le,
    (hy.1.lt (Shadows.ofNat 4) (by norm_num)).le⟩

lemma tube_belt : tube ⊆ kBelt := by
  intro y hy
  exact .inl ⟨le_trans (by norm_num) (((Shadows.ofNat 8).div (.ofNat 3) (by norm_num)).lt
    hy.1 (by norm_num)).le,
    (hy.1.lt (Shadows.ofNat 5) (by norm_num)).le⟩

lemma stack_domain (c) (hx : x ∈ thin) : stack2 c x ∈ Atlas.domain := by
  change bot2 _ ∈ thin; rwa [bot2_stack2]

lemma atX_domain (hx : x ∈ thin) : atX x ∈ Atlas.domain := stack_domain _ hx

lemma stack_steady (c x) : Steady (stack2 c) x where
  hol := hol_stack2 (.const _) .id
  maps {w} _ y hy := by
    obtain ⟨q, hq, h⟩ := mem_disc.mp hy
    exact ⟨q, hq, by
      intro i
      fin_cases i
      · change Price _ (c 0 - c 0); rw [sub_self]; exact .zero
      · change Price _ (c 1 - c 1); rw [sub_self]; exact .zero
      · exact h.apply 0
      · exact h.apply 1⟩

lemma bot_steady (p) : Steady bot2 p where
  hol := hol_bot2 .id
  maps {w} _ v hv := by
    obtain ⟨q, hq, h⟩ := mem_disc.mp hv
    exact ⟨q, hq, by
      intro i
      fin_cases i
      · exact h.apply 2
      · exact h.apply 3⟩

lemma swap_swap (x) : swap (swap x) = x := ext2 rfl (neg_neg _)

lemma swap_price {a} (h : Price a x) : Price a (swap x) := by
  intro i
  fin_cases i
  · exact h.apply 0
  · exact (h.apply 1).neg

lemma swap_high {a} (h : High a x) : High a (swap x) :=
  let ⟨_, hq, h⟩ := h; ⟨_, hq, swap_price h⟩

lemma swap_thin (hx : x ∈ thin) : swap x ∈ thin := by
  change Shadows x 0 at hx
  exact Shadows.pi (by
    intro i
    fin_cases i
    · exact hx.apply 0
    · simpa using! (hx.apply 1).neg)

lemma swap_depth {a} (h : Depth x a) : Depth (swap x) a :=
  ⟨swap_price h.1, h.2.1, h.2.2.imp_left fun l u =>
    l (by simpa only [swap_swap] using swap_high u)⟩

variable [Atlas.Geometry]

lemma point_tube (hx : x ∈ thin) : point x ∈ tube := chart_maps (atX_domain hx)

lemma project_point (hx : x ∈ thin) : project (point x) = x :=
  (project_chart (atX_domain hx)).trans (bot2_stack2 ..)

lemma tube_disjoint (hy : y ∉ tube) : disc 0 y ⊆ tubeᶜ :=
  fun _ h hz => hy (tube_open hz (by rw [disc_eq h]; exact mem_disc_self))

lemma steady_chart (hp : p ∈ Atlas.domain) : Steady Atlas.chart p :=
  ⟨chart_hol hp, fun hw => (chart_disc hw hp).mapsTo⟩

lemma calm_project (hy : y ∈ tube) : Calm project y :=
  ⟨project_hol hy, fun _ h => Shadows.price (project_maps (tube_open hy h))⟩

lemma jacAt_exact (hy : y ∈ tube) : ExactPrice 0 (jacAt y).det := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [jacAt_chart hp]
  exact chartJac_det_exact hp

lemma jacAt_price (hy : y ∈ tube) : Price 0 (jacAt y) := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [jacAt_chart hp]
  exact (chartJac_limited hp).price

lemma point_lifts : LiftsOn point thin :=
  chart_lifts.comp (lifts_stack2 (.const _) .id) (fun _ => atX_domain)

lemma mark_eq (hy : y ∈ tube) [AxK.Theory] :
    srad y = Atlas.mer (project y) 0 ∧
    y 3 = Atlas.mer (project y) 0 * K.sin (Atlas.mer (project y) 1) := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [project_chart hp]
  refine ⟨srad_polar (polarDomain_subset (Atlas.polar_maps hp)), ?_⟩
  rw [Atlas.chart, polar_eq]
  rfl

/-- To glue lifts through the external cut at the boundary of the tube,
assume support in a smaller box uniformly in parameters. We can detect
a tube around this box (and also detect being outside the box), since
the tests use only lifted quantities and compact quantification. -/
lemma glue [AxK.Theory] {P R E S : Type} [Reps P R] [Reps E S] [Zero E]
    {U : Set P} {f : P × KV 4 → E} {r : K} (hr : Shadows r 0)
    (h : LiftsOn f (U ×ˢ tube))
    (hs : ∀ t ∈ U, ∀ y, f (t, y) ≠ 0 → y ∈ tube ∧ ∀ i, |project y i| ≤ r) :
    LiftsOn f (U ×ˢ Set.univ) := by
  let B := Set.Icc (-r) r
  have thin_box : ∀ a ∈ B, ∀ b ∈ B, vec2 a b ∈ thin := fun a ha b hb =>
    Shadows.pi (by
      intro i
      fin_cases i
      · exact hr.of_abs_le (abs_le.mpr ha)
      · exact hr.of_abs_le (abs_le.mpr hb))
  let mark (y : KV 4) := (srad y, y 3)
  let gap (z : ((P × KV 4) × K) × K) :=
    mark z.1.1.2 - mark (point (vec2 z.1.2 z.2))
  have hm : LiftsOn mark Set.univ := model_srad.lifts.pair (.apply .id 3)
  have hg : LiftsOn gap (((U ×ˢ Set.univ) ×ˢ B) ×ˢ B) :=
    (hm.comp LiftsOn.id.fst.fst.snd (fun _ _ => trivial)).sub
      (hm.comp (point_lifts.comp (LiftsOn.pi_iff.mpr (by
        intro i
        fin_cases i
        · exact LiftsOn.id.fst.snd
        · exact LiftsOn.id.snd))
        (fun _ hz => thin_box _ hz.1.2 _ hz.2)) (fun _ _ => trivial))
  apply LiftsOn.glue₂ ((DetectOn.high hg 0).exists_Icc.exists_Icc)
    ((DetectOn.ne hg (.const 0)).forall_Icc.forall_Icc)
  · intro z _
    exact or_iff_not_imp_left.mpr fun hn a ha b hb e =>
      hn ⟨a, ha, b, hb, by rw [e]; exact .zero⟩
  · refine h.mono ?_
    rintro ⟨t, y⟩ ⟨ht, a, ha, b, hb, hg⟩
    have htube := point_tube (thin_box a ha b hb)
    have sh := hg.shadows.add (htube.1.pair htube.2)
    change Shadows ((mark y - mark _) + mark _) _ at sh
    rw [sub_add_cancel, zero_add] at sh
    exact ⟨ht.1, sh.fst, sh.snd⟩
  · refine (LiftsOn.const 0).congr ?_
    rintro ⟨t, y⟩ ⟨ht, hne⟩
    symm
    by_contra hf
    obtain ⟨hy, hb⟩ := hs _ ht.1 y hf
    have hx := project_maps hy
    refine hne _ (abs_le.mp (hb 0)) _ (abs_le.mp (hb 1)) ?_
    obtain ⟨u, v⟩ := mark_eq hy
    obtain ⟨u', v'⟩ := mark_eq (point_tube hx)
    simp only [gap, vec2_eta, mark, u, v, u', v', project_point hx, sub_self]

end PatchCalc

/-! ## Depth and radius -/

namespace PatchCalc
open scoped RealArith

variable {x : KV 2} {y : KV 4} {q : ℝ}

lemma h_pos : 0 < hVal := by rarith [twice_εVal_lt_hVal, εVal_pos]

lemma depth (hx : x ∈ thin) : ∃ q ≥ (0:ℝ), Depth x q := by
  by_cases h : Price hVal x
  · exact ⟨_, h_pos.le, h, le_rfl, .inr rfl⟩
  have hp := Shadows.price hx
  obtain ⟨_, e⟩ := between hp (Low.of_not h)
  exact ⟨_, hp.le e.low, e.price, e.price.le (Low.of_not h), .inl e.low⟩

lemma depth_nonneg (hx : x ∈ thin) (hd : Depth x q) : 0 ≤ q :=
  hd.2.2.elim (Shadows.price hx).le (fun h => h.symm ▸ h_pos.le)

lemma y3_high {r t : K} (hr : ExactPrice 0 r) (ht : Shadows t 0) :
    High q (r * t.sin) ↔ High q t := by
  refine Iff.trans (b := High q t.sin) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · intro h; simpa [hr.ne_zero] using hr.inv.price.mul_high h
  · intro h; simpa using hr.price.mul_high h
  · intro h
    have h₀ : |t| < K.pi/2 :=
      ht.abs.lt (Shadows.pi_const.div (.ofNat 2) two_ne_zero)
        (by simpa using half_pos Real.pi_pos)
    have T := Reads.rep t
    have p := Shadows.pi_const.exactPrice Real.pi_ne_zero
    have p₂ : ExactPrice (0-0) (2/K.pi) := ((Shadows.ofNat 2).exactPrice (by norm_num)).div p
    have hk : |2 / K.pi * t| ≤ |t.sin| := by
      refine ((((Reads.ofNat 2).div Reads.pi_const p.ne_zero).mul T).abs).le T.sin.abs ?_
      filter_upwards [T.abs.ev_lt (Reads.pi_const.div (.ofNat 2) two_ne_zero) h₀] with i hi
      rw [abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
      exact Real.mul_abs_le_abs_sin hi.le
    simpa only [sub_self, neg_zero, zero_add, inv_mul_cancel_left₀ p₂.ne_zero]
      using p₂.inv.price.mul_high (h.of_abs_le hk)
  · intro h
    exact h.of_abs_le (by simpa using K.abs_sin_sub_sin_le t 0)

set_option exponentiation.threshold 4096 in
lemma s_big : 0.9 * hVal < sVal := by
  have h : 5 * s 300 < s 400 := by
    have g : 5 ≤ s 300 :=
      le_trans (le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by decide)))
        ((Slot.base_step _).le.trans (s_start (by decide)))
    calc
      _ ≤ (s 300)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ g
      _ ≤ (s 300)^(s 300+2^4096) := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) g)
        (le_trans (by decide : 2 ≤ 5) (g.trans (Nat.le_add_right ..)))
      _ < s 400 := (Slot.pow_step _).trans_le (s_step (by decide) (by decide) (by decide))
  have : 5 * (s 300 : ℝ) < s 400 := by exact_mod_cast h
  unfold sVal hVal εVal
  linarith only [this]

section
variable [Atlas.Geometry] [AxK.Theory]

lemma project_high (hy : y ∈ tube) (hn : 0 ≤ q) (hq : q ≤ 0.9 * hVal) :
    High q (project y) ↔ High q (srad y - 3) ∧ High q (y 3) := by
  have hx := project_maps hy
  have hm := mer_disc hn (show (0: KV 2) ∈ thin from Shadows.zero)
  have h : project y ∈ disc q 0 ↔ Atlas.mer (project y) ∈ disc q (Atlas.mer 0) := by
    refine ⟨fun hp => hm.mapsTo hp, fun hp => ?_⟩
    obtain ⟨x, hx', e⟩ := hm.surjOn hp
    have h0 : Shadows x 0 := thin_open Shadows.zero (disc_anti hn hx')
    rw [← Atlas.unmer_mer hx, ← e, Atlas.unmer_mer h0]
    exact hx'
  have sh := Atlas.mer_sh hx
  have hr : High q (Atlas.rad - 3) := by
    rw [Atlas.rad, add_sub_cancel_left]
    simpa using! ((Price.mon sVal).high (hq.trans_lt s_big)).mul_price (Price.real ridgeR)
  rw [mem_disc, sub_zero, mem_disc, Atlas.mer_zero] at h
  rw [h, high_pi_iff, (mark_eq hy).1, (mark_eq hy).2,
    y3_high ((sh.apply 0).exactPrice (by simp)) (sh.apply 1)]
  constructor
  · intro hp
    exact ⟨(hp 0).sub_trans hr, by simpa using hp 1⟩
  · rintro ⟨u, v⟩ i
    fin_cases i
    · exact u.sub_trans hr.sub_symm
    · simpa

lemma project_cone (hy : y ∈ tube) : High 0 (project y) ↔ y ∈ cone :=
  project_high hy le_rfl (mul_nonneg (by norm_num) h_pos.le)

end

private lemma high_add {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    High q (a+b) ↔ High q a ∧ High q b := by
  refine ⟨fun h => ⟨h.of_abs_le ?_, h.of_abs_le ?_⟩, fun h => h.1.add h.2⟩ <;>
    rw [abs_of_nonneg (add_nonneg ha hb)]
  · rw [abs_of_nonneg ha]; exact le_add_of_nonneg_right hb
  · rw [abs_of_nonneg hb]; exact le_add_of_nonneg_left ha

private lemma high_pow (a : K) : High (10*q) (a^10) ↔ High q a := by
  have e : (10 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
  rw [e]
  exact ⟨fun h => not_low_iff.mp fun l => l.pow 10 h,
    fun h => h.pow (by decide)⟩

lemma radius_high (y) :
    High (10*q) (radius10 hZ y) ↔
      q < 0.9 * hVal ∧ High q (srad y - 3) ∧ High q (y 3) := by
  have hz : 0 ≤ hZ := (mon_pos _).le
  have e : ExactPrice hVal hZ := .mon _
  rw [radius10, high_add, high_add, (e.pow 9).high_iff, high_pow, high_pow, and_assoc]
  · exact and_congr_left' (by push_cast; constructor <;> intro h <;> linarith only [h])
  all_goals positivity

variable [AxK.Theory]

lemma belt_price (hy : y ∈ kBelt) : Price 0 (srad y) := by
  rcases hy with h | h | h
  · exact (Price.ofNat 5).of_le (srad_nonneg y) h.2
  · have hc : Price 0 (2.4 : K) :=
      (Price.ofNat 5).of_le (by norm_num) (by norm_num)
    simpa using h.price.add hc
  · simpa using h.price.add (Price.ofNat 5)

lemma radius_price (hy : y ∈ kBelt) : Price 0 (radius10 hZ y) := by
  have hr := belt_price hy
  have hv : Price 0 (y 3) := (price_srad_iff.mp hr).apply 2
  have hz : Price 0 hZ := (Price.mon _).mono h_pos.le
  unfold radius10
  exact .add (.add (by simpa using hz.pow 9)
    (by simpa using (hr.sub (Price.ofNat 3)).pow 10)) (by simpa using hv.pow 10)

lemma away (hy : y ∈ kBelt) (hn : y ∉ cone) : ExactPrice 0 (radius10 hZ y) :=
  ⟨radius_price hy, fun h => hn (((radius_high (q:=0) y).mp (by simpa)).2)⟩

lemma project_depth [Atlas.Geometry] (hy : y ∈ tube) (h : Depth (project y) q) :
    ExactPrice (10 * min q (0.9 * hVal)) (radius10 hZ y) := by
  have ht : 0 ≤ min q (0.9*hVal) :=
    le_min (depth_nonneg (project_maps hy) h) (mul_nonneg (by norm_num) h_pos.le)
  constructor
  · refine Price.close fun r hr => ?_
    rcases le_total r 0 with u|u
    · exact (radius_price (tube_belt hy)).mono u
    have hn : 0 ≤ r/10 := by positivity
    obtain ⟨hq, hb⟩ := lt_min_iff.mp ((div_lt_iff₀' (by norm_num : (0:ℝ)<10)).mpr hr)
    have e : 10*(r/10) = r := by rarith
    rw [← e]
    exact ((radius_high y).mpr ⟨hb, (project_high hy hn hb.le).mp (h.1.high hq)⟩).price
  · intro hh
    obtain ⟨hb, hv⟩ := (radius_high y).mp hh
    have hl := (project_high hy ht hb.le).mpr hv
    have hq := (min_lt_iff.mp hb).resolve_right (lt_irrefl _)
    rw [min_eq_left hq.le] at hl
    exact h.2.2.elim (fun l => l hl) (fun e => by linarith only [e, hq, h_pos])

end PatchCalc

namespace PatchCalc

lemma slow : ∃ r : K, 0 < r ∧ Shadows r 0 ∧ ExactPrice 0 r := by
  have h := inv_pos.mpr K.logSize_pos
  refine ⟨_, h, shadows_zero_iff.mpr (fun ε he => ?_), by simpa using ExactPrice.logSize.inv⟩
  have hl := (Shadows.real ε).pos he
  have hg := K.real_lt_logSize ε⁻¹
  rw [map_inv₀] at hg
  rw [abs_of_pos h]
  simpa using one_div_lt_one_div_of_lt (inv_pos.mpr hl) hg

lemma interior {E : Type} [Zero E] {f : KV 2 → E}
    (h : ∀ x ∈ thin, f x ≠ 0 → High 0 x) : Interior f := by
  obtain ⟨r, hr, hs, he⟩ := slow
  refine ⟨r, hs, fun x hx hn i => ?_⟩
  exact (((high_pi_iff.mp (h x hx hn) i).abs_lt he.low).trans_eq (abs_of_pos hr)).le

end PatchCalc

/-! ## Tensor actions

To cover the three types (metric, gauge covector, source density),
we now derive the codec laws for an action with some abstract
properties. We use the pullback action, so e.g. the rotation law
uses the action of the *inverse* rotation matrix.
-/

namespace PatchCalc

abbrev Mat := KMat 4 4

structure Frame (A : Mat) : Prop where
  price : Price 0 A
  det : ExactPrice 0 A.det

variable {A : Mat}

lemma det_inv (B : Mat) : B⁻¹.det = B.det⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

lemma Frame.unit (h : Frame A) : IsUnit A.det := isUnit_iff_ne_zero.mpr h.det.ne_zero

lemma Frame.inv (h : Frame A) : Frame A⁻¹ where
  price := by simpa using h.price.matrix_invZ h.det.low
  det := by rw [det_inv]; simpa using h.det.inv

lemma flips : flipMat * flipMat = (1:Mat) := by
  simp only [flipMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  exact ext4 (by simp) (by simp) (by simp) (by simp)

lemma flip_t : flipMatᵀ = flipMat := Matrix.diagonal_transpose _

lemma flip_inv : flipMat⁻¹ = (flipMat : Mat) := Matrix.inv_eq_left_inv flips

lemma rev_inv [AxK.Theory] : revM⁻¹ = (revM : Mat) := Matrix.inv_eq_left_inv revM_mul_self

lemma atX_flip (x) : atX (swap x) = flipMat *ᵥ atX x := by
  funext i
  simp only [flipMat, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [atX, stack2, swap]

lemma lift_det {P R : Type} [Reps P R] {U : Set P} {J : P → Mat} (h : LiftsOn J U) :
    LiftsOn (fun y => (J y).det) U :=
  ⟨fun y => (h.model y).det, fun _ ha _ hx => (h.models ha hx).det⟩

lemma lift_inv {P R : Type} [Reps P R] {U : Set P} {J : P → Mat} (h : LiftsOn J U)
    (hf : ∀ y ∈ U, Frame (J y)) :
    LiftsOn (fun y => (J y)⁻¹) U :=
  ⟨fun y => (h.model y)⁻¹, fun _ ha _ hx => (h.models ha hx).inv_mat (hf _ ha).det.ne_zero⟩

structure Action (E : Type) [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    {R : Type} [Reps E R] where
  act : Mat → E →ₗ[K] E
  one : ∀ v, act 1 v = v
  mul : ∀ A B v, act (A*B) v = act B (act A v)
  price : ∀ {A v a}, Frame A → Price a v → Price a (act A v)
  hol {P : Type} [Arcs P] {U : Set P} {J : P → Mat} {f : P → E} :
    Hol J U → Hol f U → (∀ y ∈ U, Frame (J y)) →
    Hol (fun y => act (J y) (f y)) U
  lifts {P S : Type} [Reps P S] {U : Set P} {J : P → Mat} {f : P → E} :
    LiftsOn J U → LiftsOn f U → (∀ y ∈ U, Frame (J y)) →
    LiftsOn (fun y => act (J y) (f y)) U

namespace Action

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]
    (d : Action E)
    {f : KV 2 → E} {g : KV 4 → E}
    {x : KV 2} {y p : KV 4} {w : ℝ}

/-- The field in full chart coordinates. -/
def full (d : Action E) (g : KV 4 → E) : KV 4 → E :=
  fun p => d.act (Atlas.chartJac p) (g (Atlas.chart p))

def get (d : Action E) (g : KV 4 → E) : KV 2 → E :=
  fun x => d.full g (atX x)

def put (d : Action E) (f : KV 2 → E) : KV 4 → E :=
  tube.indicator fun y => d.act (jacAt y)⁻¹ (f (project y))

def Toric (d : Action E) (g : KV 4 → E) : Prop :=
  ∀ y ∈ tube, StationaryAt g y ∧ ∀ z, g (rot z y) = d.act (rotM z)⁻¹ (g y)

lemma put_eq (hy : y ∈ tube) :
    d.put f y = d.act (jacAt y)⁻¹ (f (project y)) :=
  Set.indicator_of_mem hy _

lemma put_off (hy : y ∉ tube) : d.put f y = 0 :=
  Set.indicator_of_notMem hy _

variable [Atlas.Geometry]

lemma chart_frame (hp : p ∈ Atlas.domain) : Frame (Atlas.chartJac p) :=
  ⟨(chartJac_limited hp).price, chartJac_det_exact hp⟩

lemma frame (hy : y ∈ tube) : Frame (jacAt y) :=
  ⟨jacAt_price hy, jacAt_exact hy⟩

lemma round (f) : Set.EqOn (d.get (d.put f)) f thin := by
  intro x hx
  have hp := atX_domain hx
  rw [get, full, d.put_eq (chart_maps hp), project_chart hp,
    show bot2 (atX x) = x from bot2_stack2 .., jacAt_chart hp, ← d.mul,
    Matrix.nonsing_inv_mul _ (chart_frame hp).unit, d.one]

omit [Atlas.Geometry] in
lemma decompose (p) : ∃ t z, p = atX (bot2 p) + Atlas.step t z := by
  let q := Atlas.frame *ᵥ top2 p
  refine ⟨q 0, q 1, ?_⟩
  rw [Atlas.step, vec2_eta]
  unfold q
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ Atlas.frame_det_unit, Matrix.one_mulVec]
  apply ext4 <;> simp [atX, top2, bot2, stack2]

lemma full_eq [AxK.Theory] (hg : d.Toric g) (hp : p ∈ Atlas.domain) :
    d.full g p = d.get g (bot2 p) := by
  obtain ⟨t, z, e⟩ := decompose p
  have hy := chart_maps (atX_domain hp)
  nth_rw 1 [e]
  have hu : IsUnit (rotM z).det := by rw [det_rotM]; exact isUnit_one
  rw [full, chartJac_step, chart_step, (hg _ (tube_shiftT t hy)).2, (hg _ hy).1,
    ← d.mul, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rfl

lemma get_eq [AxK.Theory] (hg : d.Toric g) (hy : y ∈ tube) :
    d.get g (project y) = d.act (jacAt y) (g y) := by
  obtain ⟨p, hp, rfl⟩ := chart_surj hy
  rw [project_chart hp, jacAt_chart hp, ← d.full_eq hg hp]; rfl

lemma back [AxK.Theory] (hg : d.Toric g) : Set.EqOn (d.put (d.get g)) g tube := by
  intro y hy
  rw [d.put_eq hy, d.get_eq hg hy, ← d.mul, Matrix.mul_nonsing_inv _ (frame hy).unit, d.one]

lemma get_flip [AxK.Theory]
    (hg : ∀ y ∈ tube, g (rev y) = d.act revM (g y)) (hx : x ∈ thin) :
    d.get g (swap x) = d.act flipMat (d.get g x) := by
  unfold get full
  rw [atX_flip, chart_flip, chartJac_flip, hg _ (chart_maps (atX_domain hx)), ← d.mul, ← d.mul]
  rw [← mul_assoc, ← mul_assoc, revM_mul_self, one_mul]

variable (f) in
lemma put_time [AxK.Theory] (y) : StationaryAt (d.put f) y := by
  intro t
  by_cases hy : y ∈ tube
  · rw [d.put_eq (tube_shiftT t hy), jacAt_shiftT hy, project_shiftT hy, d.put_eq hy]
  · rw [d.put_off _, d.put_off hy]
    intro h
    exact hy (by simpa only [← shiftT_add, neg_add_cancel, shiftT_zero] using tube_shiftT (-t) h)

variable (f) in
lemma put_rot [AxK.Theory] (y z) :
    d.put f (rot z y) = d.act (rotM z)⁻¹ (d.put f y) := by
  by_cases hy : y ∈ tube
  · rw [d.put_eq (tube_rot z hy), jacAt_rot hy, project_rot hy, d.put_eq hy,
      Matrix.mul_inv_rev, d.mul]
  · rw [d.put_off _, d.put_off hy, map_zero]
    exact fun h => hy (by simpa only [rot_neg_rot] using tube_rot (-z) h)

lemma put_flip [AxK.Theory] (hf : ∀ x ∈ thin, f (swap x) = d.act flipMat (f x)) (y) :
    d.put f (rev y) = d.act revM (d.put f y) := by
  by_cases hy : y ∈ tube
  · rw [d.put_eq (tube_rev hy), jacAt_rev hy, project_rev hy, d.put_eq hy, hf _ (project_maps hy),
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, rev_inv, flip_inv, ← d.mul, ← mul_assoc, flips,
      one_mul, d.mul]
  · rw [d.put_off _, d.put_off hy, map_zero]
    exact fun h => hy (by simpa only [rev_rev] using tube_rev h)

variable (f) in
omit [Atlas.Geometry] in
lemma put_support : Function.support (d.put f) ⊆ kSourceAnn :=
  fun _ h => tube_ann (by_contra fun hy => h (d.put_off hy))

lemma get_lifts (hg : LiftsOn g tube) : LiftsOn (d.get g) thin :=
  d.lifts (chartJac_lifts.comp (lifts_stack2 (.const _) .id) (fun _ => atX_domain))
    (hg.comp point_lifts (fun _ => point_tube))
    (fun _ hx => chart_frame (atX_domain hx))

lemma lifts_param [AxK.Theory] {P S : Type} [Reps P S] {U : Set P} {f : P → KV 2 → E} {r : K}
    (hr : Shadows r 0)
    (hs : ∀ t ∈ U, ∀ x ∈ thin, f t x ≠ 0 → ∀ i, |x i| ≤ r)
    (hf : LiftsOn (Function.uncurry f) (U ×ˢ thin)) :
    LiftsOn (Function.uncurry (d.put ∘ f)) (U ×ˢ Set.univ) := by
  have hj := lift_inv jacAt_lifts (fun _ => frame)
  refine glue hr ?_ ?_
  · exact (d.lifts (hj.comp LiftsOn.id.snd (fun _ h => h.2))
      (hf.comp (LiftsOn.id.fst.pair (project_lifts.comp LiftsOn.id.snd (fun _ h => h.2)))
        (fun _ h => ⟨h.1, project_maps h.2⟩)) (fun _ h => (frame h.2).inv)).congr
      (fun _ h => (d.put_eq h.2).symm)
  · intro t ht y hn
    have hy : y ∈ tube := by_contra fun h => hn (d.put_off h)
    refine ⟨hy, hs _ ht _ (project_maps hy) (fun e => hn ?_)⟩
    change d.put (f t) y = 0
    rw [d.put_eq hy, e, map_zero]

lemma put_lifts [AxK.Theory] (hf : LiftsOn f thin) (hs : Interior f) :
    Lifts (d.put f) :=
  let ⟨_, hr, h⟩ := hs
  without_expected_type (d.lifts_param (U := (Set.univ : Set K)) (f := fun _ => f) hr (fun _ _ => h)
    (hf.comp LiftsOn.id.snd (fun _ h => h.2))).comp ((LiftsOn.const (U := Set.univ) 0).pair .id)
    (fun _ _ => ⟨trivial, trivial⟩)

lemma full_hol (hw : 0 ≤ w) (hp : p ∈ Atlas.domain)
    (hg : Hol g (disc w (Atlas.chart p))) : Hol (d.full g) (disc w p) :=
  d.hol ((chartJac_hol hp).mono (disc_anti hw))
    (hg.comp ((chart_hol hp).mono (disc_anti hw)) ((steady_chart hp).maps hw))
    (fun _ h => chart_frame (domain_open hp (disc_anti hw h)))

lemma get_hol (hw : 0 ≤ w) (hx : x ∈ thin) (hg : Hol g (disc w (point x))) :
    Hol (d.get g) (disc w x) :=
  (d.full_hol hw (atX_domain hx) hg).comp (hol_stack2 (.const _) .id) ((stack_steady _ x).maps hw)

lemma get_at (hx : x ∈ thin) (hg : HolAt g (point x)) : HolAt (d.get g) x :=
  let ⟨w, h⟩ := hg
  ⟨max 0 w, d.get_hol (le_max_left ..) hx (h.mono (disc_anti (le_max_right ..)))⟩

variable [ArcTheory]

lemma jacAt_inv_hol (hy : y ∈ tube) : Hol (fun z => (jacAt z)⁻¹) (disc 0 y) :=
  (jacAt_hol hy).matrix_invZ (fun _ h => (frame (tube_open hy h)).det)

lemma put_hol (hw : 0 ≤ w) (hf : ∀ x ∈ thin, Hol f (disc w x)) (y) :
    Hol (d.put f) (disc w y) := by
  by_cases hy : y ∈ tube
  · have hs : disc w y ⊆ tube := (disc_anti hw).trans (tube_open hy)
    have hz := (calm_project hy).steady
    exact (d.hol ((jacAt_inv_hol hy).mono (disc_anti hw))
      ((hf _ (project_maps hy)).comp (hz.hol.mono (disc_anti hw)) (hz.maps hw))
      (fun _ h => (frame (hs h)).inv)).congr (fun _ h => (d.put_eq (hs h)).symm)
  · exact (Hol.const _).congr fun _ h => (d.put_off (tube_disjoint hy (disc_anti hw h))).symm

variable [Cart E] {a b c : ℝ}

omit [Atlas.Geometry] in
lemma act_tuned {n : ℕ} {x : KV n} {u : KV n → E} {J : KV n → Mat}
    (hb : b ≤ a) (hc : c ≤ b) (hu : Tuned₂ a b c u x)
    (hj : Hol J (disc 0 x)) (hf : ∀ y ∈ disc 0 x, Frame (J y)) :
    Tuned₂ a b c (fun y => d.act (J y) (u y)) x :=
  hu.act hb hc (fun y => d.act (J y)) (fun hv =>
    ⟨d.hol hj (.const _) hf, fun _ h => d.price (hf _ h) hv⟩)

variable [AxK.Theory] [Cal.ZoomTheory]

lemma two (ht : d.Toric g) (hg : ∀ y ∈ tube, HolAt g y) (hy : y ∈ tube)
    (hb : b ≤ a) (hc : c ≤ b) :
    Two a b c (d.get g) (project y) ↔ Two a b c g y := by
  constructor
  · intro h
    have hx := project_maps hy
    have h' : Tuned₂ a b c (d.get g) (project y) :=
      ⟨h, d.get_at hx (hg _ (point_tube hx))⟩
    have h'' := d.act_tuned hb hc (h'.comp (calm_project hy).steady hc)
      (jacAt_inv_hol hy) (fun _ h => (frame (tube_open hy h)).inv)
    refine h''.toTwo.congr ?_
    filter_upwards [disc_mem_nhdsZ 0] with z hz
    exact (d.put_eq (tube_open hy hz)).symm.trans (d.back ht (tube_open hy hz))
  · intro h
    obtain ⟨p, hp, rfl⟩ := chart_surj hy
    rw [project_chart hp]
    have h' : Tuned₂ a b c g (Atlas.chart p) := ⟨h, hg _ hy⟩
    have h'' : Tuned₂ a b c (d.full g) (stack2 (top2 p) (bot2 p)) := by
      rw [stack2_eta]
      exact d.act_tuned hb hc (h'.comp (steady_chart hp) hc) (chartJac_hol hp)
        (fun _ h => chart_frame (domain_open hp h))
    refine (h''.comp (stack_steady _ _) hc).toTwo.congr ?_
    filter_upwards [disc_mem_nhdsZ 0] with x hx
    rw [d.full_eq ht (stack_domain _ (thin_open hp hx)), bot2_stack2]

lemma codec {toric} (h : ∀ g, toric g → d.Toric g) :
    Codec d.get d.put toric where
  round := d.round
  back hg := d.back (h _ hg)
  bound hg _ hy _ := by
    constructor
    · intro u
      rw [← d.back (h _ hg) hy, d.put_eq hy]
      exact d.price (frame hy).inv u
    · intro u
      rw [d.get_eq (h _ hg) hy]
      exact d.price (frame hy) u
  two ht hg _ hy _ _ _ hb hc := d.two (h _ ht) hg hy hb hc
  one ht hg _ hy _ _ hb := by
    constructor <;> intro u <;> obtain ⟨_, hc, hu⟩ := u.extend
    · exact ((d.two (h _ ht) hg hy hb hc).mp hu).toOne
    · exact ((d.two (h _ ht) hg hy hb hc).mpr hu).toOne
  put_lifts := d.lifts_param

end Action

/-! ## Three actions -/

lemma lift_t {P R : Type} [Reps P R] {U : Set P} {J : P → Mat} (h : LiftsOn J U) :
    LiftsOn (fun y => (J y)ᵀ) U :=
  ⟨fun y => (h.model y)ᵀ, fun _ ha _ hx i j => h.models ha hx j i⟩

lemma price_t {p : ℝ} (h : Price p A) : Price p Aᵀ := fun i j => h j i

lemma conj_symm {v : Mat} (h : v.IsSymm) (B : Mat) : (Bᵀ * v * B).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, h.eq,
    Matrix.transpose_transpose, mul_assoc]

def G : Action Mat where
  act A :=
    { toFun := fun v => Aᵀ * v * A
      map_add' := by simp [mul_add, add_mul]
      map_smul' := by simp }
  one v := by change (1:Mat)ᵀ * _ * _ = _; simp
  mul A B v := by simp [Matrix.transpose_mul, mul_assoc]
  price hf hv := by simpa using! ((price_t hf.price).matMul hv).matMul hf.price
  hol h g _ := (h.transposeZ.matMulZ g).matMulZ h
  lifts h g _ := ((lift_t h).matMul g).matMul h

def H : Action (KV 4) where
  act A := Aᵀ.toLin'
  one v := by simp
  mul A B v := by simp
  price hf hv := by simpa using! (price_t hf.price).mulVec hv
  hol h g _ := h.transposeZ.mulVecZ g
  lifts h g _ := (lift_t h).mulVec g

lemma hol_abs [ArcTheory] {P : Type} [Arcs P] {U : Set P} {u : P → K}
    (h : Hol u U) (he : ∀ y ∈ U, ExactPrice 0 (u y)) :
    Hol (fun y => |u y|) U := by
  intro f hf hs
  have ha := h hf hs
  have h0 := he _ (hs zero_mem_delta)
  have hn (t) (ht : t ∈ delta) :=
    (ha.high_sub (fun t ht => (he _ (hs ht)).price) ht zero_mem_delta).abs_lt h0.low
  rcases le_total 0 (u (f 0)) with hv|hv
  · refine ha.congr fun t ht => (abs_of_pos ?_).symm
    have e := hn t ht
    rw [abs_of_nonneg hv] at e
    simpa using lt_sub_iff_add_lt.mp (abs_lt.mp e).1
  · refine ha.neg.congr fun t ht => (abs_of_neg ?_).symm
    have e := hn t ht
    rw [abs_of_nonpos hv] at e
    simpa using sub_lt_iff_lt_add.mp (abs_lt.mp e).2

def S [ArcTheory] : Action Mat where
  act A :=
    { toFun := fun v => |A.det| • (A⁻¹ * v * (A⁻¹)ᵀ)
      map_add' := by simp [mul_add, add_mul, smul_add]
      map_smul' := by
        intro r v
        rw [mul_smul_comm, smul_mul_assoc]
        exact smul_comm .. }
  one v := by simp
  mul A B v := by
    simp [Matrix.det_mul, Matrix.mul_inv_rev, mul_assoc, abs_mul, smul_smul]
  price hf hv := by
    have h := hf.inv.price
    simpa using! hf.det.price.abs.smul ((h.matMul hv).matMul (price_t h))
  hol h g hf := by
    have hd := fun y hy => (hf y hy).det
    have hi := h.matrix_invZ hd
    exact (hol_abs h.detZ hd).smul ((hi.matMulZ g).matMulZ hi.transposeZ)
  lifts h g hf := by
    have hi := lift_inv h hf
    exact (lift_det h).abs.smul ((hi.matMul g).matMul (lift_t hi))

structure MEquiv (d : Action Mat) : Prop where
  orth (A : Mat) (h : A⁻¹ = Aᵀ) (hd : |A.det| = 1) (v) :
    d.act A v = Aᵀ * v * A
  symm (A : Mat) {v : Mat} : v.IsSymm → (d.act A v).IsSymm

lemma equiv_G : MEquiv G where
  orth _ _ _ _ := rfl
  symm A _ h := conj_symm h A

lemma equiv_S [ArcTheory] : MEquiv S where
  orth A h hd v := by
    change |A.det| • (A⁻¹ * v * (A⁻¹)ᵀ) = _
    rw [h, hd, Matrix.transpose_transpose, one_smul]
  symm A {v} h := by
    change (|A.det| • (A⁻¹ * v * (A⁻¹)ᵀ)).IsSymm
    have g := conj_symm h (A⁻¹)ᵀ
    rw [Matrix.transpose_transpose] at g
    exact g.smul _

lemma flip_det : (flipMat : Mat).det = -1 := by
  simp [flipMat, Fin.prod_univ_four]

lemma MEquiv.flip_act {d} (h : MEquiv d) (v) : d.act flipMat v = switch v := by
  rw [h.orth _ (by rw [flip_inv, flip_t]) (by simp [flip_det]), flip_t]
  rfl

variable [AxK.Theory]

lemma rot_inv (z) : (rotM z)⁻¹ = (rotM z : Mat)ᵀ :=
  Matrix.inv_eq_left_inv (by rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero])

lemma H_rot (z v) : H.act (rotM z)⁻¹ v = rotM z *ᵥ v := by
  change ((rotM z)⁻¹)ᵀ *ᵥ _ = _
  rw [rot_inv, Matrix.transpose_transpose]

lemma H_rev (v) : H.act revM v = revM *ᵥ v :=
  congrArg (· *ᵥ v) transpose_revM

omit [AxK.Theory] in
lemma H_flip (v) : H.act flipMat v = flipMat *ᵥ v :=
  congrArg (· *ᵥ v) flip_t

lemma toric_H {g} (hg : ToricV g) : H.Toric g :=
  fun _ hy => ⟨(hg _ hy).1, fun z => by rw [H_rot, (hg _ hy).2 z]⟩

namespace MEquiv

variable {d} (h : MEquiv d)
include h

lemma rev_act (v) : d.act revM v = revM * v * revM := by
  rw [h.orth _ (by rw [rev_inv, transpose_revM]) (by simp [det_revM]), transpose_revM]

lemma rot_act (z v) : d.act (rotM z)⁻¹ v = rotM z * v * (rotM z)ᵀ := by
  rw [rot_inv, transpose_rotM, h.orth _ (rot_inv _) (by simp [det_rotM]), transpose_rotM, neg_neg]

lemma toric {g} (hg : ToricM g) : d.Toric g :=
  fun _ hy => ⟨(hg _ hy).time, fun z => by rw [h.rot_act, (hg _ hy).axial z]⟩

variable [Atlas.Geometry]

lemma patch {w g} (hw : 0 ≤ w) (hg : LocalM w g) : Patch w (d.get g) where
  lifts := d.get_lifts hg.lifts
  hol _ hx := d.get_hol hw hx (hg.hol _ (point_tube hx))
  symm _ hx := h.symm _ (hg.symm _ (point_tube hx))
  rev _ hx := by
    rw [d.get_flip _ hx, h.flip_act]
    exact fun _ hy => (hg.rev _ hy).trans (h.rev_act _).symm

lemma source [ArcTheory] {w f} (hw : 0 ≤ w) (hf : Patch w f) (hs : Interior f) :
    KSourceM w (d.put f) where
  lifts := d.put_lifts hf.lifts hs
  hol := d.put_hol hw hf.hol
  symm y := by
    by_cases hy : y ∈ tube
    · rw [d.put_eq hy]
      exact h.symm _ (hf.symm _ (project_maps hy))
    · rw [d.put_off hy]; rfl
  toric y := ⟨d.put_time f y, fun z => (d.put_rot ..).trans (h.rot_act ..)⟩
  rev y := (d.put_flip (fun _ hx => (hf.rev _ hx).trans (h.flip_act _).symm) y).trans
    (h.rev_act _)
  support := d.put_support f

end MEquiv

omit [AxK.Theory] in
lemma source_local {w f} (h : KSourceM w f) : LocalM w f where
  lifts := h.lifts.mono (Set.subset_univ _)
  toric _ _ := h.toric _
  hol _ _ := h.hol _
  symm _ _ := h.symm _
  rev _ _ := h.rev _

variable [Atlas.Geometry]

omit [AxK.Theory] in
lemma put_S [ArcTheory] : S.put = injectS := by
  funext f y
  by_cases hy : y ∈ tube
  · rw [S.put_eq hy, injectS, Set.indicator_of_mem hy]
    change |(jacAt y)⁻¹.det| • (((jacAt y)⁻¹)⁻¹ * _ * _) = _
    rw [det_inv, abs_inv, Matrix.nonsing_inv_nonsing_inv _ (Action.frame hy).unit]
  · rw [S.put_off hy, injectS, Set.indicator_of_notMem hy]

theorem patch_theory [ArcTheory] [Cal.ZoomTheory] : PatchTheory where
  codecG := G.codec (fun _ => equiv_G.toric)
  codecS := by rw [← put_S]; exact S.codec (fun _ => equiv_S.toric)
  codecH := H.codec (fun _ => toric_H)
  patchG := equiv_G.patch
  patchS hw h := equiv_S.patch hw (source_local h)
  patchH {w g} hw h := show PatchV w (H.get g) from {
    lifts := H.get_lifts (h.lifts.mono (Set.subset_univ _))
    hol := fun _ hx => H.get_hol hw hx (h.hol _)
    rev := fun _ hx => (H.get_flip (fun _ _ => (h.rev _).trans (H_rev _).symm) hx).trans
      (H_flip _) }
  sourceG := equiv_G.source
  sourceS hw hf hs := by rw [← put_S]; exact equiv_S.source hw hf hs
  sourceH {w f} hw hf hs := show KSourceV w (H.put f) from {
    lifts := H.put_lifts hf.lifts hs
    hol := H.put_hol hw hf.hol
    time := H.put_time f
    axial := fun z y => (H.put_rot ..).trans (H_rot z _)
    rev := fun y => (H.put_flip (fun _ hx => (hf.rev _ hx).trans (H_flip _).symm) y).trans
      (H_rev _)
    support := H.put_support f }
  cone_tube := cone_tube
  tube_ann := tube_ann
  tube_belt := tube_belt
  interior := interior
  depth := depth
  project_depth := project_depth
  project_cone := project_cone
  away := away

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Mer.PatchCalc.patch_theory

end PatchCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer
