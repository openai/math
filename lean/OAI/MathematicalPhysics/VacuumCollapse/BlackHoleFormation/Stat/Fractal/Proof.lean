module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Blocks
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal.Lower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Interval spectrum from block pressure

Glue the size statement by countable covers and bi-Lipschitz changes.
On arcs we retain only the first sample coordinate: the admissibility
criterion forces even this projection to be locally bi-Lipschitz.
The residual assertion follows from realization in every open subset
and the Gδ nature
of hitting an endpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open scoped StableAttractors.Price
open Law Machine

section

def OnBox (M : Machine) (P : Profile) : Prop :=
  ∀ (a : M.state) {e : ℝ} {I J : Set ℝ},
    Layer e J → I ⊆ Icc 0 1 → IsOpen I → I.Nonempty →
    P.Sizes e (I ×ˢ J) (fun x => M.cluster a x.1)

def level (k : Kind) (P : Profile) (e : ℝ) (A : Set (Set ℝ)) :=
  match k with
  | .h => P.haus e A
  | .p => P.pack e A

variable {M : Machine} {P : Profile} {k : Kind} {e : ℝ} {V : Set ℝ}

/-! ## Cutting the profile

Above the claimed dimension, apply upper pressure in a neighborhood of
a compact **sublevel** of the curve, so we need no hypothesis on even
the closure of the family of intervals. Below it, it suffices of course
to take one interval from the family.
-/

variable {A : Set (Set ℝ)} {z : ℝ}

lemma uncast {x y : ℝ} (h : ENNReal.ofReal x < ENNReal.ofReal y) : x < y :=
  lt_of_not_ge fun he => h.not_ge (ENNReal.ofReal_le_ofReal he)

lemma below {t : ℝ} (h : level k P e A < ENNReal.ofReal t) (hV : V ∈ A) :
    test k V (fun c => P.curve c < t - e) := by
  cases k with
  | h =>
    obtain ⟨c, hc⟩ := iInf_lt_iff.mp ((le_iSup₂ V hV).trans_lt h)
    obtain ⟨hc, h⟩ := iInf_lt_iff.mp hc
    exact ⟨_, hc, lt_sub_iff_add_lt'.mpr (uncast h)⟩
  | p =>
    exact fun c hc => lt_sub_iff_add_lt'.mpr (uncast
      ((le_iSup₂ c hc).trans_lt ((le_iSup₂ V hV).trans_lt h)))

lemma above {t : ℝ} (h : ENNReal.ofReal t < level k P e A) :
    ∃ V ∈ A, test k.dual V (fun c => t - e < P.curve c) := by
  cases k
  all_goals
    obtain ⟨V, h⟩ := lt_iSup_iff.mp h
    obtain ⟨hV, h⟩ := lt_iSup_iff.mp h
    refine ⟨_, hV, ?_⟩
  · exact fun c hc => sub_lt_iff_lt_add'.mpr (uncast (h.trans_le (iInf₂_le c hc)))
  · obtain ⟨c, h⟩ := lt_iSup_iff.mp h
    obtain ⟨hc, h⟩ := lt_iSup_iff.mp h
    exact ⟨_, hc, sub_lt_iff_lt_add'.mpr (uncast h)⟩

theorem onBox (g : P.Good z) (b : M.Blocks P) :
    OnBox M P := by
  intro a e I J hJ hI op ne A hA allow
  obtain ⟨V, hV⟩ := hA
  have hXV := allow V hV
  let S := {x ∈ I | M.cluster a x ∈ A}
  have eq : {x ∈ I ×ˢ J | M.cluster a x.1 ∈ A} = S ×ˢ J :=
    ext fun _ => and_assoc.trans ((and_congr_right' and_comm).trans and_assoc.symm)
  rw [eq]
  have sub {V} (hV : V ∈ A) : {x ∈ I | M.cluster a x = V} ⊆ S :=
    fun _ hx => ⟨hx.1, hx.2.symm ▸ hV⟩
  constructor
  · have ok : test Kind.h.dual V (fun c => -1 < P.curve c) :=
      fun c hc => neg_one_lt_zero.trans_le (g.range (hXV.2.2.2 hc)).1
    exact ((lower b a hJ hI op ne hXV ok).1.mono (sub hV)).prod hJ.nonempty
  suffices ∀ k, dim k (S ×ˢ J) = level k P e A from ⟨this .h, this .p⟩
  intro k
  apply le_antisymm
  · by_contra! bad
    obtain ⟨r, hr, h, hd⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
    obtain ⟨s, _, hs, h⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨_, hc, hc'⟩ := (below hs hV).witness hXV.1
    have sr := sub_lt_sub_right (uncast h) e
    have h0 := ((g.range (hXV.2.2.2 hc)).1.trans hc'.le).trans sr.le
    have cp : IsCompact (P.band ∩ P.curve ⁻¹' Iic (s-e)) :=
      isCompact_Icc.of_isClosed_subset
        (g.continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        inter_subset_left
    rw [← add_sub_cancel e r] at hd
    exact hd.not_ge (upper (a := a) b h0 (by rwa [add_sub_cancel]) hJ (fun _ hx => hI hx.1)
      cp inter_subset_left (fun _ hc => lt_of_le_of_lt hc.2 sr)
      (fun x hx => (below hs hx.2).mono
        (fun _ hc hc' => ⟨(allow _ hx.2).2.2.2 hc, hc'.le⟩)))
  · by_contra! bad
    obtain ⟨r, _, hd, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
    obtain ⟨_, hv, ok⟩ := above hr
    rw [← add_sub_cancel e r] at hd
    exact hd.not_ge ((lower b a hJ hI op ne (allow _ hv) ok).2.trans
      (dim_mono _ (prod_mono (sub hv) Subset.rfl)))

end

/-! ## Transferring from sample coordinates -/

local notation "Y" => Fin 2 → ℝ

variable {M : Machine} {P : Profile} {e : ℝ}
  {K : Y → Set ℝ} {D U : Set Y}

variable {X : Type} [MetricSpace X]

lemma sizes {S : Set X} {K : X → Set ℝ} : P.Sizes e S K ↔
    ∀ A : Set (Set ℝ), A.Nonempty → (∀ V ∈ A, P.allowed V) →
      {x ∈ S | K x ∈ A}.Nonempty ∧
      ∀ k, dim k {x ∈ S | K x ∈ A} = level k P e A := by
  constructor
  · intro h A ne allow
    obtain ⟨h, hh, hp⟩ := h A ne allow
    exact ⟨h, fun | .h => hh | .p => hp⟩
  · intro h A ne allow
    obtain ⟨h, eq⟩ := h A ne allow
    exact ⟨h, eq .h, eq .p⟩

lemma pieces [SecondCountableTopology X] {S : Set X} {p : Set X → Prop}
    (h : ∀ x ∈ S, ∃ T ⊆ S, IsOpen T ∧ x ∈ T ∧ p T) :
    ∃ (ι : Type) (_ : Countable ι) (T : ι → Set X),
      (∀ i, T i ⊆ S) ∧ S ⊆ ⋃ i, T i ∧ ∀ i, p (T i) := by
  choose T sub op mem hp using fun x : S => h x x.2
  obtain ⟨t, ct, eq⟩ := TopologicalSpace.isOpen_iUnion_countable T op
  refine ⟨t, ct.to_subtype, fun i => T i, fun i => sub i, ?_, fun i => hp i⟩
  rw [iUnion_subtype, eq]
  exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem _⟩

lemma glue [SecondCountableTopology X] {S : Set X} (hne : S.Nonempty) (γ : X → Y)
    (h : ∀ x ∈ S, ∃ T ⊆ S, IsOpen T ∧ x ∈ T ∧ P.Sizes e (γ '' T) K) :
    P.Sizes e (γ '' S) K := by
  obtain ⟨ι, _, T, sub, cover, sizesT⟩ := pieces h
  refine sizes.mpr fun A ne allow => ?_
  have size i := sizes.mp (sizesT i) A ne allow
  obtain ⟨_, hx⟩ := hne
  obtain ⟨j, -⟩ := mem_iUnion.mp (cover hx)
  have le : {y ∈ γ '' T j | K y ∈ A} ⊆ {y ∈ γ '' S | K y ∈ A} :=
    fun _ hy => ⟨image_mono (sub j) hy.1, hy.2⟩
  refine ⟨(size j).1.mono le, fun k => le_antisymm ?_
    (((size j).2 k).ge.trans (dim_mono k le))⟩
  refine dim_union_le ?_ (fun i => ((size i).2 k).le)
  rintro _ ⟨⟨_, hx, rfl⟩, hy⟩
  obtain ⟨i, hx⟩ := mem_iUnion.mp (cover hx)
  exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ hx, hy⟩

lemma inverse {N : ℝ≥0} {f : Y → X}
    (anti : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ N * dist (f x) (f y)) :
    ∃ g, LeftInvOn g f U ∧ LipschitzOnWith N g (f '' U) := by
  have inj : InjOn f U := by
    intro x hx y hy h
    have := anti x hx y hy
    rw [h, dist_self, mul_zero] at this
    exact dist_eq_zero.mp (this.antisymm dist_nonneg)
  have inv := inj.leftInvOn_invFunOn
  have lip : LipschitzOnWith N (Function.invFunOn f U) (f '' U) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [inv hx, inv hy]
    exact anti x hx y hy
  exact ⟨_, inv, lip⟩

lemma dim_match {L N : ℝ≥0} {f : Y → X}
    (hf : LipschitzOnWith L f U)
    (anti : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ N * dist (f x) (f y)) (k) :
    dim k U = dim k (f '' U) := by
  apply le_antisymm _ (dim_image_le hf)
  obtain ⟨_, inv, lip⟩ := inverse anti
  exact (dim_mono k inv.image_image.ge).trans (dim_image_le lip)

lemma transfer {L N : ℝ≥0} {f : Y → X} {S T : Set X} {F : X → Set ℝ}
    (hf : LipschitzOnWith L f U)
    (anti : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ N * dist (f x) (f y))
    (label : ∀ x ∈ U, K x = F (f x))
    (s : P.Sizes e S F) (lo : S ⊆ f '' U) (hi : f '' U ⊆ T) (t : P.Sizes e T F) :
    P.Sizes e U K := by
  refine sizes.mpr fun A ne allow => ?_
  have sub : {x ∈ S | F x ∈ A} ⊆ f '' {x ∈ U | K x ∈ A} := by
    rintro _ ⟨hy, hy'⟩
    obtain ⟨x, hx, rfl⟩ := lo hy
    exact ⟨x, ⟨hx, by rwa [label x hx]⟩, rfl⟩
  obtain ⟨hne, eqS⟩ := sizes.mp s A ne allow
  have eqT := (sizes.mp t A ne allow).2
  refine ⟨(hne.mono sub).of_image, fun k => ?_⟩
  refine (dim_match (hf.mono (fun _ hx => hx.1)) (fun x hx y hy => anti x hx.1 y hy.1) k).trans
    (le_antisymm ((dim_mono k ?_).trans (eqT k).le) ((eqS k).ge.trans (dim_mono k sub)))
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨hi (mem_image_of_mem _ hx), by rwa [← label x hx]⟩

lemma rectangle {W : Set Y} {ξ : Y → ℝ × ℝ} (patch : Patch W ξ) (op : IsOpen U)
    {x : Y} (hx : x ∈ U) (hx' : x ∈ W) :
    ∃ T ⊆ U ∩ W, IsOpen T ∧ x ∈ T ∧ ∃ r > 0,
      ξ '' T = ball (ξ x).1 r ×ˢ ball (ξ x).2 r := by
  have img : ξ '' (U ∩ W) ∈ 𝓝 (ξ x) := by
    rw [← patch.here x hx']
    exact image_mem_map (inter_mem (op.mem_nhds hx) (patch.op.mem_nhds hx'))
  obtain ⟨r, hr, hin⟩ := Metric.mem_nhds_iff.mp img
  obtain ⟨_, lip⟩ := patch.lip
  let B := ball (ξ x) r
  let T := (U ∩ W) ∩ ξ ⁻¹' B
  have opT : IsOpen T :=
    (lip.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (op.inter patch.op) isOpen_ball
  refine ⟨T, inter_subset_left, opT, ⟨⟨hx, hx'⟩, mem_ball_self hr⟩, r, hr, ?_⟩
  rw [image_inter_preimage, ball_prod_same]
  exact inter_eq_self_of_subset_right hin

def Charts (M : Machine) (D : Set Y) (K : Y → Set ℝ) : Prop :=
  ∀ x ∈ D, ∃ (a : M.state) (U : Set Y) (ξ : Y → ℝ × ℝ),
    x ∈ U ∧ Patch U ξ ∧
    ContDiffAt ℝ 1 (fun z => (ξ z).2) x ∧
    ∀ y ∈ U, (ξ y).1 ∈ Ioo 0 1 ∧ K y = M.cluster a (ξ y).1

lemma on_open (box : OnBox M P) (chart : Charts M D K)
    (U : Set Y) (sub : U ⊆ D) (op : IsOpen U) (ne : U.Nonempty) : P.Sizes 1 U K := by
  rw [← image_id U]
  refine glue ne id ?_
  intro x hx
  obtain ⟨a, W, ξ, hx', patch, _, label⟩ := chart x (sub hx)
  obtain ⟨T, incl, opT, hx, r, hr, eq⟩ := rectangle patch op hx hx'
  refine ⟨T, incl.trans inter_subset_left, opT, hx, ?_⟩
  have incl := incl.trans inter_subset_right
  rw [image_id]
  obtain ⟨_, lip⟩ := patch.lip
  obtain ⟨_, anti⟩ := patch.anti
  have base : ball (ξ x).1 r ⊆ Icc 0 1 := by
    intro z hz
    obtain ⟨y, hy, he⟩ := eq.ge (show (z, (ξ x).2) ∈ _ from ⟨hz, mem_ball_self hr⟩)
    have := (label y (incl hy)).1
    rw [he] at this
    exact Ioo_subset_Icc_self this
  have s := box a (layer_one (ξ x).2 hr) base isOpen_ball ⟨_, mem_ball_self hr⟩
  exact transfer (lip.mono incl) (fun y hy z hz => anti y (incl hy) z (incl hz))
    (fun y hy => (label y (incl hy)).2) s eq.ge eq.le s

lemma singleton_level (s : P.Sizes 1 U K) {c : ℝ} (hc : c ∈ P.band) :
    ∃ y ∈ U, K y = {c} := by
  have allow : ∀ V ∈ ({{c}} : Set (Set ℝ)), P.allowed V := by
    rintro _ rfl
    exact ⟨singleton_nonempty _, isCompact_singleton, isPreconnected_singleton,
      singleton_subset_iff.mpr hc⟩
  exact (s _ (singleton_nonempty _) allow).1

/-! ## Residual full band -/

/-- Reads need not be continuous. But at a fixed time they are locally
constant up to a bounded error, by the finite closed cover by tiles. -/
lemma near_visit {a : M.state} {c x ε : ℝ}
    (hc : c ∈ M.cluster a x) (hε : 0 < ε) (N : ℕ) :
    ∀ᶠ y in 𝓝 x, y ∈ Icc 0 1 → ∃ n ≥ N, M.read a n y / n ∈ ball c ε := by
  obtain ⟨n, h, hN, hn, hn'⟩ := ((mapClusterPt_iff_frequently.mp hc _
    (ball_mem_nhds c (half_pos hε))).and_eventually ((eventually_ge_atTop N).and
      ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (4 * M.C / ε)))))).exists
  have same : ∀ᶠ y in 𝓝 x, ∀ w ∈ M.tiles a n, y ∈ w.cell → x ∈ w.cell := by
    refine ((M.tiles a n).finite_toSet.eventually_all).mpr (fun w _ => ?_)
    by_cases hx : x ∈ w.cell
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(show IsClosed w.cell from isClosed_Icc).isOpen_compl.mem_nhds hx]
        with y hy hym
      exact (hy hym).elim
  filter_upwards [same] with y same hy
  obtain ⟨_, hw, hw'⟩ := M.covers a n hy
  refine ⟨n, hN, ?_⟩
  rw [mem_ball, Real.dist_eq] at h ⊢
  price only [read_close hw hw', read_close hw (same _ hw hw'), h, hn,
    (div_le_iff₀ hε).mp hn']

lemma residual_local (p : Y → Prop)
    (h : ∀ x ∈ D, ∃ T ⊆ D, IsOpen T ∧ x ∈ T ∧ ∀ᶠ y in residual Y, y ∈ T → p y) :
    ∀ᶠ y in residual Y, y ∈ D → p y := by
  obtain ⟨ι, _, T, _, cover, res⟩ := pieces h
  have all : ∀ᶠ y in residual Y, ∀ i, y ∈ T i → p y := eventually_countable_forall.mpr res
  filter_upwards [all] with y hy hy'
  obtain ⟨i, hy'⟩ := mem_iUnion.mp (cover hy')
  exact hy i hy'

lemma reaches (box : OnBox M P) (chart : Charts M D K) (op : IsOpen D)
    {c : ℝ} (hc : c ∈ P.band) : ∀ᶠ y in residual Y, y ∈ D → c ∈ K y := by
  apply residual_local
  intro x hx
  obtain ⟨a, U, ξ, hx', patch, _, label⟩ := chart x hx
  refine ⟨D ∩ U, inter_subset_left, op.inter patch.op, ⟨hx, hx'⟩, ?_⟩
  obtain ⟨ε, _, pos, small⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let visit N y := y ∈ D ∩ U → ∃ n ≥ N, M.read a n (ξ y).1 / n ∈ ball c (ε N)
  suffices ∀ᶠ y in residual Y, ∀ N, visit N y by
    filter_upwards [this] with y hy hy'
    rw [(label y hy'.2).2]
    refine mapClusterPt_iff_frequently.mpr fun s hs => frequently_atTop.mpr fun N => ?_
    obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop N).and (small.eventually (ge_mem_nhds hδ))).exists
    obtain ⟨_, hn, hv⟩ := hy j hy'
    exact ⟨_, hj.trans hn, sub (ball_subset_ball hj' hv)⟩
  refine eventually_countable_forall.mpr fun N => mem_of_superset
    (residual_of_dense_open isOpen_interior (dense_iff_inter_open.mpr ?_)) interior_subset
  intro W hW ne
  by_cases h : ((D ∩ U) ∩ W).Nonempty
  · obtain ⟨y, ⟨⟨_, hy⟩, hyw⟩, eq⟩ := singleton_level (on_open box chart _ (fun _ hy => hy.1.1)
      ((op.inter patch.op).inter hW) h) hc
    have reach : c ∈ M.cluster a (ξ y).1 := by
      rw [← (label y hy).2, eq]; exact rfl
    refine ⟨y, hyw, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hc : ContinuousAt ξ y := (patch.here y hy).le
    exact (hc.fst.eventually (near_visit reach (pos N) N)).mono fun z hz hz' =>
      hz (Ioo_subset_Icc_self (label z hz'.2).1)
  · obtain ⟨_, hy⟩ := ne
    have sub : W ⊆ {z | visit N z} := fun z hz hz' => (h ⟨z, hz', hz⟩).elim
    exact ⟨_, hy, interior_maximal sub hW hy⟩

/-! ## Arcs -/

def homogeneous (C : Set Y) : Prop := ∀ v ∈ C, ∀ r : ℝ, r ≠ 0 → r • v ∈ C

lemma cone {f : Y → ℝ} {x : Y} {L : Y →L[ℝ] ℝ}
    (h : HasStrictFDerivAt f L x) (A : ℝ≥0) :
    ∃ U ∈ 𝓝 x, ∃ C : Set Y, IsOpen C ∧ C.Nonempty ∧ 0 ∉ C ∧ homogeneous C ∧
      ∀ y ∈ U, ∀ z ∈ U, y-z ∈ C → A * dist (f y) (f z) < dist y z := by
  let ε := 1 / (2 * (A + 1 : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have e := h.isLittleO.bound hε
  rw [nhds_prod_eq] at e
  obtain ⟨_, hU, est⟩ := mem_prod_same_iff.mp e
  refine ⟨_, hU, {v | ‖L v‖ < ε * ‖v‖},
    isOpen_lt L.continuous.norm (continuous_const.mul continuous_norm),
    ?_, by simp, ?_, ?_⟩
  · have ker : L.toLinearMap.ker ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_fintype_fun_eq_card])
    obtain ⟨v, hv, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
    exact ⟨v, show ‖L v‖ < _ from by
      rw [show L v = 0 from hv, norm_zero]; exact mul_pos hε (norm_pos_iff.mpr nz)⟩
  · intro v hv r hr
    rw [mem_ofPred, map_smul, norm_smul, norm_smul, mul_left_comm ε]
    exact mul_lt_mul_of_pos_left hv (norm_pos_iff.mpr hr)
  · intro y hy z hz hc
    rw [mem_ofPred] at hc
    have lt : dist (f y) (f z) < ε * ‖y-z‖ + ε * ‖y-z‖ := by
      rw [dist_eq_norm]
      exact (norm_le_norm_sub_add _ _).trans_lt
        (add_lt_add_of_le_of_lt (@est (y,z) ⟨hy, hz⟩) hc)
    rw [dist_eq_norm y]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) dist_nonneg)
    refine (mul_lt_mul_of_pos_left lt (by positivity)).trans_eq ?_
    unfold ε
    rw [← two_mul, ← mul_assoc, mul_comm _ 2, ← mul_assoc, mul_one_div_cancel
      (by positivity), one_mul]

lemma first_le (x y : ℝ × ℝ) : dist x.1 y.1 ≤ dist x y := by
  rw [Prod.dist_eq]; exact le_max_left ..

lemma horizontal (box : OnBox M P) {ξ : Y → ℝ × ℝ} {a : M.state}
    (patch : Patch U ξ)
    (label : ∀ y ∈ U, (ξ y).1 ∈ Ioo 0 1 ∧ K y = M.cluster a (ξ y).1)
    {S : Set Y} (sub : S ⊆ U) (conn : IsPreconnected S) (ne : S.Nontrivial)
    {N : ℝ≥0}
    (anti : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ N * dist (ξ y).1 (ξ z).1) :
    P.Sizes 0 S K := by
  obtain ⟨L, lip⟩ := patch.lip
  let g y := (ξ y).1
  obtain ⟨_, inv, _⟩ := inverse anti
  have inj : InjOn g S := inv.injOn
  obtain ⟨l, hl, u, hu, lt⟩ := (ne.image_of_injOn inj).exists_lt
  have lo : Ioo l u ⊆ g '' S :=
    Ioo_subset_Icc_self.trans ((conn.image _ (lip.continuousOn.mono sub).fst).Icc_subset hl hu)
  have hi : g '' S ⊆ Ioo 0 1 := image_subset_iff.mpr fun y hy => (label y (sub hy)).1
  let f y := (g y, (0 : ℝ))
  have same (y z) : dist (f y) (f z) = dist (ξ y).1 (ξ z).1 := by
    rw [Prod.dist_eq]
    exact max_eq_left ((dist_self (0 : ℝ)).le.trans dist_nonneg)
  have lip' : LipschitzOnWith L f S := .of_dist_le_mul fun y hy z hz =>
    ((same y z).le.trans (first_le _ _)).trans (lip.dist_le_mul y (sub hy) z (sub hz))
  refine transfer (N := N) lip' ?_ (fun y hy => (label y (sub hy)).2)
    (box a layer_zero ((lo.trans hi).trans Ioo_subset_Icc_self) isOpen_Ioo (nonempty_Ioo.mpr lt))
    ?_ ?_ (box a layer_zero Ioo_subset_Icc_self isOpen_Ioo (nonempty_Ioo.mpr one_pos))
  · intro y hy z hz
    rw [same]
    exact anti y hy z hz
  · rintro ⟨x, z⟩ ⟨hx, hz⟩
    obtain ⟨y, hy, rfl⟩ := lo hx
    exact ⟨y, hy, Prod.ext rfl (mem_singleton_iff.mp hz).symm⟩
  · exact image_subset_iff.mpr fun y hy => ⟨(label y (sub hy)).1, rfl⟩

/-- On any connected set where K is constant, so is every label.
Indeed otherwise, the interval of label values would give a nonempty
open set on which K is constant. -/
lemma label_rigid (box : OnBox M P) (chart : Charts M D K) (gap : P.lo < P.hi)
    (sub : U ⊆ D) {f : Y → ℝ} (lab : Profile.Label K U f)
    {S : Set Y} (incl : S ⊆ U) (conn : IsPreconnected S)
    {c : Set ℝ} (const : ∀ y ∈ S, K y = c) :
    (f '' S).Subsingleton := by
  obtain ⟨op, ⟨_, lip⟩, eq⟩ := lab
  by_contra h
  obtain ⟨l, hl, u, hu, lt⟩ := (not_subsingleton_iff.mp h).exists_lt
  have iv : Ioo l u ⊆ f '' S := Ioo_subset_Icc_self.trans
    ((conn.image f (lip.continuousOn.mono incl)).Icc_subset hl hu)
  let W := U ∩ f ⁻¹' Ioo l u
  have ne : W.Nonempty := by
    obtain ⟨_, hx⟩ := nonempty_Ioo.mpr lt
    obtain ⟨_, hy, rfl⟩ := iv hx
    exact ⟨_, incl hy, hx⟩
  have sizes := on_open box chart W (inter_subset_left.trans sub)
    (lip.continuousOn.isOpen_inter_preimage op isOpen_Ioo) ne
  have all (v) (hv : v ∈ P.band) : ({v} : Set ℝ) = c := by
    obtain ⟨y, ⟨hy, hy'⟩, he⟩ := singleton_level sizes hv
    obtain ⟨z, hz, he'⟩ := iv hy'
    rw [← he, eq y hy z (incl hz) he'.symm, const z hz]
  exact gap.ne (singleton_injective ((all P.lo ⟨le_rfl, gap.le⟩).trans
    (all P.hi ⟨gap.le, le_rfl⟩).symm))

/-- Any label is locally Lipschitz with respect to horizontal distance. -/
lemma control (box : OnBox M P) (chart : Charts M D K) (gap : P.lo < P.hi)
    (sub : U ⊆ D) {f : Y → ℝ} (lab : Profile.Label K U f)
    {W : Set Y} {ξ : Y → ℝ × ℝ} (patch : Patch W ξ)
    {H : ℝ → Set ℝ} (eq : ∀ y ∈ W, K y = H (ξ y).1)
    {x : Y} (hx : x ∈ U) (hx' : x ∈ W) :
    ∃ T ∈ 𝓝 x, T ⊆ W ∧ ∃ N : ℝ≥0,
      ∀ y ∈ T, ∀ z ∈ T, dist (f y) (f z) ≤ N * dist (ξ y).1 (ξ z).1 := by
  obtain ⟨T, incl, op, hx, r, _, rect⟩ := rectangle patch lab.1 hx hx'
  have left := incl.trans inter_subset_left
  have right := incl.trans inter_subset_right
  obtain ⟨L, lip⟩ := lab.2.1
  obtain ⟨A, anti⟩ := patch.anti
  obtain ⟨g, inv, cont⟩ := inverse anti
  refine ⟨T, op.mem_nhds hx, right, L * A, fun y hy z hz => ?_⟩
  have py := rect.le (mem_image_of_mem _ hy)
  have pz := rect.le (mem_image_of_mem _ hz)
  let V := {(ξ y).1} ×ˢ ball (ξ x).2 r
  have vsub : V ⊆ ξ '' T :=
    (prod_mono (singleton_subset_iff.mpr py.1) Subset.rfl).trans rect.ge
  -- K is constant on this vertical segment through y.
  have conn : IsPreconnected (g '' V) :=
    (isPreconnected_singleton.prod (convex_ball _ _).isPreconnected).image _
      (cont.continuousOn.mono (vsub.trans (image_mono right)))
  have inside : g '' V ⊆ T := (image_mono vsub).trans (inv.mono right).image_image.le
  have rigid : (f '' (g '' V)).Subsingleton := by
    apply label_rigid box chart gap sub lab (inside.trans left) conn (c := H (ξ y).1)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, rfl⟩ := vsub hp
    rw [inv (right hw), eq w (right hw), mem_singleton_iff.mp hp.1]
  let p := ((ξ y).1, (ξ z).2)
  have gp : g p ∈ g '' V := mem_image_of_mem _ ⟨rfl, pz.2⟩
  have gy : y ∈ g '' V := ⟨_, ⟨rfl, py.2⟩, inv (right hy)⟩
  rw [rigid (mem_image_of_mem _ gy) (mem_image_of_mem _ gp),
    NNReal.coe_mul, mul_assoc]
  apply (lip.dist_le_mul _ (left (inside gp)) _ (left hz)).trans
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  have hp : p ∈ ξ '' T := vsub ⟨rfl, pz.2⟩
  have bound := cont.dist_le_mul p (image_mono right hp) _ (mem_image_of_mem _ (right hz))
  have exact_dist : dist p (ξ z) = dist (ξ y).1 (ξ z).1 := by
    rw [Prod.dist_eq]
    exact max_eq_left ((dist_self _).le.trans dist_nonneg)
  rwa [inv (right hz), exact_dist] at bound

lemma spectrum (box : OnBox M P) (chart : Charts M D K)
    (b : M.Blocks P) (op : IsOpen D) (range : P.lo < P.hi) : P.Spectrum D K := by
  have within x (hx : x ∈ D) : P.allowed (K x) := by
    obtain ⟨_, _, _, hx', _, _, label⟩ := chart x hx
    rw [(label x hx').2]
    exact b.within _ _ (Ioo_subset_Icc_self (label x hx').1)
  refine ⟨within, ?_, on_open box chart, ?_, ?_⟩
  · filter_upwards [reaches box chart op (left_mem_Icc.mpr range.le),
      reaches box chart op (right_mem_Icc.mpr range.le)] with y hl hu hy
    obtain ⟨_, _, conn, sub⟩ := within y hy
    exact Subset.antisymm sub (conn.Icc_subset (hl hy) (hu hy))
  · intro x hx
    obtain ⟨a, U, ξ, hx', patch, diff, label⟩ := chart x hx
    obtain ⟨L, lip⟩ := patch.lip
    obtain ⟨A, anti⟩ := patch.anti
    obtain ⟨V, hV, C, opC, neC, nz, hom, weak⟩ := cone (diff.hasStrictFDerivAt one_ne_zero) A
    refine ⟨D ∩ U ∩ interior V, (fun _ h => h.1.1),
      ⟨⟨hx, hx'⟩, mem_interior_iff_mem_nhds.mpr hV⟩, (fun y => (ξ y).1),
      ⟨(op.inter patch.op).inter isOpen_interior, ⟨L, ?_⟩, ?_⟩,
      C, opC, neC, nz, hom, A, ?_⟩
    · exact .of_dist_le_mul fun y hy z hz =>
        (first_le _ _).trans (lip.dist_le_mul y hy.1.2 z hz.1.2)
    · intro y hy z hz e
      rw [(label y hy.1.2).2, (label z hz.1.2).2]
      exact congrArg _ e
    · intro y hy z hz hc
      have lo := weak y (interior_subset hy.2) z (interior_subset hz.2) hc
      have hi := anti y hy.1.2 z hz.1.2
      rw [Prod.dist_eq] at hi
      rcases max_choice (dist (ξ y).1 (ξ z).1) (dist (ξ y).2 (ξ z).2) with h | h <;>
        rw [h] at hi
      · exact hi
      · exact (lo.not_ge hi).elim
  rintro U f sub lab γ I opI neI maps cont inj ⟨A, anti⟩
  refine glue neI γ fun t ht => ?_
  obtain ⟨a, W, ξ, hw, patch, _, label⟩ := chart _ (sub (maps ht))
  obtain ⟨T, hT, incl, N, bound⟩ := control box chart range sub lab patch
    (fun y hy => (label y hy).2) (maps ht) hw
  have hn := opI.mem_nhds ht
  obtain ⟨l, u, ht', sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hn ((cont.continuousAt hn).preimage_mem_nhds hT))
  have subI := sub.trans inter_subset_left
  have into : γ '' Ioo l u ⊆ T := image_subset_iff.mpr (sub.trans inter_subset_right)
  refine ⟨_, subI, isOpen_Ioo, ht', horizontal box patch label (into.trans incl)
    (isPreconnected_Ioo.image γ (cont.mono subI)) ?_ (N := A * N) ?_⟩
  · obtain ⟨s, hts, hsu⟩ := exists_between ht'.2
    exact (show (Ioo l u).Nontrivial from
      ⟨_, ht', s, ⟨ht'.1.trans hts, hsu⟩, hts.ne⟩).image_of_injOn (inj.mono subI)
  · intro y hy z hz
    rw [NNReal.coe_mul, mul_assoc]
    apply (anti y (image_mono subI hy) z (image_mono subI hz)).trans
    exact mul_le_mul_of_nonneg_left (bound y (into hy) z (into hz)) A.coe_nonneg

public theorem blockFormula : BlockFormula :=
  fun _ _ _ g b _ _ op chart => spectrum (onBox g b) chart b op
    (g.center_mem.1.trans g.center_mem.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal
