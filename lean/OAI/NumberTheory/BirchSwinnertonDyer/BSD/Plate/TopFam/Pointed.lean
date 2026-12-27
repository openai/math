module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TopFam.TopFamOps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Contracting
import OAI.NumberTheory.BirchSwinnertonDyer.System

/-!
# Pointed trivialization over an interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open _root_.Topology Topology Metric Set
open scoped unitInterval NNReal

namespace TopFam

/-! ## Moving a point inside a chart -/

namespace Steering

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℝ}

/-- Move the center a little, fixing outside the ball. -/
def bump (r : ℝ) (y x : E) : E := x + max (r - ‖x‖) 0 • (r⁻¹ • y)

lemma bump_zero (hr : 0 < r) (y : E) : bump r y 0 = y := by
  simp [bump, hr.le, smul_smul, hr.ne']

lemma bump_off {y x : E} (hx : x ∉ ball (0:E) r) : bump r y x = x := by
  simp [Metric.mem_ball] at hx
  simp [bump, max_eq_right (sub_nonpos.mpr hx)]

variable [FiniteDimensional ℝ E]

lemma bump_bijective {y : E} (hy : y ∈ ball (0:E) r) :
    Function.Bijective (bump r y) := by
  simp [Metric.mem_ball] at hy
  let c : ℝ≥0 := ⟨‖r⁻¹ • y‖, norm_nonneg _⟩

  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hy
  have hc : c < 1 := by
    change ‖r⁻¹ • y‖ < 1
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
  rw [Function.bijective_iff_existsUnique]
  intro z
  let f (x : E) := z - max (r - ‖x‖) 0 • (r⁻¹ • y)
  have hf : ContractingWith c f := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul (fun x x' => ?_)⟩
    unfold f
    rw [dist_sub_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (abs_max_sub_max_le_max ..).trans
    rw [sub_self, abs_zero]
    exact max_le (by simpa [abs_sub_comm, dist_eq_norm] using abs_norm_sub_norm_le x x') dist_nonneg
  have e (x) : Function.IsFixedPt f x ↔ bump r y x = z :=
    sub_eq_iff_eq_add.trans eq_comm
  exact ⟨_, (e _).mp hf.fixedPoint_isFixedPt,
    fun x hx => hf.fixedPoint_unique ((e _).mpr hx)⟩

lemma bijective_iff_of_off {Y : Type} {s : Set Y} {f : Y → Y}
    (h : ∀ x, x ∉ s → f x = x) :
    Function.Bijective f ↔ BijOn f s s := by
  constructor
  · intro hf
    refine ⟨fun x hx => ?_, hf.1.injOn, ?_⟩
    · by_contra he
      exact he ((hf.1 (h (f x) he)).symm ▸ hx)
    · intro y hy
      obtain ⟨x, rfl⟩ := hf.2 y
      exact ⟨x, by_contra fun hx => hx ((h x hx) ▸ hy), rfl⟩
  · intro hf
    constructor
    · intro x y e
      have m (z) : f z ∈ s ↔ z ∈ s := by
        by_cases hz : z ∈ s
        · exact iff_of_true (hf.mapsTo hz) hz
        · rw [h z hz]
      have em : x ∈ s ↔ y ∈ s := by rw [← m x, e, m]
      by_cases hx : x ∈ s
      · exact hf.injOn hx (em.mp hx) e
      · rwa [← h x hx, ← h y (em.not.mp hx)]
    · intro y
      by_cases hy : y ∈ s
      · obtain ⟨x,-,e⟩ := hf.surjOn hy
        exact ⟨x,e⟩
      · exact ⟨y,h y hy⟩

lemma closed_of_off {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {u k : Set Y} {f : Y → Y}
    (hu : IsOpen u) (hk : IsCompact k) (hs : u ⊆ k)
    (hc : Continuous f) (h : ∀ x, x ∉ u → f x = x) : IsClosedMap f := by
  intro s hS
  have decomp : s = (k ∩ s) ∪ (uᶜ ∩ s) := by ext; grind
  have e : f '' (uᶜ ∩ s) = uᶜ ∩ s :=
    (Set.EqOn.image_eq (f₂ := id) (fun x hx => h x hx.1)).trans (image_id _)
  rw [decomp, image_union, e]
  exact ((hk.inter_right hS).image hc).isClosed.union (hu.isClosed_compl.inter hS)

variable {Y : TopCat.{0}} [T2Space Y]

lemma iso_of_off {u k : Set Y}
    (hu : IsOpen u) (hk : IsCompact k) (hs : u ⊆ k)
    (f : I → Y → Y) (hc : Continuous (Function.uncurry f))
    (hb : ∀ t, Function.Bijective (f t)) (ho : ∀ t x, x ∉ u → f t x = x) :
    ∃ e : const I Y ≅ const I Y, ∀ t x, e.hom.app t x = f t x := by
  have hh : IsHomeomorph (fun x : I × Y => (x.1, f x.1 x.2)) := by
    rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
    have hc := continuous_fst.prodMk hc
    refine ⟨hc, closed_of_off (isOpen_univ.prod hu) (isCompact_univ.prod hk)
      (prod_mono_right hs) hc (fun x hx => Prod.ext rfl
        (ho _ _ (fun h => hx ⟨trivial, h⟩))), ?_, ?_⟩
    · rintro ⟨t,x⟩ ⟨s,y⟩ e
      obtain rfl : t = s := congrArg Prod.fst e
      exact Prod.ext rfl ((hb t).1 (congrArg Prod.snd e))
    · rintro ⟨t,y⟩
      obtain ⟨x,rfl⟩ := (hb t).2 y
      exact ⟨(t,x),rfl⟩
  have hh' := (constHomeo I Y).symm.isHomeomorph.comp
    (hh.comp (constHomeo I Y).isHomeomorph)
  let m : const I Y ⟶ const I Y := ⟨f, hh'.continuous⟩
  have : IsIso m := m.isIso_iff.mpr hh'
  exact ⟨asIso m, fun _ _ => rfl⟩

lemma local_move (e : OpenPartialHomeomorph Y E) (y : Y)
    (hy : y ∈ e.source) (hy0 : e y = 0) :
    ∃ u : Set Y, y ∈ u ∧ IsOpen u ∧
      ∀ f : I → Y, Continuous f → (∀ t, f t ∈ u) →
      ∃ m : const I Y ≅ const I Y, ∀ t, m.hom.app t y = f t := by
  classical
  have h0 : (0:E) ∈ e.target := hy0 ▸ e.map_source hy
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds h0)
  have hb' : ball (0:E) r ⊆ e.target := ball_subset_closedBall.trans hb
  let k := e.symm '' closedBall (0:E) r
  have hk : IsCompact k :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hb)
  let u := e.source ∩ e ⁻¹' ball (0:E) r
  have hu : IsOpen u := e.isOpen_inter_preimage isOpen_ball
  have hs : u ⊆ k := fun x hx => ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  have hk' : k ⊆ e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_target (hb hx)
  refine ⟨u, ⟨hy, ?_⟩, hu, ?_⟩
  · change e y ∈ ball _ _
    rw [hy0]
    exact mem_ball_self hr
  intro f hc hf
  let g t x := if x ∈ e.source then e.symm (bump r (e (f t)) (e x)) else x

  have bij (t) : BijOn (bump r (e (f t))) e.target e.target :=
    (bijective_iff_of_off (fun _ hx => bump_off (mt (@hb' _) hx))).mp
      (bump_bijective (hf t).2)
  have gbij (t) : Function.Bijective (g t) :=
    (bijective_iff_of_off (s := e.source) (fun _ hx => _root_.ite_eq_right hx)).mpr
      ((e.symm.bijOn.comp ((bij t).comp e.bijOn)).congr (fun _ hx => (_root_.ite_eq_left hx).symm))
  have off (t x) (hx : x ∉ u) : g t x = x := by
    by_cases he : x ∈ e.source
    · have : e x ∉ ball 0 r := fun h => hx ⟨he,h⟩
      rw [show g t x = _ from _root_.ite_eq_left he, bump_off this, e.left_inv he]
    · exact _root_.ite_eq_right he
  have gc : Continuous (Function.uncurry g) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hx : p.2 ∈ e.source
    · have h1 : ContinuousAt (fun p : I × Y => e (f p.1)) p :=
        (e.continuousAt (hf p.1).1).comp (f := f ∘ Prod.fst) (hc.comp continuous_fst).continuousAt
      have h2 : ContinuousAt (fun p : I × Y => e p.2) p :=
        (e.continuousAt hx).comp continuous_snd.continuousAt
      have h3 : ContinuousAt (fun p : I × Y => bump r (e (f p.1)) (e p.2)) p :=
        h2.add (((continuousAt_const.sub h2.norm).max continuousAt_const).smul
          (continuousAt_const.smul h1))
      refine ((e.symm.continuousAt ((bij p.1).mapsTo (e.map_source hx))).comp
        (f := fun p : I × Y => bump r (e (f p.1)) (e p.2)) h3).congr ?_
      filter_upwards [continuous_snd.continuousAt (x := p) (e.open_source.mem_nhds hx)]
        with q hq
      exact (_root_.ite_eq_left hq).symm
    · refine continuous_snd.continuousAt.congr ?_
      have hn : kᶜ ∈ 𝓝 p.2 := hk.isClosed.isOpen_compl.mem_nhds (mt (@hk' _) hx)
      filter_upwards [continuous_snd.continuousAt (x := p) hn] with q hq
      exact (off _ _ (fun h => hq (hs h))).symm
  obtain ⟨m,hm⟩ := iso_of_off hu hk hs g gc gbij off
  refine ⟨m,fun t => ?_⟩
  rw [hm]
  dsimp [g]
  rw [_root_.ite_eq_left hy, hy0, bump_zero hr, e.left_inv (hf t).1]

end Steering

/-- Locally homeomorphic (not necessarily with globally constant dimension)
to a finite-dimensional real vector space. -/
def LocallyVector (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (e : OpenPartialHomeomorph Y E), y ∈ e.source

namespace Steering

variable {Y : TopCat.{0}}

lemma local_move' [T2Space Y] (h : LocallyVector Y) (y : Y) :
    ∃ u : Set Y, y ∈ u ∧ IsOpen u ∧
      ∀ f : I → Y, Continuous f → (∀ t, f t ∈ u) →
      ∃ m : const I Y ≅ const I Y, ∀ t, m.hom.app t y = f t := by
  obtain ⟨E,_,_,_,e,hy⟩ := h y
  let e' := e.trans (Homeomorph.subRight (e y)).toOpenPartialHomeomorph
  exact local_move e' y ⟨hy,trivial⟩ (sub_self _)

lemma move [T2Space Y] (h : LocallyVector Y) (f : I → Y) (hf : Continuous f) :
    ∃ m : const I Y ≅ const I Y,
      (∀ x, m.hom.app 0 x = x) ∧ ∀ t, m.hom.app t (f 0) = f t := by
  choose u hu op good using local_move' h
  obtain ⟨t,h0,hm,⟨N,hN⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun y => (op y).preimage hf) (fun s _ => mem_iUnion.mpr ⟨_,hu (f s)⟩)
  suffices H : ∀ n, ∃ m : const I Y ≅ const I Y,
      (∀ x, m.hom.app 0 x = x) ∧ ∀ s : I, m.hom.app s (f 0) = f (min s (t n)) by
    simpa only [hN N le_rfl, show ∀ s : I, min s 1 = s from fun s => min_eq_left le_top] using H N
  intro n
  induction n with
  | zero =>
    refine ⟨.refl _, fun _ => rfl, fun s => ?_⟩
    rw [h0, min_eq_right (show 0 ≤ s from bot_le)]
    rfl
  | succ n ih =>
    obtain ⟨m, m0, hm'⟩ := ih
    have le := hm n.le_succ
    obtain ⟨y,hy⟩ := sub n
    obtain ⟨e,he⟩ := good y (fun s => f (max (t n) (min s (t (n+1)))))
      (by fun_prop) (fun s => hy ⟨le_max_left .., max_le le (min_le_right ..)⟩)

    let e' : const I Y ≅ const I Y :=
      (pullFunctor (fun s => min s (t n)) (by fun_prop)).mapIso e
    refine ⟨m ≪≫ e'.symm ≪≫ e, ?_, ?_⟩
    · intro x
      change e.hom.app 0 (e.inv.app (min 0 (t n)) (m.hom.app 0 x)) = x
      erw [min_eq_left (show 0 ≤ t n from bot_le), m0, ← Hom.comp_app, e.inv_hom_id]
      rfl
    · intro s
      change e.hom.app s (e.inv.app (min s (t n)) (m.hom.app s (f 0))) = _
      rw [hm']
      rcases le_total s (t n) with hs | hs
      · erw [min_eq_left hs, ← Hom.comp_app, e.inv_hom_id, min_eq_left (hs.trans le)]
        rfl
      · have ee := he (t n)
        rw [min_eq_left le, max_self] at ee
        erw [min_eq_right hs, ← ee, ← Hom.comp_app, e.hom_inv_id]
        have es := he s
        rw [max_eq_right (le_min hs le)] at es
        exact es

end Steering

/-- Pointed trivialization on the interval. Only the initial fiber is
assumed locally Euclidean and Hausdorff. -/
lemma Threaded.pointed {X : TopFam I} (h : X.Threaded) [T2Space (X.eval 0)]
    (hl : LocallyVector (X.eval 0))
    (s : ∀ t : I, X.eval t) (hc : Continuous (Y := X.Total) (fun t => ⟨t, s t⟩)) :
    ∃ e : X ≅ const I (X.eval 0),
      (∀ x, e.hom.app 0 x = x) ∧ ∀ t, e.hom.app t (s t) = s 0 := by
  obtain ⟨e,he⟩ := h.iso_const 0
  have hf := (constForget I _).hom.continuous.comp (e.hom.total.hom.continuous.comp hc)
  obtain ⟨m,m0,hm⟩ := Steering.move hl (fun t => e.hom.app t (s t)) hf
  refine ⟨e ≪≫ m.symm, ?_, ?_⟩
  · intro x
    change m.inv.app 0 (e.hom.app 0 x) = _
    erw [← m0 (e.hom.app 0 x), ← Hom.comp_app, m.hom_inv_id]
    exact he x
  · intro t
    change m.inv.app t (e.hom.app t (s t)) = _
    erw [← hm t, ← Hom.comp_app, m.hom_inv_id]
    exact he _

lemma Threaded.pointed_path {A : Type} [TopologicalSpace A] {X : TopFam A}
    (h : X.Threaded) {a b : A} [T2Space (X.eval a)] (hl : LocallyVector (X.eval a))
    (s : ∀ a, X.eval a) (hc : Continuous (Y := X.Total) (fun a => ⟨a, s a⟩))
    (p : Path a b) :
    ∃ e : X.pull p p.continuous ≅ const I (X.eval a),
      (∀ x, e.hom.app 0 x = X.shift p.source x) ∧
      ∀ t, e.hom.app t (s (p t)) = s a := by
  obtain ⟨p,ha,hb⟩ := p
  subst a b
  let P := X.pull p p.continuous
  have hs : Continuous (Y := P.Total) (fun t => ⟨t, s (p t)⟩) :=
    (X.topPB_back p p.continuous).continuous (hc.comp p.continuous) continuous_id
  have : T2Space (P.eval 0) := inferInstanceAs (T2Space (X.eval (p 0)))
  obtain ⟨e,h0,he⟩ := (h.pull p p.continuous).pointed hl (fun t => s (p t)) hs
  refine ⟨e, fun x => ?_, he⟩
  change e.hom.app 0 x = X.shift (rfl : p 0 = p 0) x
  rw [X.shift_id]
  exact h0 x

end TopFam
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
