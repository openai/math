module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Family
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Palette proofs: domains, widths

At the far end we use through-reaches of the column theory. In the near
region the motions may be macroscopically nontrivial; there we track
holomorphic dependence through latitude circles as well as in local
angular charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Wave Echo
open Echo.Rays (Dir)
open scoped Matrix

/-! ## Rotation -/

namespace Yaw
variable [Zoom] {Q : KMat 3 3}

lemma turn_zero : turntable 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turntable]

lemma turn_add (φ ψ : K) : turntable (φ + ψ) = turntable φ * turntable ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, turntable, K.sin_add, K.cos_add] <;> ring

lemma turn_neg (φ : K) : turntable (-φ) = (turntable φ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turntable]

lemma turn_ortho (φ : K) : (turntable φ)ᵀ * turntable φ = 1 := by
  rw [← turn_neg, ← turn_add, neg_add_cancel, turn_zero]

lemma product {M N : KMat 3 3} (hM : Mᵀ * M = 1) (hN : Nᵀ * N = 1) :
    (M * N)ᵀ * (M * N) = 1 := by
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Mᵀ, hM, one_mul, hN]

lemma pivot (ho : Qᵀ * Q = 1) (φ : K) :
    (Q * turntable φ * Qᵀ)ᵀ * (Q * turntable φ * Qᵀ) = 1 :=
  product (product ho (turn_ortho φ)) (Matrix.transpose_transpose Q ▸ mul_eq_one_comm.mp ho)

lemma dot_one (ho : Qᵀ * Q = 1) (n : KS2) : (Q *ᵥ n.1) ⬝ᵥ (Q *ᵥ n.1) = 1 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ho, Matrix.one_mulVec]
  exact n.2

lemma val (ho : Qᵀ * Q = 1) (φ n) :
    (yaw Q φ n).1 = (Q * turntable φ * Qᵀ) *ᵥ n.1 :=
  congrArg Subtype.val (KSph.toSph_val_self (n := 2) ⟨_,dot_one (pivot ho _) n⟩)

lemma zero (ho : Qᵀ * Q = 1) (n) : yaw Q 0 n = n := by
  apply Subtype.ext
  rw [val ho, turn_zero, mul_one, mul_eq_one_comm.mp ho, Matrix.one_mulVec]

lemma add (ho : Qᵀ * Q = 1) (φ ψ n) : yaw Q (φ + ψ) n = yaw Q φ (yaw Q ψ n) := by
  apply Subtype.ext
  rw [val ho, val ho, val ho, Matrix.mulVec_mulVec, turn_add]
  simp only [mul_assoc]
  rw [← mul_assoc Qᵀ, ho, one_mul]

lemma lifts_turn : Lifts turntable := by
  refine LiftsOn.matrix (fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact LiftsOn.id.cos
  · exact LiftsOn.id.sin.neg
  · exact LiftsOn.const _
  · exact LiftsOn.id.sin
  · exact LiftsOn.id.cos
  all_goals exact LiftsOn.const _

lemma lifts (ho : Qᵀ * Q = 1) : Lifts (Function.uncurry (yaw Q)) := by
  refine liftsOn_toSph.comp
    ((((LiftsOn.const Q).mul (lifts_turn.comp LiftsOn.id.fst (fun _ _ => trivial))).mul
      (LiftsOn.const Qᵀ)).mulVec LiftsOn.id.snd.ksph_val) ?_
  rintro ⟨φ,n⟩ _ h
  change (Q * turntable φ * Qᵀ) *ᵥ n.1 = 0 at h
  have hd := dot_one (pivot ho φ) n
  rw [h, zero_dotProduct] at hd
  exact zero_ne_one hd

variable [ElemTheory]

lemma turn_arc {φ : K → K} (hφ : Arc φ) (hp : ∀ t ∈ delta, Price 0 (φ t - φ 0)) :
    Arc (fun t => turntable (φ t)) := by
  refine arc_matrix_iff.mpr (fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact hφ.cos hp
  · exact (hφ.sin hp).neg
  · exact Arc.const _
  · exact hφ.sin hp
  · exact hφ.cos hp
  all_goals exact Arc.const _

lemma arc (ho : Qᵀ * Q = 1) {φ : K → K} (hφ : Arc φ)
    (hp : ∀ t ∈ delta, Price 0 (φ t - φ 0)) {n : K → KS2} (hn : Arc n) :
    Arc (fun t => yaw Q (φ t) (n t)) := by
  change Arc (fun t => (yaw _ _ _).1)
  simp only [val ho]
  exact (((Arc.const Q).mul (turn_arc hφ hp)).mul (Arc.const Qᵀ)).bilinear
    (show Arc (fun t => (n t).1) from hn) (Matrix.mulVecBilin K K)

lemma regular (ho : Qᵀ * Q = 1) :
    RegularZ 0 (Function.uncurry (yaw Q)) Set.univ where
  lifts := (lifts ho).mono (Set.subset_univ _)
  hol z _ g hg hd := by
    rw [kBall_prod] at hd
    refine arc ho hg.fst (fun t ht => ?_) hg.snd
    exact High.price (show (g t).1 ∈ kBall 0 (g 0).1 from kBall_eq (hd zero_mem_delta).1 ▸ (hd ht).1)

variable [KmanTheory]

omit [ElemTheory] in
lemma price (ho : Qᵀ * Q = 1) : Price 0 Q := by
  refine price_matrix_iff.mpr fun i j => ?_
  have h := congrArg (fun A => A j j) ho
  rw [Matrix.one_apply_eq] at h
  exact (exactPrice_ksph_val (n := 2) ⟨fun i => Q i j, h⟩).price.apply i

omit [ElemTheory] in
lemma move (ho : Qᵀ * Q = 1) {r : ℝ} {n n' : KS2} (hn : n' ∈ kBall r n) (φ : K) :
    yaw Q φ n' ∈ kBall r (yaw Q φ n) := by
  change High r ((yaw Q φ n').1 - _)
  rw [val ho, val ho, ← Matrix.mulVec_sub]
  zprice [price (pivot ho φ), (show High _ _ from hn)]

lemma ball [ArcTheory] (ho : Qᵀ * Q = 1) {r : ℝ} (hr : 0 ≤ r) {φ ψ n n'}
    (hφ : ψ ∈ kBall r φ) (hn : n' ∈ kBall r n) :
    yaw Q ψ n' ∈ kBall r (yaw Q φ n) := by
  have h : yaw Q ψ n ∈ kBall r (yaw Q φ n) := by
    have ha : Hol (fun t => (yaw Q t n).1) (disc 0 φ) := by
      intro v hv hd
      exact arc ho hv (fun t ht =>
        High.price (show v t ∈ kBall 0 (v 0) from
          kBall_eq (show v 0 ∈ kBall 0 φ from hd zero_mem_delta) ▸ hd ht))
        (n := fun _ => n) (show Arc (fun _ => n.1) from .const _)
    change High r ((yaw Q ψ n).1 - _)
    simpa only [zero_add,sub_zero] using
      ha.high_sub_disc (fun t _ => (exactPrice_ksph_val _).price)
        (kBall_anti hr hφ) mem_kBall (show High _ _ from hφ)
  exact kBall_eq h ▸ move ho hn ψ

omit [ElemTheory] in
lemma frame (ho : Qᵀ * Q = 1) {Q' : KMat 3 3} (ho' : Q'ᵀ * Q' = 1)
    {r : ℝ} (h : High r (Q' - Q)) (φ n) :
    yaw Q' φ n ∈ kBall r (yaw Q φ n) := by
  change High r ((yaw Q' φ n).1 - _)
  rw [val ho', val ho, ← Matrix.sub_mulVec]
  rw [show Q' * turntable φ * Q'ᵀ - Q * turntable φ * Qᵀ =
         (Q'-Q) * turntable φ * Q'ᵀ + Q * turntable φ * (Q'-Q)ᵀ by
      rw [sub_mul,sub_mul,Matrix.transpose_sub,mul_sub]; abel]
  zprice [h, price ho, price ho', price (turn_ortho φ), exactPrice_ksph_val n]

end Yaw

/-! ## Reach geometry -/

variable [Request] [Design] [Block] [Loom] {P : Plan} {Q : KMat 3 3} {w : ℝ}
variable {σ : Dir}

namespace GlyphOK
variable {x y : K}

lemma lane_track (ho : GlyphOK P Q w) : lane w ⊆ track (c 180) :=
  (lane_voyage ho.w0).trans (voyage_track ho.w0)

lemma far_track (ho : GlyphOK P Q w) : far P ⊆ track (c 180) :=
  ho.far_sub.trans ho.lane_track

lemma radius_center (hc : Channel.Center P x) :
    (reach P).rad x = mon P.p * x := by
  simp only [reach,ite_eq_left hc]

lemma window_center (hc : Channel.Center P x) (hne : x ≠ 0) :
    Channel.window x ((reach P).rad x) = relBall P.p x := by
  ext y
  rw [radius_center hc,Channel.mem_window (mul_ne_zero (mon_pos _).ne' hne),
    mem_relBall, mul_comm, ← div_div]
  zprice []

variable [Channel.Theory] (ho : GlyphOK P Q w)
include ho

lemma burn_center : Channel.Center P (bodyAngle burner) :=
  ho.center (near_burn ho.w0)

lemma middle_sub : Channel.middle P ⊆ far P :=
  fun _ hm => far_closed ⟨(ho.good.center_lt ho.burn_center hm).le,hm.1.2⟩

lemma ends (hx : x ∈ far P) (hm : x ∉ Channel.middle P) :
    Channel.Center P x ∨ Channel.Edge P x :=
  ho.wide180.ready.ends x (ho.far_track hx) hm

lemma radius_edge (he : Channel.Edge P x) :
    (reach P).rad x = mon (c 180) + |depth x| := by
  simp only [reach, ite_eq_right (ho.good.not_center he), depth]

lemma subreach_aux : Channel.Subreach P (reach P) (Channel.halo P (c 180)) where
  sub := ho.far_track
  rad x hx hm := by
    rcases ho.ends hx hm with hc|he
    · rw [radius_center hc,hc.halo_rad,abs_of_pos (far_pos ho.nonneg hx)]
      refine ⟨_ / _, ?_, (mul_div_cancel₀ _ ?_).symm⟩
      · zprice +sign [far_pos ho.nonneg hx]
      · zprice +sign [far_pos ho.nonneg hx]
    · rw [ho.radius_edge he,ho.good.edge_halo_rad _ he]
      exact ⟨1,.one,(mul_one _).symm⟩

lemma in_halo (hx : x ∈ far P) (hm : x ∉ Channel.middle P)
    (hy : y ∈ Channel.window x ((reach P).rad x)) :
    y ∈ track (c 180) \ Channel.middle P ∧ High 0 (y - x) := by
  obtain ⟨a,ha,eq⟩ := ho.subreach_aux.rad x hx hm
  rw [eq] at hy
  have h := ho.wide180.ready
  have hx' := ho.far_track hx
  have hy' := Channel.window_mul_sub ha hy
  exact ⟨h.window_radius hx' hm hy',
    Channel.window_sub_disc (h.rad_price hx' hm) hy'⟩

lemma edge_mem (hx : x ∈ track (c 180)) (he : Channel.Edge P x) : x ∈ far P := by
  rw [track_eq] at hx
  exact mem_far.mpr ⟨.le (((ho.good.center_lt ho.burn_center ho.good.one_middle).trans
    (ho.good.lt_edge ho.good.one_middle he)).le),hx.2⟩

lemma edge_high (he : Channel.Edge P x) : High 0 (wallAngle - x) :=
  ho.good.edge_high he

lemma edge_stay (hx : x ∈ far P) (he : Channel.Edge P x)
    (hy : y ∈ Channel.window x ((reach P).rad x)) :
    y ∈ far P ∧ Channel.Edge P y := by
  obtain ⟨⟨ht,hm⟩,hd⟩ := ho.in_halo hx he.not_middle hy
  rcases ho.wide180.ready.ends y ht hm with hc|he'
  · exfalso
    zprice [ho.good.center_high hc, hd, ho.edge_high he, exactPrice_wallAngle]
  · exact ⟨ho.edge_mem ht he',he'⟩

lemma center_stay (hx : x ∈ far P) (hc : Channel.Center P x)
    (hy : y ∈ Channel.window x ((reach P).rad x)) :
    y ∈ far P ∧ Channel.Center P y := by
  obtain ⟨⟨ht,hm⟩,hd⟩ := ho.in_halo hx hc.not_middle hy
  rcases ho.wide180.ready.ends y ht hm with hc'|he
  · have hx0 := (far_pos ho.nonneg hx).ne'
    rw [window_center hc hx0] at hy
    rw [track_eq] at ht
    exact ⟨mem_far.mpr ⟨(mem_far.mp hx).1.move ho.nonneg (by zprice [exact_burn]) hx0 hy,
      ht.2⟩,hc'⟩
  · exfalso
    zprice [ho.good.center_high hc, hd, ho.edge_high he, exactPrice_wallAngle]

lemma ready_aux : Channel.Ready P (reach P) where
  toGood := ho.good
  sub := ho.middle_sub
  ends _ := ho.ends
  stay x hx hm t ht := by
    rcases ho.ends hx hm with hc|he
    · have ⟨hy,hc'⟩ := ho.center_stay hx hc ⟨t,ht,rfl⟩
      exact ⟨hy,hc'.not_middle⟩
    · have ⟨hy,he'⟩ := ho.edge_stay hx he ⟨t,ht,rfl⟩
      exact ⟨hy,he'.not_middle⟩

lemma bridge_aux : Channel.Bridge P (reach P) where
  toReady := ho.ready_aux
  connected := far_ord
  left := ⟨_,far_burn,ho.burn_center⟩
  right := ⟨_,far_wall,Channel.edge_wall P⟩

lemma low_edge (he : Channel.Edge P x) : Low (c 180) ((reach P).rad x) := by
  rw [ho.radius_edge he]
  zprice +sign []

lemma broad_aux : Channel.Broad P (reach P) (s 800) :=
  Channel.Broad.of_low ho.ready_aux (ho.wide.mono (by zprice [])) fun _ hx hm => by
    rcases ho.ends hx hm with hc|he
    · rw [radius_center hc]
      zprice [ho.tier.2, far_low ho.nonneg hx]
    · exact (ho.low_edge he).mono (by zprice [])

lemma neck_center {X} (h : X ∈ Neck.belt neckGap) :
    Channel.Center P (angle (neckWidth * X)) :=
  ho.wide.center_of_price (by zprice [neck_high h])

end GlyphOK

theorem glyphGeometry [ElemTheory] [KmanTheory] [ArcTheory] [Channel.Theory] :
    GlyphAPI.Geometry :=
  ⟨Yaw.val, Yaw.zero, Yaw.add, Yaw.ball, Yaw.regular, GlyphOK.broad_aux, GlyphOK.bridge_aux,
    GlyphOK.subreach_aux⟩

/-! ## Joint holomorphy -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Rail A}

namespace GlyphOK
variable {x : K}

lemma rel_kBall (ho : GlyphOK P Q w) (hx : x ∈ far P) :
    relBall (c 180) x ⊆ kBall (c 180) x := by
  have hx' := far_afloat ho.nonneg hx
  intro y hy
  rw [kBall_eq_disc]
  zprice [mem_relBall.mp hy, hx'.price, hx'.pos.ne']

lemma far_stay (ho : GlyphOK P Q w) (hx : x ∈ far P) :
    relBall (c 180) x ⊆ far P :=
  fun _ hy => far_stay_rel ho.nonneg hx (relBall_anti (by zprice [ho.tier.2]) hy)
    (ho.rel_kBall hx hy)

lemma rel_window [Channel.Theory] (ho : GlyphOK P Q w) (hx : x ∈ far P)
    (hm : x ∉ Channel.middle P) :
    relBall (c 180) x ⊆ Channel.window x ((reach P).rad x) := by
  rcases ho.ends hx hm with hc|he
  · rw [window_center hc (far_pos ho.nonneg hx).ne']
    exact relBall_anti (by zprice [ho.tier.2])
  · exact (ho.rel_kBall hx).trans (Channel.disc_sub_window (ho.low_edge he))

end GlyphOK

theorem glyphRegularity [ArcTheory] [Channel.Theory] : GlyphAPI.Regularity where
  hol_far hf ho q hq θ x hx n := by
    refine hol_prod (fun t ht => ?_) (fun z hz =>
      hf.qhol q hq z.1 _ (ho.far_sub (ho.far_stay hx hz.2.1)) z.2.2)
    have hc := hf.color t (by change High _ _ at ht; zprice [ht,hq])
    rename_i P _Q _w _σ _f
    by_cases hm : x ∈ Channel.middle P
    · exact (hc.hol_middle ho.ready_aux x hm θ n).mono (Set.prod_mono .rfl
        (Set.prod_mono ((ho.rel_kBall hx).trans
          (Channel.disc_sub_window (ho.wide180.stride_low _ _))) .rfl))
    · exact (hc.hol_end ho.ready_aux x hx hm n).mono (Set.prod_mono (Set.subset_univ _)
        (Set.prod_mono (ho.rel_window hx hm) (kBall_anti (by zprice [ho.nonneg]))))
  hol_yaw hf ho q hq x hx n := by
    rename_i Q _w _σ _f
    refine hol_prod (fun t ht => ?_) (fun z hz =>
      hf.qhol q hq z.1 _ (ho.near_sub (near_stay ho.w0 hx hz.2.1))
        (yaw Q z.2.2.1 z.2.2.2))
    have hp : Price 0 t := by change High _ _ at ht; zprice [ht,hq]
    refine hol_prod (fun θ _ => hf.near_hol t hp θ x hx n) (fun z hz => ?_)
    exact (Hol.const (_f t 0 z.1 (yaw Q z.2.1 z.2.2))).congr (fun θ _ =>
      hf.neutral t hp 0 θ _ (near_stay ho.w0 hx hz.1) _)

/-! ## Algebra -/

namespace Foundation

lemma coord [Neck.ExpansionTheory] :
    Glyph P Q w σ f ↔ ∀ i, Glyph P Q w σ (fun q θ x n => Cart.coord (f q θ x n) i) := by
  constructor
  · intro h i
    obtain ⟨p,hp⟩ := h.bound
    exact
      { bound := ⟨p,fun q hq θ x hx n => Cart.price_iff.mp (hp q hq θ x hx n) i⟩
        lifts_coord := fun _ => h.lifts_coord i
        qhol := fun q hq θ x hx n _ ha hd => Cart.arc_iff.mp (h.qhol q hq θ x hx n ha hd) i
        color := fun q hq => (h.color q hq).coord i
        both := fun q hq θ n => (h.both q hq θ n).coord i
        neutral := fun q hq θ θ' x hx n => by rw [h.neutral q hq θ θ' x hx n]
        near_hol := fun q hq θ x hx n _ ha hd =>
          Cart.arc_iff.mp (h.near_hol q hq θ x hx n ha hd) i }
  · intro h
    constructor
    · choose p hp using fun i => (h i).bound
      obtain ⟨r,hr⟩ := (Set.finite_range p).bddBelow
      exact ⟨r,fun _ hq _ _ hx _ => Cart.price_iff.mpr fun i =>
        (hp i _ hq _ _ hx _).mono (hr ⟨i,rfl⟩)⟩
    · exact fun i => (h i).lifts_coord ()
    · exact fun q hq θ x hx n _ ha hd => Cart.arc_iff.mpr fun i =>
        (h i).qhol q hq θ x hx n ha hd
    · exact fun q hq => .of_coord fun i => (h i).color q hq
    · exact fun q hq θ n => .of_coord neckGap_ok fun i => (h i).both q hq θ n
    · exact fun q hq θ θ' x hx n => Cart.coord.injective (funext fun i =>
        (h i).neutral q hq θ θ' x hx n)
    · exact fun q hq θ x hx n _ ha hd => Cart.arc_iff.mpr fun i =>
        (h i).near_hol q hq θ x hx n ha hd

section
variable [Neck.ExpansionTheory] [Channel.Theory]

lemma add {g} (hf : Glyph P Q w σ f) (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun q θ x n => f q θ x n + g q θ x n) where
  bound :=
    let ⟨p,hp⟩ := hf.bound
    let ⟨r,hr⟩ := hg.bound
    ⟨min p r,fun q hq θ x hx n => ((hp q hq θ x hx n).mono (min_le_left ..)).add
      ((hr q hq θ x hx n).mono (min_le_right ..))⟩
  lifts_coord i := ((hf.lifts_coord i).add (hg.lifts_coord i)).congr
    (fun z _ => by simp only [Rail.eval, map_add, Pi.add_apply])
  qhol q hq θ x hx n := (hf.qhol q hq θ x hx n).add (hg.qhol q hq θ x hx n)
  color q hq := (hf.color q hq).add (hg.color q hq) ho.ready_aux
  both q hq θ n := (hf.both q hq θ n).add (hg.both q hq θ n)
  neutral q hq θ θ' x hx n := by rw [hf.neutral q hq θ θ' x hx, hg.neutral q hq θ θ' x hx]
  near_hol q hq θ x hx n := (hf.near_hol q hq θ x hx n).add (hg.near_hol q hq θ x hx n)

lemma mul [Neck.NeckTheory] {f g : Rail K} (hf : Glyph P Q w σ f) (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun q θ x n => f q θ x n * g q θ x n) where
  bound :=
    let ⟨p,hp⟩ := hf.bound
    let ⟨r,hr⟩ := hg.bound
    ⟨p+r,fun q hq θ x hx n => (hp q hq θ x hx n).mul (hr q hq θ x hx n)⟩
  lifts_coord _ := (hf.lifts_coord ()).mul (hg.lifts_coord ())
  qhol q hq θ x hx n := (hf.qhol q hq θ x hx n).mul (hg.qhol q hq θ x hx n)
  color q hq := (hf.color q hq).mul (hg.color q hq) ho.ready_aux
  both q hq θ n := (hf.both q hq θ n).mul (hg.both q hq θ n)
  neutral q hq θ θ' x hx n := by rw [hf.neutral q hq θ θ' x hx, hg.neutral q hq θ θ' x hx]
  near_hol q hq θ x hx n := (hf.near_hol q hq θ x hx n).mul (hg.near_hol q hq θ x hx n)

lemma const (ho : GlyphOK P Q w) (a : A) :
    Glyph P Q w σ (fun _ _ _ _ => a) where
  bound := let ⟨_,hp⟩ := exists_price a; ⟨_,fun _ _ _ _ _ _ => hp⟩
  lifts_coord i := LiftsOn.const (Cart.coord a i)
  qhol _ _ _ _ _ _ := Hol.const _
  color _ _ := Channel.Color.const σ ho.ready_aux _
  both _ _ _ _ := Neck.Both.const neckGap_ok _
  neutral _ _ _ _ _ _ _ := rfl
  near_hol _ _ _ _ _ _ := Hol.const _

lemma q (ho : GlyphOK P Q w) : Glyph P Q w σ (fun q _ _ _ => q) where
  bound := ⟨_,fun _ hq _ _ _ _ => hq⟩
  lifts_coord _ := LiftsOn.id.fst
  qhol _ _ _ _ _ _ := Hol.id
  color _ _ := Channel.Color.const σ ho.ready_aux _
  both _ _ _ _ := Neck.Both.const neckGap_ok _
  neutral _ _ _ _ _ _ _ := rfl
  near_hol _ _ _ _ _ _ := Hol.const _

end

section

lemma far_closed [Neck.NeckTheory] [Channel.Theory]
    (ho : GlyphOK P Q w) (hb : ∃ p, Due (far P) p f)
    (h : ∀ p, ∃ g, Glyph P Q w σ g ∧ Due (far P) p (fun q θ x n => f q θ x n - g q θ x n))
    (q) (hq : Price 0 q) :
    Channel.Color P σ (reach P) (f q) ∧
    ∀ θ n, Neck.Both neckGap (fun X => f q θ (angle (neckWidth * X)) n) := by
  constructor
  · refine Channel.Color.closed ho.ready_aux (fun p => ?_)
    obtain ⟨g,hg,hp⟩ := h p
    exact ⟨g q,hg.color q hq,fun θ x hx n => by
      simpa only [neg_sub] using (hp q hq θ x hx n).neg⟩
  · intro θ n
    obtain ⟨b,hb⟩ := hb
    have sub : ∀ X ∈ Neck.belt neckGap, angle (neckWidth * X) ∈ far P :=
      fun _ hx => Pulse.far_closed (neck_interval hx)
    refine Neck.Both.of_approx ⟨_,fun _ hx => hb q hq θ _ (sub _ hx) n⟩ (fun _ _ p => ?_)
    obtain ⟨g,hg,hp⟩ := h p
    exact ⟨_,hg.both q hq θ n,fun _ hx _ _ => hp q hq θ _ (sub _ hx) n⟩

open Filter

lemma closed [ArcTheory] [Neck.NeckTheory] [Channel.Theory] (ho : GlyphOK P Q w)
    (h : ∀ p, ∃ g, Glyph P Q w σ g ∧ Due (lane w) p (fun q θ x n => f q θ x n - g q θ x n)) :
    Glyph P Q w σ f := by
  choose g hg hp using h
  obtain ⟨b,hb⟩ := (hg 0).bound
  have bound : Due (lane w) (min 0 b) f := by
    intro q hq θ x hx n
    simpa only [sub_add_cancel] using
      ((hp 0 q hq θ x hx n).mono (min_le_left _ b)).add
        ((hb q hq θ x hx n).mono (min_le_right 0 _))
  have far := far_closed ho ⟨_,bound.restrict ho.far_sub⟩
    (fun p => ⟨g p,hg p,(hp p).restrict ho.far_sub⟩)
  have hrev p : Due (lane w) p (fun q θ x n => g p q θ x n - f q θ x n) :=
    fun q hq θ x hx n => by simpa only [neg_sub] using (hp p q hq θ x hx n).neg
  have lim q (hq : Price 0 q) θ x (hx : x ∈ lane w) n :
      LimZ atTop (fun p => g p q θ x n) (f q θ x n) :=
    fun p => (eventually_ge_atTop p).mono fun _ hl => (hrev _ q hq θ x hx n).mono hl
  constructor
  · exact ⟨_,bound⟩
  · intro i
    refine LiftsOn.limit fun p => ⟨_,(hg p).lifts_coord i,fun z hz => ?_⟩
    simpa only [Rail.eval,map_sub,Pi.sub_apply] using
      Cart.price_iff.mp (hrev p _ hz.1 z.2.1 _ hz.2 z.2.2.2) i
  · intro q hq θ x hx n t ha hd
    refine arc_of_limZ (Eventually.of_forall fun p => (hg p).qhol q hq θ x hx n ha hd)
      (fun u hu => lim (t u) (by zprice [hq,(show High _ _ from hd hu)]) θ x hx n)
  · exact fun q hq => (far q hq).1
  · exact fun q hq => (far q hq).2
  · intro q hq θ θ' x hx n
    refine eq_of_price fun p => ?_
    have h₁ := hp p q hq θ x (ho.near_sub hx) n
    beta_reduce at h₁
    rw [(hg p).neutral q hq θ θ' x hx n] at h₁
    simpa only [sub_add_sub_cancel] using h₁.add (hrev p q hq θ' x (ho.near_sub hx) n)
  · intro q hq θ x hx n t ha hd
    exact arc_of_limZ (Eventually.of_forall fun p => (hg p).near_hol q hq θ x hx n ha hd)
      (fun u hu => lim q hq θ _ (ho.near_sub (near_stay ho.w0 hx (hd hu).1)) _)

end

lemma affine (hf : Glyph P Q w σ f) {a b : K} (ha : Price 0 a) (hb : Price 0 b) :
    Glyph P Q w σ (fun q => f (a + b*q)) := by
  have hp q (hq : Price 0 q) : Price 0 (a+b*q) := by zprice [ha,hb,hq]
  obtain ⟨p,h⟩ := hf.bound
  exact
    { bound := ⟨p,fun q hq => h _ (hp q hq)⟩
      lifts_coord := fun i => (hf.lifts_coord i).comp
        (((LiftsOn.const a).add ((LiftsOn.const b).mul LiftsOn.id.fst)).pair LiftsOn.id.snd)
        (fun _ hz => ⟨hp _ hz.1,hz.2⟩)
      qhol := fun q hq θ x hx n => (hf.qhol _ (hp q hq) θ x hx n).comp
        ((Hol.const a).add ((Hol.const b).mul Hol.id)) (fun _ ht => by
          rw [kBall_eq_disc,mem_disc,add_sub_add_left_eq_sub, ← mul_sub]
          zprice [hb,(show High _ _ from ht)])
      color := fun q hq => hf.color _ (hp q hq)
      both := fun q hq => hf.both _ (hp q hq)
      neutral := fun q hq => hf.neutral _ (hp q hq)
      near_hol := fun q hq => hf.near_hol _ (hp q hq) }

lemma translate [Channel.Theory] (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (φ) :
    Glyph P Q w σ (fun q θ => f q (θ + φ)) where
  bound := let ⟨_,h⟩ := hf.bound; ⟨_,fun q hq θ => h q hq (θ+φ)⟩
  lifts_coord i := (hf.lifts_coord i).comp
    (LiftsOn.id.fst.pair ((LiftsOn.id.snd.fst.add (LiftsOn.const φ)).pair LiftsOn.id.snd.snd))
    (fun _ hz => hz)
  qhol q hq θ := hf.qhol q hq (θ+φ)
  color q hq := (hf.color q hq).translate ho.ready_aux φ
  both q hq θ := hf.both q hq (θ+φ)
  neutral q hq θ θ' := hf.neutral q hq (θ+φ) (θ'+φ)
  near_hol q hq θ := hf.near_hol q hq (θ+φ)

omit [Loom] in
lemma yaw_neg (ho : Qᵀ * Q = 1) (φ n) :
    yaw Q φ (-n) = -(yaw Q φ n) := by
  apply Subtype.ext
  change (yaw Q φ (-n)).1 = -(yaw Q φ n).1
  rw [Yaw.val ho,Yaw.val ho, ← Matrix.mulVec_neg]
  rfl

variable [KmanTheory]

lemma antipode (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    (hc : ∀ q, Price 0 q → Channel.Color P σ (reach P) (fun θ x n => f q θ x (-n))) :
    Glyph P Q w σ (fun q θ x n => f q θ x (-n)) where
  bound := let ⟨_,h⟩ := hf.bound; ⟨_,fun q hq θ x hx n => h q hq θ x hx (-n)⟩
  lifts_coord i := (hf.lifts_coord i).comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.fst.pair
      ((tightZ_ksph_neg 2).lifts.comp LiftsOn.id.snd.snd.snd (fun _ _ => subset_kThick trivial)))))
    (fun _ hz => hz)
  qhol q hq θ x hx n := hf.qhol q hq θ x hx (-n)
  color := hc
  both q hq θ n := hf.both q hq θ (-n)
  neutral q hq θ θ' x hx n := hf.neutral q hq θ θ' x hx (-n)
  near_hol q hq θ x hx n := by
    have h := tightZ_ksph_neg 2
    refine ((hf.near_hol q hq θ x hx (-n)).comp
      (Hol.id.fst.pair (Hol.id.snd.fst.pair
        (((h.regularZ ho.w0).hol n trivial).comp Hol.id.snd.snd (fun _ hz => hz.2.2))))
      (fun _ hz => ⟨hz.1,hz.2.1,h.mapsTo ho.w0 n trivial hz.2.2⟩)).congr (fun _ _ => ?_)
    simp only [yaw_neg ho.ortho]

variable [ElemTheory]

lemma pivot (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    {Q'} (ho' : Q'ᵀ * Q' = 1) (h : High w (Q'-Q)) :
    Glyph P Q' w σ f where
  bound := hf.bound
  lifts_coord := hf.lifts_coord
  qhol := hf.qhol
  color := hf.color
  both := hf.both
  neutral := hf.neutral
  near_hol q hq θ x hx n := by
    intro g hg hd
    let φ := fun t => (g t).2.1
    have hp t (ht : t ∈ delta) : Price 0 (φ t - φ 0) := by
      have h₀ : High P.p (φ 0 - 0) := (hd zero_mem_delta).2.1
      have h₁ : High P.p (φ t - 0) := (hd ht).2.1
      zprice [h₀,h₁,ho.nonneg]
    have ha := Yaw.arc ho.ortho hg.snd.fst.neg
      (fun t ht => by simpa only [φ, neg_sub_neg, neg_sub] using (hp t ht).neg)
      (Yaw.arc ho' hg.snd.fst hp hg.snd.snd)
    refine (hf.near_hol q hq θ x hx n
      (hg.fst.pair (hg.snd.fst.pair ha)) ?_).congr ?_
    · intro t ht
      refine ⟨(hd ht).1,(hd ht).2.1,?_⟩
      have hm := Yaw.move ho.ortho
        (Yaw.frame ho.ortho ho' h (φ t) (g t).2.2) (-(φ t))
      rw [← Yaw.add ho.ortho, neg_add_cancel, Yaw.zero ho.ortho, kBall_eq (hd ht).2.2] at hm
      exact hm
    · intro t _
      simp only [← Yaw.add ho.ortho, add_neg_cancel, Yaw.zero ho.ortho]

end Foundation

/-! ## Analytic parameter and integration -/

namespace Foundation
section
variable [ArcTheory] [GlyphAPI.Algebra] {u : K → Rail A} {p : ℝ}

lemma coeff (ho : GlyphOK P Q w)
    (hu : ∀ t ∈ delta, Glyph P Q w σ (u t))
    (hd : ∀ t ∈ delta, Due (lane w) p (u t))
    (ha : ∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n, Arc (fun t => u t q θ x n)) (k) :
    Glyph P Q w σ (fun q θ x n => coeffZ (fun t => u t q θ x n) k) := by
  refine Glyph.closed ho (fun r => ?_)
  obtain ⟨m,v,b,hv,_,he⟩ := arc_interp_coeffZ
    (f := fun z : onboard (lane w) => fun t => (u t).eval z.1)
    (fun z => ha _ z.2.1 _ _ z.2.2 _)
    (fun t ht => ⟨_,fun z => (hd t ht).eval z.2⟩)
    zero_lt_one r k
  exact ⟨_, Glyph.sum (s := Finset.univ) ho
    (fun i _ => (Glyph.const ho (b i)).smul (hu (v i) ((hv i).high zero_lt_one)) ho),
    fun q hq θ x hx n => he ⟨(q,θ,x,n),hq,hx⟩⟩

lemma substitute (ho : GlyphOK P Q w)
    (hu : ∀ t ∈ delta, Glyph P Q w σ (u t))
    (hd : ∀ t ∈ delta, Due (lane w) p (u t))
    (ha : ∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n, Arc (fun t => u t q θ x n))
    {g : Rail K} (hg : Glyph P Q w σ g) {r} (h : Due (lane w) r g) (hr : 0 < r) :
    Glyph P Q w σ (fun q θ x n => u (g q θ x n) q θ x n) := by
  refine Glyph.closed ho (fun v => ?_)
  obtain ⟨m,hm⟩ := exists_nat_gt ((v-p)/r)
  refine ⟨_,Glyph.sum (s := Finset.range m) ho
    (fun k _ => (hg.pow ho k).smul (coeff ho hu hd ha k) ho),fun q hq θ x hx n => ?_⟩
  exact ((ha q hq θ x hx n).price_sub_sum_range
    (fun t ht => hd t ht q hq θ x hx n) hr (h q hq θ x hx n) m).mono
      (sub_le_iff_le_add'.mp ((div_lt_iff₀ hr).mp hm).le)

end

lemma integral [GenericTheory] [IntegrationTheory] [Neck.FamilyTheory] [Channel.Theory]
    {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {α U : Type} [Reps α U] {μ : MeasureZ α} [μ.Finite] {u : α → Rail A} {p : ℝ}
    (ho : GlyphOK P Q w)
    (hu : ∀ a ∈ μ.set, Glyph P Q w σ (u a))
    (hl : LiftsOn (fun z => (u z.1).eval z.2) (μ.set ×ˢ onboard (lane w)))
    (hd : ∀ a ∈ μ.set, Due (lane w) p (u a)) :
    Glyph P Q w σ (fun q θ x n => ∫ᶻ a, u a q θ x n ∂μ) := by
  have lift q (hq : Price 0 q) θ x (hx : x ∈ lane w) n :
      LiftsOn (fun a => u a q θ x n) μ.set :=
    hl.comp (LiftsOn.id.pair (LiftsOn.const (q,θ,x,n))) (fun _ ha => ⟨ha,hq,hx⟩)
  constructor
  · obtain ⟨_,hm⟩ := exists_price μ.mass
    exact ⟨_,fun q hq θ x hx n => price_integralZ_finite hm (lift q hq θ x hx n)
      (fun a ha => hd a ha q hq θ x hx n)⟩
  · have h : LiftsOn (fun z => ∫ᶻ a, (u a).eval z ∂μ) (onboard (lane w)) :=
      LiftsOn.integralZ_finite
        (hl.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ hz => ⟨hz.2,hz.1⟩))
    exact LiftsOn.coord_iff.mp h
  · intro q hq θ x hx n g hg h
    exact arc_integralZ_finite (fun a ha => (hu a ha).qhol q hq θ x hx n hg h)
      (fun _ ht => lift _ (by zprice [hq,(show High _ _ from h ht)]) θ x hx n)
  · intro q hq
    exact Channel.Color.integralZ ho.ready_aux
      (hl.comp (LiftsOn.id.fst.pair ((LiftsOn.const q).pair LiftsOn.id.snd))
        (fun _ hz => ⟨hz.1,hq,ho.far_sub hz.2⟩))
      (fun a ha => (hu a ha).color q hq)
  · intro q hq θ n
    exact Neck.both_integralZ neckGap_ok (fun a ha => (hu a ha).both q hq θ n)
      (hl.comp
        (LiftsOn.id.fst.pair ((LiftsOn.const q).pair ((LiftsOn.const θ).pair
          ((lifts_angle.comp ((LiftsOn.const neckWidth).mul LiftsOn.id.snd)
            (fun _ _ => trivial)).pair (LiftsOn.const n)))))
        (fun _ hz => ⟨hz.1,hq,neck_lane ho.w0 hz.2⟩))
      ⟨_,fun a ha _ hx => hd a ha q hq θ _ (neck_lane ho.w0 hx) n⟩
  · exact fun q hq θ θ' x hx n => integralZ_congr
      (fun a ha => (hu a ha).neutral q hq θ θ' x hx n)
  · intro q hq θ x hx n g hg h
    exact arc_integralZ_finite (fun a ha => (hu a ha).near_hol q hq θ x hx n hg h)
      (fun _ ht => lift q hq θ _ (ho.near_sub (near_stay ho.w0 hx (h ht).1)) _)

end Foundation

/-! ## Importing through-columns and endpoint-supported fields -/

namespace Foundation

section
omit [Loom]

lemma both_of_arc [Neck.NeckTheory] {u : K → A} (ha : Arc u)
    (hb : ∃ p, ∀ t ∈ delta, Price p (u t)) : Neck.Both neckGap u :=
  (Neck.Both.of_arc ha hb).restrict neckGap_ok (zero_mul _).symm .zero

lemma neck_arc [ArcTheory] [ElemTheory] : Arc (fun t => angle (neckWidth*t)) :=
  hol_angle 0 ((Arc.const neckWidth).mul Arc.id) (fun _ ht => by
    rw [kBall_eq_disc,mem_disc,sub_zero]
    unfold neckWidth
    zprice [mem_delta.mp ht])

lemma neck_small {t} (ht : t ∈ delta) : angle (neckWidth*t) ∈ disc (c 180) 0 := by
  rw [mem_disc,sub_zero]
  unfold neckWidth
  zprice [mem_delta.mp ht,val_angle (mon (c 185)*t)]

end

lemma cool [ArcTheory] [ElemTheory] [KmanTheory] [Neck.NeckTheory] [Channel.Theory]
    (ho : GlyphOK P Q w) {g : Channel.Field A} (hg : Channel.Cool P σ (c 180) g) :
    Glyph P Q w σ (fun _ => g) := by
  have hr := ho.wide180.ready
  obtain ⟨_,hp⟩ := hg.bounded ho.wide180
  have hc := (Channel.center_zero P).not_middle
  have sub := Channel.disc_sub_window (x := 0)
    (ho.wide180.broad.low_radius Channel.zero_halo hc)
  constructor
  · exact ⟨_,fun _ _ θ x hx => hp θ x (ho.lane_track hx)⟩
  · exact fun i => (hg i).lifts.comp LiftsOn.id.snd (fun _ hz => ho.lane_track hz.2)
  · exact fun _ _ _ _ _ _ => Hol.const _
  · exact fun _ _ => hg.mono ho.subreach_aux
  · intro q _ θ n
    have hθ : Arc (fun _ => θ) := Phase.arc_iff.mpr (fun _ => Arc.const _)
    exact both_of_arc
      (hg.hol_end hr _ Channel.zero_halo hc n
        (hθ.pair (neck_arc.pair (show Arc (fun _ => n) from Arc.const n.1)))
        (fun _ ht => ⟨trivial,sub (neck_small ht),mem_kBall⟩))
      ⟨_,fun _ ht => hp _ _ ((hr.window_radius Channel.zero_halo hc
        (sub (neck_small ht))).1) _⟩
  · exact fun _ _ θ θ' x hx =>
      hg.neutral x (ho.lane_track (ho.near_sub hx)) (ho.center hx).not_middle θ θ'
  · intro q _ θ x hx n v hv hd
    have hθ : Arc (fun _ => θ) := Phase.arc_iff.mpr (fun _ => Arc.const _)
    refine hg.hol_end hr _ Channel.zero_halo hc n
      (hθ.pair (hv.fst.pair (Yaw.arc ho.ortho hv.snd.fst (fun t ht => ?_) hv.snd.snd)))
      (fun t ht => ⟨trivial,sub ?_,?_⟩)
    · zprice [(show High _ _ from (hd ht).2.1),
        (show High _ _ from (hd zero_mem_delta).2.1), ho.nonneg]
    · have hy := near_price ho.w0 (near_stay ho.w0 hx (hd ht).1)
      change (v t).1 ∈ _
      zprice [hy]
    · rw [← Yaw.zero ho.ortho n]
      exact Yaw.ball ho.ortho ho.nonneg (hd ht).2.1 (kBall_anti ho.lt.le (hd ht).2.2)

section
variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable {g : K → KS2 → A} {p : ℝ}

lemma static
    (hl : LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ))
    (hp : ∀ x ∈ lane w, ∀ n, Price p (g x n))
    (hc : Channel.Color P σ (reach P) (fun _ => g))
    (hb : ∀ n, Neck.Both neckGap (fun X => g (angle (neckWidth * X)) n))
    (hn : ∀ x ∈ near w, ∀ n, Hol (fun z => g z.1 (yaw Q z.2.1 z.2.2))
      (relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n)) :
    Glyph P Q w σ (fun _ _ => g) where
  bound := ⟨_,fun _ _ _ => hp⟩
  lifts_coord := LiftsOn.coord_iff.mp (hl.comp LiftsOn.id.snd.snd (fun _ hz => ⟨hz.2,trivial⟩))
  qhol _ _ _ _ _ _ := Hol.const _
  color _ _ := hc
  both _ _ _ := hb
  neutral _ _ _ _ _ _ _ := rfl
  near_hol _ _ _ := hn

variable [Channel.Theory]

lemma ends_color (ho : GlyphOK P Q w)
    (hl : LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ))
    (hz : ∀ x ∈ Channel.middle P, ∀ n, g x n = 0)
    (he : ∀ x ∈ far P, x ∉ Channel.middle P → ∀ n,
      Hol (Function.uncurry g) (Channel.window x ((reach P).rad x) ×ˢ kBall P.p n)) :
    Channel.Color P σ (reach P) (fun _ => g) := by
  have hr := ho.good.ready_bare
  apply Channel.Color.of_mid
  · exact (Channel.Color.const σ hr 0).congr hr (fun _ x hx n => (hz x hx n).symm)
  · exact hl.comp LiftsOn.id.snd (fun _ hz => ⟨ho.far_sub hz,trivial⟩)
  · intro; intros; rfl
  · exact fun x hx hm _ n => (he x hx hm n).comp ((Hol.const x).pair Hol.id)
      (fun _ hy => ⟨Channel.self_mem_window ..,hy⟩)
  · exact fun x hx hm _ n => he x hx hm n
      (((Arc.const x).add ((Arc.const _).mul Arc.id)).pair
        (show Arc (fun _ => n) from Arc.const n.1))
      (fun t ht => ⟨⟨t,ht,rfl⟩,mem_kBall⟩)

lemma core (ho : GlyphOK P Q w)
    (hl : LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ))
    (hp : ∀ x ∈ lane w, ∀ n, Price p (g x n))
    (hz : ∀ x ∈ lane w, ¬ Channel.Center P x → ∀ n, g x n = 0)
    (he : ∀ x ∈ far P, Channel.Center P x → ∀ n,
      Hol (Function.uncurry g) (relBall P.p x ×ˢ kBall P.p n)) :
    (∀ n, Neck.Both neckGap (fun X => g (angle (neckWidth * X)) n)) →
    (∀ x ∈ near w, ∀ n, Hol (fun z => g z.1 (yaw Q z.2.1 z.2.2))
      (relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n)) →
    Glyph P Q w σ (fun _ _ => g) :=
  static (P := P) (Q := Q) (σ := σ) hl hp
    (ends_color ho hl (fun x hx => hz x (ho.far_sub (ho.middle_sub hx)) hx.2.1) (by
      intro x hx hm n
      rcases ho.ends hx hm with hc|hedge
      · rw [GlyphOK.window_center hc (far_pos ho.nonneg hx).ne']
        exact he x hx hc n
      · refine (Hol.const 0).congr (fun y hy => ?_)
        obtain ⟨hy',he'⟩ := ho.edge_stay hx hedge hy.1
        exact (hz _ (ho.far_sub hy') (ho.good.not_center he') _).symm))

variable [Neck.ExpansionTheory]

lemma buried (ho : GlyphOK P Q w)
    (hl : LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ))
    (hp : ∀ x ∈ lane w, ∀ n, Price p (g x n))
    (hz : ∀ x ∈ far P, ∀ n, g x n = 0) :
    (∀ x ∈ near w, ∀ n, Hol (fun z => g z.1 (yaw Q z.2.1 z.2.2))
      (relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n)) →
    Glyph P Q w σ (fun _ _ => g) :=
  static hl hp
    ((Channel.Color.const σ ho.ready_aux 0).congr ho.ready_aux (fun _ x hx n => (hz x hx n).symm))
    (fun n => (Neck.Both.const neckGap_ok 0).congr
      (fun _ hx => (hz _ (Pulse.far_closed (neck_interval hx)) n).symm))

lemma edge (ho : GlyphOK P Q w)
    (hl : LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ))
    (hp : ∀ x ∈ lane w, ∀ n, Price p (g x n))
    (hz : ∀ x ∈ lane w, ¬ Channel.Edge P x → ∀ n, g x n = 0)
    (he : ∀ x ∈ far P, Channel.Edge P x → ∀ n,
      Hol (Function.uncurry g) (Channel.window x (mon (c 180) + |depth x|) ×ˢ kBall P.p n)) :
    Glyph P Q w σ (fun _ _ => g) := by
  have hz' x (hx : x ∈ lane w) (hc : Channel.Center P x) n : g x n = 0 :=
    hz x hx (fun h => ho.good.not_center h hc) n
  apply static hl hp
  · refine ends_color ho hl (fun x hx => hz x (ho.far_sub (ho.middle_sub hx)) hx.2.2) ?_
    intro x hx hm n
    rcases ho.ends hx hm with hc|hedge
    · refine (Hol.const 0).congr (fun y hy => ?_)
      obtain ⟨hy',hc'⟩ := ho.center_stay hx hc hy.1
      exact (hz' _ (ho.far_sub hy') hc' _).symm
    · rw [ho.radius_edge hedge]
      exact he x hx hedge n
  · exact fun n => (Neck.Both.const neckGap_ok 0).congr
      (fun _ hx => (hz' _ (neck_lane ho.w0 hx) (ho.neck_center hx) n).symm)
  · intro x hx n
    refine (Hol.const 0).congr (fun y hy => ?_)
    have hy' := near_stay ho.w0 hx hy.1
    exact (hz' _ (ho.near_sub hy') (ho.center hy') _).symm

end

end Foundation

/-! ## Providers -/

theorem glyphFamilies [ArcTheory] [GenericTheory] [IntegrationTheory] [Neck.FamilyTheory]
    [Channel.Theory] [GlyphAPI.Algebra] : GlyphAPI.Families :=
  ⟨Foundation.integral, Foundation.coeff, Foundation.substitute⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.glyphGeometry
  SmoothBranching.ADS.Screen.Pulse.glyphRegularity
  SmoothBranching.ADS.Screen.Pulse.glyphFamilies

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
