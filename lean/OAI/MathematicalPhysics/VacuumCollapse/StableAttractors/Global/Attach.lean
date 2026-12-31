module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Tidal readings and launch frames

Naturality under isometry. Comparisons using frames at crossing vs. at launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Attach

set_option autoImplicit false

noncomputable section

open scoped Accelerate FastAdditive

open Set Filter Topology
open Continuation

@[expose] public section

variable {S : ST} (base : Set S) (e : Icc (0 : ℝ) 1 → Continuation S)
  (u : S.TanPt) (b : ℝ) (region : Set S)

/-- Common observer rest frame at crossing. We express "common" directly
by identification in shared crossing coordinates: an open set W with
a marked point z maps by C² embedding to each spacetime, at z hitting
the same observer's crossing there. Membership in the old spacetime and
the old point agree throughout W. The frames have common coordinate
components. -/
def CommonFrame (F : Icc (0 : ℝ) 1 → Mat 4) : Prop :=
  (∀ c, (e c).Frame u b (F c)) ∧
  ∃ W z φ, ∃ G : Mat 4, CrossingPassage e u b region W z φ ∧
    ∀ c, ((Atlas.euclid W).diff (e c).T.toAtlas (φ c) z).mm G = F c

/-- After crossing, **each single** sufficiently early tidal matrix
distinguishes the entire family, using a common frame. -/
def AtCrossing : Prop :=
  ∃ F, CommonFrame e u b region F ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ c, δ ∈ (e c).T.times ((e c).pos u b) ((e c).velocity u b)) ∧
      Function.Injective (fun c => (e c).T.tide ((e c).pos u b) (F c) δ)

end

variable {S T : ST} {base region : Set S} {Λ : ℝ} {J : ℕ}

/-! ## Tidal readings and isometries -/

public lemma column (a b : Mat 4) (i) : (a.mm b).col i = a.mv (b.col i) := rfl

public lemma one (hs : S.Regular 2) : S.Regular 1 := hs.of_le (by decide)
public lemma two (hs : S.Regular 40) : S.Regular 2 := hs.of_le (by decide)

lemma transport_map {f : S → T} (hs : S.Regular 2) (ht : T.Regular 2)
    (hf : S.Map T.toAtlas 2 f) (hg : S.PreservesMetric T f)
    {p : S} {v} {t : ℝ} (hr : t ∈ S.times p v) :
    let D := S.diff T.toAtlas f
    let v' := (D p).mv v
    t ∈ T.times (f p) v' ∧
    f (S.shoot p v t) = T.shoot (f p) v' t ∧
    ∀ a, (T.transport (f p) v' t).mv ((D p).mv a) =
      (D (S.shoot p v t)).mv ((S.transport p v t).mv a) := by
  intro D v'
  have hp := ST.mem_of_time hr
  have hz := (ST.zero_mem_times (v := v)).mpr hp
  have h := hs.geodesic_shoot p v
  have g := h.map (one hs) (one ht) hf hg
  have e₀ : (f ∘ S.shoot p v) 0 = f p := congrArg f (ST.shoot_zero hp _)
  have e₁ : S.pushAlong T f (S.shoot p v) (S.shootVel p v) 0 = v' := by
    rw [ST.pushAlong, ST.shoot_zero hp, ST.shootVel_zero hp]
  obtain ⟨tr, tx, -⟩ := g.eq_shoot ht ST.ordConnected_times hz e₀ e₁
  refine ⟨tr hr, tx hr, fun a => ?_⟩
  have par := (ST.parallel_map (one hs) (one ht)
    (fun _ ha => hf.mapAt (h.maps ha))
    (fun _ ha => (hg.metricIsoAt hf (h.maps ha)).metric)
    h.tangent).mpr (hs.parallel_transport _ _ a)
  have e := ht.transport_eq g par ST.ordConnected_times hz hr
  rw [e₀, e₁, sub_zero, ST.pushAlong, ST.shoot_zero hp, hs.transport_zero hp, Mat.one_mv] at e
  exact e

/-- Readings transported by an isometry. -/
public lemma tide_map {f : S → T} (hs : S.Regular 2) (ht : T.Regular 2)
    (hf : S.Map T.toAtlas 2 f) (hg : S.PreservesMetric T f)
    {p : S} {F : Mat 4} {t : ℝ}
    (hr : t ∈ S.times p (F.col 0)) :
    let F' := (S.diff T.toAtlas f p).mm F
    t ∈ T.times (f p) (F'.col 0) ∧
    S.tide p F t = T.tide (f p) F' t := by
  intro F'
  obtain ⟨tr, tx, tv⟩ := transport_map hs ht hf hg hr
  have hp := (hs.geodesic_shoot _ _).maps hr
  have hA :
      (T.transport (f p) (F'.col 0) t).mm F' =
        (S.diff T.toAtlas f (S.shoot p (F.col 0) t)).mm ((S.transport p (F.col 0) t).mm F) := by
    funext i j
    exact congrFun (tv (F.col j)) i
  refine ⟨tr, ?_⟩
  unfold ST.tide
  dsimp only
  change _ = T.shoot _ (F'.col 0) t at tx
  rw [hA, ← tx, ST.riem_map (hg.metricIsoAt hf hp) hs ht hp]
  rw [← Arr4.pull_mm]

/-! ## Transported vectors also match at crossing -/

open Atlas
variable {u : S.TanPt} {b : ℝ}

def carried (e : Continuation S) (u : S.TanPt) (t : ℝ) : Mat 4 :=
  (e.T.transport (e.incl u.base) (e.initial u) t).mm
    (S.diff e.T.toAtlas e.incl u.base)

def lift (e : Continuation S) (u : S.TanPt) (a : X 4) (t : ℝ) : e.T.TanPt :=
  ⟨e.pos u t, (carried e u t).mv a⟩

section
variable {e : Continuation S} (he : e.Good base Λ J)
  (hb : e.Crosses base u b) (hh : S.Halt u b)

include he in
lemma lift_eq (hs : S.Regular 2) (a : X 4) {t} (ht : t ∈ S.times u.base u.vec) :
    lift e u a t = S.tanMap e.T.toAtlas e.incl
      ⟨S.shoot u.base u.vec t, (S.transport u.base u.vec t).mv a⟩ := by
  obtain ⟨-, tx, tv⟩ := transport_map hs (two he.regular) he.iso.emb.toMap he.iso.metric ht
  refine TanPt.ext tx.symm ?_
  change (carried e u t).mv a = _
  rw [carried, Mat.mm_mv]
  exact tv a

include he hb in
lemma lift_cont (a : X 4) :
    let I := e.T.times (e.incl u.base) (e.initial u)
    e.pos u b ∈ e.T.pts ∧
    Tendsto (e.pos u) (𝓝[I] b) (𝓝[e.T.pts] (e.pos u b)) ∧
    Tendsto (lift e u a) (𝓝[I] b) (𝓝[e.T.tan.pts] (lift e u a b)) := by
  have reg := two he.regular
  have g := reg.geodesic_shoot (e.incl u.base) (e.initial u)
  have tg := g.tangent b hb.time
  refine ⟨g.maps hb.time, tg.tendsto, tendsto_nhdsWithin_iff.mpr ⟨?_, tg.mem⟩⟩
  have gd := (one reg).good
  obtain ⟨c, hc, hp⟩ := gd.cover _ (g.maps hb.time)
  refine (tendsto_tan_iff gd (gd.isChart hc) hp).mpr ⟨tg.tendsto, ?_⟩
  simp only [lift, carried, Mat.mm_mv]
  exact HasDerivWithinAt.continuousWithinAt
    (reg.parallel_transport _ _ _ b hb.time hc hp)

include he hh in
lemma filter_le (hs : S.Regular 2) :
    𝓝[<] b ≤ 𝓝[e.T.times (e.incl u.base) (e.initial u)] b :=
  le_inf nhdsWithin_le_nhds <| le_principal_iff.mpr <|
    mem_of_superset (Ico_mem_nhdsLT hh.1) fun _ ht =>
    (transport_map hs (two he.regular) he.iso.emb.toMap he.iso.metric (hh.2.1 ht)).1

end

lemma carried_eq {e d : Continuation S} (hs : S.Regular 2) (hh : S.Halt u b)
    (he : e.Good base Λ J) (hd : d.Good base Λ J)
    (ce : e.Crosses base u b) (cd : d.Crosses base u b)
    {f : e.T → d.T} (hf : e.T.MapAt d.T.toAtlas 2 f (e.pos u b))
    (ha : ∀ᶠ x in 𝓝[e.T.pts] (e.pos u b), ∀ q ∈ S.pts, e.incl q = x → f x = d.incl q) :
    (e.T.diff d.T.toAtlas f (e.pos u b)).mm (carried e u b) = carried d u b := by
  apply Mat.ext_mv
  intro a
  -- both lifted vectors have the same limit
  have E := (one (two he.regular)).good
  have D := (one (two hd.regular)).good
  obtain ⟨hp, pos, lift₁⟩ := lift_cont he ce a
  have le := filter_le he hh hs
  let tf := e.T.tanMap d.T.toAtlas f
  have l₁ : Tendsto (tf ∘ lift e u a) (𝓝[<] b) (𝓝 (tf (lift e u a b))) :=
    (hf.tan (z := lift e u a b) (k := 1) E D hp).cont.tendsto.comp (lift₁.mono_left le)
  have l₂ := (lift_cont hd cd a).2.2.mono_left (filter_le hd hh hs)
  rw [Mat.mm_mv]
  refine congrArg TanPt.vec (tendsto_nhds_unique (l₁.congr' ?_) (l₂.mono_right nhdsWithin_le_nhds))
  filter_upwards [Ico_mem_nhdsLT hh.1, (pos.mono_left le).eventually <|
    (hf.eventually E D hp).and (eventually_eventually_nhdsWithin.mpr ha)] with t ht hx
  rw [ce.past ht, Function.comp_apply] at hx
  let q := S.shoot u.base u.vec t
  have tm := hh.2.1 ht
  have hq : q ∈ S.pts := (hs.geodesic_shoot _ _).maps tm
  have di := he.iso.emb.mapAt hq
  have eq : f ∘ e.incl =ᶠ[𝓝[S.pts] q] d.incl :=
    ((di.tendsto.eventually hx.2).and self_mem_nhdsWithin).mono fun _ h => h.1 _ h.2 rfl
  dsimp only [tf, Function.comp_apply]
  rw [lift_eq he hs _ tm, lift_eq hd hs _ tm, ← MapAt.tanMap_comp
    (hx.1.of_le (by decide)) (di.of_le (by decide)) hs.good E D hq]
  dsimp only [tanMap]
  rw [Atlas.diff_congr hs.good hq eq, eq.self_of_nhdsWithin hq]

variable {e : Icc (0 : ℝ) 1 → Continuation S}

lemma transition {F} (hs : S.Regular 2) (hh : S.Halt u b)
    (he : ∀ c, (e c).Good base Λ J) (ce : ∀ c, (e c).Crosses base u b)
    (cf : CommonFrame e u b region F) (c d) :
    ∃ A : Mat 4, A.mm (F c) = F d ∧
      A.mm (carried (e c) u b) = carried (e d) u b := by
  obtain ⟨-, W, z, φ, G, ⟨wo, hz, emb, center, ov⟩, hφ⟩ := cf
  have C := (one (two (he c).regular)).good
  have D := (one (two (he d).regular)).good
  let M := euclid W
  have B : M.Good 2 := good_euclid (thick_of_isOpen wo)
  have em := emb c
  have hc := em.mapAt hz
  have hc₁ := hc.of_le (show 1 ≤ 2 by decide)
  have det := em.det hz
  obtain ⟨g, hg, li, ri⟩ := hc.exists_inverse B C hz (by decide) det
    (hc₁.onto B C ((open_euclid wo).interior B hz) det)
  let f := φ d ∘ g
  let TC := (e c).T.toAtlas
  let TD := (e d).T.toAtlas
  have hf : TC.MapAt TD 2 f (φ c z) :=
    ((emb d).mapAt (hg.mem.self_of_nhdsWithin (em.maps hz))).comp hg C B D (em.maps hz)
  refine ⟨TC.diff TD f (φ c z), ?_, ?_⟩
  · have eq : f ∘ φ c =ᶠ[𝓝[M.pts] z] φ d := li.mono fun _ hx => congrArg (φ d) hx
    rw [← hφ c, ← Mat.mm_assoc,
      ← (hf.of_le (by decide)).diff_comp hc₁ B C D hz,
      Atlas.diff_congr B hz eq]
    exact hφ d
  · have near : ∀ᶠ x in 𝓝[TC.pts] (φ c z), ∀ q ∈ S.pts,
        (e c).incl q = x → f x = (e d).incl q :=
      (ri.and hg.mem).mono fun _ hx _ hq eq => (ov _ hx.2 _ hq c (hx.1.trans eq.symm)).2 d
    rw [center c] at hf near ⊢
    exact carried_eq hs hh (he c) (he d) (ce c) (ce d) hf near

/-! ## Reading from any launch frame -/

section
open scoped TensRing
variable {R : Mat 4} (hR : R.col 0 = (Mat.one 4).col 0)
include hR

lemma electric_pull (A : Arr4 4) (i j) :
    A.pull R 0 i 0 j = Mat.pull (fun i j => A 0 i 0 j) R i j := by
  rw [Arr4.pull, hR, Mat.pull_apply]
  unfold Arr4.eval Mat.bil Mat.col Mat.one
  tens_ring

lemma reading_pull {d : Continuation S} (reg : d.T.Regular 2)
    {L F : Mat 4} (hL : L.col 0 = u.vec)
    (hf : F.col 0 = d.velocity u b) (hr : F = ((carried d u b).mm L).mm R)
    (hb : b ∈ d.T.times (d.incl u.base) (d.initial u)) {δ}
    (ht : b + δ ∈ d.T.times (d.incl u.base) (d.initial u)) :
    d.T.tide (d.pos u b) F δ = (d.reading u L (b + δ)).pull R := by
  have ei : (d.axes u L).col 0 = d.initial u := by rw [axes, column, hL]; rfl
  rw [reading, ST.tide, ST.tide, ei, hf]
  dsimp only [velocity, pos]
  rw [reg.shoot_add hb ht, reg.transport_add hb ht]
  rw [hr, carried, Mat.mm_assoc _ _ L, ← Mat.mm_assoc _ _ R, Arr4.pull_mm, axes]
  rw [← Mat.mm_assoc _ _ (Mat.mm _ L)]
  exact funext fun i => funext fun j => electric_pull hR _ i j

end

public lemma atLaunch (hs : S.Regular 2) (hu : u ∈ S.launch base) (hh : S.Halt u b)
    (he : ∀ c, (e c).Good base Λ J) (ce : ∀ c, (e c).Crosses base u b)
    (h : AtCrossing e u b region) : Through e u b region ∧ EarlyDistinction e u b := by
  obtain ⟨F, cf, ev⟩ := h
  refine ⟨?_, (hs.oriented _ hu.1).lorentz.exists_frame_at hu.2.2.2, ?_⟩
  · obtain ⟨_, _, _, _, h, -⟩ := cf.2
    exact ⟨_, _, _, h⟩
  have ts : Tendsto (· - b) (𝓝[>] b) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, mem_of_superset self_mem_nhdsWithin
      (fun x hx => show 0 < x - b from sub_pos.mpr hx)⟩
    rw [← sub_self b]
    exact continuousWithinAt_id.sub_const b
  filter_upwards [ts.eventually ev] with t ht
  obtain ⟨δ, rfl⟩ : ∃ δ, t = b + δ := ⟨_, (add_sub_cancel b t).symm⟩
  rw [add_sub_cancel_left] at ht
  have reg c := two (he c).regular
  have tm c := ((reg c).times_add (ce c).time).mpr (ht.1 c)
  refine ⟨tm, fun L hL lv c d eq => ht.2 ?_⟩
  let K := (carried (e c) u b).mm L
  let R := K.inv.mm (F c)
  have det : K.det ≠ 0 := by
    dsimp [K, carried]
    rw [Mat.det_mm, Mat.det_mm]
    exact mul_ne_zero (mul_ne_zero ((reg c).transport_det (ce c).time)
      ((he c).iso.emb.det hu.1)) hL.det
  have rc : F c = K.mm R := by
    dsimp only [R]; rw [← Mat.mm_assoc, Mat.mm_inv det, Mat.one_mm]
  have fc i := (cf.1 i).2
  have hR : R.col 0 = (Mat.one 4).col 0 := by
    apply K.mv_injective det
    rw [← column, ← rc, fc, ← column, Mat.mm_one]
    dsimp only [K, carried]
    rw [column, lv, Mat.mm_mv]
    exact ((reg c).transport_vel (ce c).time).symm
  have rd : F d = ((carried (e d) u b).mm L).mm R := by
    obtain ⟨A, af, ac⟩ := transition hs hh he ce cf c d
    rw [← af, rc, ← ac, Mat.mm_assoc _ _ L, ← Mat.mm_assoc A _ R]
  exact (reading_pull hR (reg c) lv (fc c) rc (ce c).time (tm c)).trans
    ((congrArg (fun a : Mat 4 => a.pull R) eq).trans
    (reading_pull hR (reg d) lv (fc d) rd (ce d).time (tm d)).symm)

/-! ## Misc. frame lemmas -/

/-- Desired inputs for a horizon reading. -/
@[expose] public def Rest (S : ST) (p : S) (F : Mat 4) : Prop :=
  OrthoFrame (S.g p) F ∧ S.Timelike p (F.col 0)

public lemma exists_rest {p : S} (hs : S.Regular 2) (hp : p ∈ S.pts) :
    ∃ F, Rest S p F := by
  let v := -(S.g p).inv.mv (S.τ p)
  let a := -(S.g p).bil v v
  have ht : Timelike (S.g p) (S.τ p) v := (hs.oriented _ hp).timelike_dual
  have ha : 0 < a := neg_pos.mpr ht.1
  have hsquare := Real.sq_sqrt ha.le
  let w := (Real.sqrt a)⁻¹ • v
  have hw : (S.g p).bil w w = -1 := by
    rw [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, hsquare,
      show (S.g p).bil v v = -a from (neg_neg _).symm, mul_neg, inv_mul_cancel₀ ha.ne']
  obtain ⟨F, fg, fv⟩ := (hs.lorentz hp).exists_frame_at hw
  exact ⟨F, fg, fv.symm ▸ ht.smul (by positivity)⟩

public lemma tick_near (i : Fin 44) :
    Tendsto (fun δ => tick δ i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun δ => tick δ i) 0 := by unfold tick; fun_prop
  simpa only [ContinuousWithinAt, tick, zero_mul] using hc.continuousWithinAt (s := Ioi 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Attach
