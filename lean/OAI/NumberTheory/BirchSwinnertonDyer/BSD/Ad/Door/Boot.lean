module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.VisitCore
import Mathlib.Analysis.Convex.Contractible

/-!
# Pads and gaps

Local disks and geometry for a step (compact or arc).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Metric RS Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U} {f : ℂ → Univ t.base} {u v : Univ t.base} {r : ℝ}

/-- Chart by local offset coordinate. -/
structure Pads (f : ℂ → Univ t.base) (u : Univ t.base) (r : ℝ) : Prop where
  center : f 0 = u
  cont : ContinuousOn f (ball 0 r)
  coord (z) (hz : ‖z‖ < r) : Line.z (f z) = Line.z u + z

lemma Pads.continuousAt (hf : Pads f u r) {z} (hz : ‖z‖ < r) : ContinuousAt f z :=
  hf.cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))

lemma pads (hr : 0 < r) (hu : ball (Line.z u) r ⊆ B.U) :
    ∃ f, Pads f u r := by
  have hm : Set.MapsTo (Line.z u + ·) (ball 0 r) B.U :=
    fun z hz => hu (by simpa [dist_eq_norm_sub] using hz)
  have h0 : (0:ℂ) ∈ ball 0 r := mem_ball_self hr
  let := (convex_ball ..).contractibleSpace ⟨_,h0⟩
  obtain ⟨f,hc,he,hf⟩ := Line.exists_lift isOpen_ball
    (by unfold IsSimplyConnected; infer_instance) (by fun_prop) hm h0 (add_zero _).symm
  exact ⟨_,hf,hc,fun _ h => he (mem_ball_zero_iff.mpr h)⟩

private lemma along {ι : Type*} {l : Filter ι}
    {a b : ι → Univ t.base} (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 u))
    (he : Line.z ∘ a =ᶠ[l] Line.z ∘ b) :
    a =ᶠ[l] b := by
  obtain ⟨p,hp,hz⟩ := Line.local_z u
  rw [hz] at he
  filter_upwards [ha (p.open_source.mem_nhds hp), hb (p.open_source.mem_nhds hp), he]
    with i ha hb he
  exact p.injOn ha hb he

lemma tendsto_road (u : Univ t.base) : Tendsto (road u) (𝓝 0) (𝓝 u) := by
  simpa [road_zero] using (road_motion u).self_of_nhds.1.tendsto

lemma small_disc {z : ℂ} (hz : ‖z‖ < r) : ∀ᶠ w in 𝓝 z, ‖w‖ < r :=
  continuous_norm.continuousAt.tendsto.eventually (eventually_lt_nhds hz)

lemma small_disc_zero (hr : 0 < r) : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < r :=
  small_disc (by simpa)

lemma Pads.ét (hf : Pads f u r) {z} (hz : ‖z‖ < r) : ÉtAt f z := by
  rw [← (Line.ét_z _).comp_étAt_iff (hf.continuousAt hz)]
  have ha : ÉtAt (Line.z u + ·) z :=
    étAt_complex.mpr ⟨analyticAt_const.add analyticAt_id, by simp⟩
  exact ha.congr ((small_disc hz).mono fun w hw => (hf.coord w hw).symm)

lemma Pads.tendsto (hf : Pads f u r) (hr : 0 < r) : Tendsto f (𝓝 0) (𝓝 u) :=
  hf.center ▸ (hf.continuousAt (by simpa)).tendsto

lemma Pads.on_road (hf : Pads f u r) (hr : 0 < r) : f =ᶠ[𝓝 0] road u := by
  apply along (hf.tendsto hr) (tendsto_road u)
  filter_upwards [small_disc_zero hr, road_motion u] with z hz he
  exact (hf.coord z hz).trans he.2.symm

abbrev spanY (u v : Univ t.base) := Line.z v - Line.z u

lemma tendsto_spanY (u : Univ t.base) : Tendsto (spanY u) (𝓝 u) (𝓝 0) := by
  simpa using (Line.continuous_z.continuousAt (x:=u)).tendsto.sub_const (Line.z u)

lemma Pads.near (hf : Pads f u r) (hr : 0 < r) :
    f ∘ spanY u =ᶠ[𝓝 u] id := by
  apply along ((hf.tendsto hr).comp (tendsto_spanY u)) tendsto_id
  filter_upwards [(tendsto_spanY u).eventually (small_disc_zero hr)] with v hv
  simpa [spanY] using hf.coord _ hv

lemma Pads.shift (hf : Pads f u r) {z} (hz : ‖z‖ < r) (hv : f z = v)
    {s : ℝ} (hs : ‖z‖ + s ≤ r) :
    Pads (fun w => f (z + w)) v s := by
  have hb {w} (hw : ‖w‖ < s) : ‖z+w‖ < r :=
    (norm_add_le ..).trans_lt ((by gcongr : ‖z‖+‖w‖ < ‖z‖ + s).trans_le hs)
  exact ⟨by simp [hv], hf.cont.comp' (by fun_prop)
      (fun _ hw => mem_ball_zero_iff.mpr (hb (mem_ball_zero_iff.mp hw))),
    fun _ hw => by rw [hf.coord _ (hb hw),← hv,hf.coord _ hz,add_assoc]⟩

lemma Pads.road_shift (hf : Pads f u r) {z} (hz : ‖z‖ < r) (hv : f z = v) :
    (fun w => f (z+w)) =ᶠ[𝓝 0] road v :=
  (hf.shift hz hv (s := r-‖z‖) (by linarith)).on_road (by linarith)

/-- Clearance for step endpoints. -/
structure Dock (r : ℝ) (u : Univ t.base) : Prop where
  bound : ‖Line.z u‖ ≤ r⁻¹
  clear : ball (Line.z u) (4*r) ⊆ B.U

structure Gap (r : ℝ) (u v : Univ t.base) : Prop where
  pos : 0 < r
  le_one : r ≤ 1
  src : Dock r u
  tgt : Dock r v
  sep : 4*r ≤ ‖spanY u v‖

lemma Dock.soon (u : Univ t.base) : ∀ᶠ r in 𝓝[>] (0:ℝ), Dock r u := by
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp (B.minus.isOpen_U.mem_nhds (Line.z_mem u))
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show 0 < δ/4 by positivity)),
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop ‖Line.z u‖] with r hr hb
  exact ⟨hb,(ball_subset_ball (by linarith : 4*r ≤ δ)).trans h⟩

lemma Gap.soon (h : Line.z u ≠ Line.z v) : ∀ᶠ r in 𝓝[>] (0:ℝ), Gap r u v := by
  have hd : 0 < ‖spanY u v‖/4 := div_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)) (by norm_num)
  filter_upwards [Dock.soon u,Dock.soon v, nhdsWithin_le_nhds (eventually_lt_nhds hd),
    eventually_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)]
    with r hu hv he hp h1
  exact ⟨hp,h1.le,hu,hv,by linarith⟩

/-- Geometry of compact steps. -/
@[expose] def Nibble (u v : Univ t.base) : Prop :=
  Line.z u ≠ Line.z v ∧ ∃ R : ℝ, R ∈ Set.Ioc (0:ℝ) (1/2) ∧
    ‖spanY u v‖ ≤ R^2 / 16 ∧ ∃ f, Pads f u (8*R) ∧ f (spanY u v) = v

private lemma dense_alg : Dense (Plate.alg : Set ℂ) := by
  have hi : Complex.I ∈ Plate.alg := by
    rw [Plate.mem_alg]
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Complex.I_sq, ← Plate.mem_alg]; exact neg_mem (one_mem _)
  intro z
  rw [← Complex.re_add_im z]
  apply Rat.denseRange_cast.induction_on₂
    (p:=fun x y : ℝ => ↑x + ↑y * Complex.I ∈ closure (Plate.alg : Set ℂ))
    (isClosed_closure.preimage (by fun_prop))
  intro x y
  push_cast
  exact subset_closure (SetLike.mem_coe.mpr (add_mem (by simp)
    (mul_mem (by simp) hi)))

lemma dense_post : DenseRange (Post.pt (B:=B) (t:=t)) :=
  (dense_alg.preimage Line.local_z.isOpenMap).mono (fun _ hx => ⟨⟨_,hx⟩,rfl⟩)

private lemma nibble_near (u : Univ t.base) :
    ∀ᶠ p in (𝓝 u) ×ˢ (𝓝 u), p.1 ≠ p.2 → Nibble p.1 p.2 := by
  obtain ⟨r,hr,hu,hr1⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))).and
    ((Dock.soon u).and (nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)))).exists
  replace hr : 0 < r := hr
  obtain ⟨f,hf⟩ := pads (by positivity) hu.clear
  have he := hf.near (by positivity)
  have ht : Tendsto (fun p => spanY p.1 p.2) ((𝓝 u) ×ˢ (𝓝 u)) (𝓝 0) := by
    have ht := (Line.continuous_z.continuousAt (x:=u)).tendsto
    simpa using (ht.comp tendsto_snd).sub (ht.comp tendsto_fst)
  filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually he,
    ((tendsto_spanY u).comp tendsto_fst).eventually (small_disc_zero hr),
    ht.eventually (small_disc_zero (show 0 < (r/4)^2/16 by positivity))]
    with ⟨x,y⟩ hx hy hb hd
  dsimp only [Function.comp_apply,id_eq] at hx hy hb
  intro hn
  refine ⟨fun e => hn (hx.symm.trans (?_ : _ = y)), r/4,⟨by positivity,by linarith⟩,
    hd.le,_,hf.shift (by linarith) hx (by linarith), ?_⟩
  · simpa only [spanY,e]
  · rwa [show spanY u x + spanY x y = spanY u y by unfold spanY; abel]

/-- Any post can be reached by compact steps. -/
lemma nibble_to {P : Post B t → Prop} {p : Post B t} (hp : P p)
    (step : ∀ x y : Post B t, Nibble x.pt y.pt → P x → P y)
    (q : Post B t) : P q := by
  by_contra hq
  let s := {x | P x}
  have hd : Set.univ ⊆ closure (Post.pt '' s) ∪ closure (Post.pt '' sᶜ) := by
    rw [← closure_union, ← Set.image_union, Set.union_compl_self,
      Set.image_univ,dense_post.closure_range]
  obtain ⟨u,-,hu,hv⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure hd
    ⟨_,trivial,subset_closure ⟨p,hp,rfl⟩⟩ ⟨_,trivial,subset_closure ⟨q,hq,rfl⟩⟩
  obtain ⟨_,ha,_,hb,h⟩ := mem_prod_iff.mp (nibble_near u)
  obtain ⟨_,hx,x,hpx,rfl⟩ := mem_closure_iff_nhds.mp hu _ ha
  obtain ⟨_,hy,y,hpy,rfl⟩ := mem_closure_iff_nhds.mp hv _ hb
  have he : x.pt ≠ y.pt := fun e => hpy (Post.ext e ▸ hpx)
  exact hpy (step x y (h (a := (x.pt,y.pt)) ⟨hx,hy⟩ he) hpx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
