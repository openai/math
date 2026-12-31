module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs

/-!
# Elementary lemmas for the cylinder
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter Kerr
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {c : Cyl} {k j M : ℕ} {f : V 3 → ℝ} {P Q z : V 4} {n : V 3} {s t : ℝ}
  {r r' : Ray} {S : Set (V 4)}

namespace Cyl

lemma face_zero (c : Cyl) (s t : ℝ) (n : V 3) : c.face s t n 0 = t := rfl

namespace Good

lemma sliced (h : c.Good k M) (hz : z ∈ c.dom) : Sliced (c.g z) :=
  (h.sliced_near _ hz).self_of_nhds

lemma depth_lt (h : c.Good k M) (hz : z ∈ c.dom) : x z < 2 :=
  hz.2.2.trans_lt h.w_lt

lemma mem_dom (h : c.Good k M) (ht : z 0 ∈ c.times) (hx : x z = 0) : z ∈ c.dom :=
  ⟨ht, by rw [hx]; exact ⟨le_rfl, h.w_pos.le⟩⟩

lemma interior_mem (h : c.Good k M) (hs : s ∈ c.times) (hst : s < t) :
    t ∈ interior c.times :=
  interior_maximal (fun _ hu => h.up (le_of_lt hu) hs) isOpen_Ioi hst

lemma sub_ambient (h : c.Good k M) : c.dom ⊆ c.ambient :=
  fun _ hz => ⟨(h.smooth _ hz).base, h.sliced_near _ hz⟩

lemma nice (h : c.Good k M) : c.Nice := ⟨_, _, h⟩

lemma of_le (h : c.Good k M) (hj : 2 ≤ j) (le : j ≤ k) : c.Good j M :=
  { h with order := hj
           smooth := fun _ hz => ⟨(h.smooth _ hz).base, fun a ha e =>
             ((h.smooth _ hz).power a ha e).of_le (by exact_mod_cast le)⟩ }

end Good

lemma Edge.of_le (e : c.Edge k f) (le : j ≤ k) : c.Edge j f :=
  { e with smooth := fun n hn => (e.smooth n hn).of_le (by exact_mod_cast le) }

lemma Edge.lt (e : c.Edge j f) (h : c.Good k M) (hn : rad n = 1) : f n < 2 :=
  lt_trans (e.val n hn).2 h.w_lt

lemma Edge.x_edgePt (e : c.Edge j f) (h : c.Good k M) (hn : rad n = 1) :
    x (edgePt f n) = f n :=
  x_polar _ (e.lt h hn) hn

lemma Edge.ang_edgePt (e : c.Edge j f) (h : c.Good k M) (hn : rad n = 1) :
    ang (edgePt f n) = n :=
  ang_polar _ (e.lt h hn) hn

lemma Edge.mem_cap (e : c.Edge j f) (h : c.Good k M) (hn : rad n = 1) : edgePt f n ∈ c.cap f := by
  refine ⟨⟨e.time, ?_⟩, rfl, ?_⟩
  · rw [e.x_edgePt h hn]
    exact Ioo_subset_Icc_self (e.val n hn)
  · rw [e.x_edgePt h hn, e.ang_edgePt h hn]

lemma Source.singleton (hp : P ∈ c.dom) (hx : 0 < x P) : c.Source {P} :=
  ⟨isCompact_singleton, singleton_subset_iff.mpr hp, by rintro _ rfl; exact hx⟩

lemma Front.mem (h : c.Front S Q) : Q ∈ c.dom := by
  obtain ⟨_, _, a⟩ := h.reached
  exact a.right_mem

lemma Winner.active (h : c.Winner S r) : c.Active S r.dst (c.endCov r) :=
  ⟨r, h, rfl, rfl⟩

end Cyl

/-! ### Ray algebra -/

namespace Ray

section

variable (r) (s t : ℝ)

lemma pos_zero : r.pos t 0 = t := rfl
lemma src_zero : r.src 0 = r.a := rfl
lemma dst_zero : r.dst 0 = r.b := rfl

lemma sp_pos : sp (r.pos t) = (r.f t).1 := sp_tx _ _
lemma phase : (sp (r.pos t), r.mom t) = r.f t := by rw [sp_pos]; rfl

lemma sub_a : (r.sub s t).a = s := rfl
lemma sub_b : (r.sub s t).b = t := rfl
lemma sub_pos : (r.sub s t).pos = r.pos := rfl
lemma sub_mom : (r.sub s t).mom = r.mom := rfl
lemma sub_src : (r.sub s t).src = r.pos s := rfl
lemma sub_dst : (r.sub s t).dst = r.pos t := rfl

lemma scale_a : (r.scale s).a = r.a := rfl
lemma scale_b : (r.scale s).b = r.b := rfl
lemma scale_pos : (r.scale s).pos = r.pos := rfl
lemma scale_mom : (r.scale s).mom t = s • r.mom t := rfl
lemma scale_src : (r.scale s).src = r.src := rfl
lemma scale_dst : (r.scale s).dst = r.dst := rfl

lemma same : r.Same r := ⟨rfl, rfl, fun _ _ => rfl⟩

end

namespace Same

lemma times (h : r.Same r') : Icc r.a r.b = Icc r'.a r'.b := by rw [h.a, h.b]

lemma symm (h : r.Same r') : r'.Same r :=
  ⟨h.a.symm, h.b.symm, by rw [← h.times]; exact h.f.symm⟩

lemma trans {r'' : Ray} (h : r.Same r') (k : r'.Same r'') : r.Same r'' :=
  ⟨h.a.trans k.a, h.b.trans k.b, h.f.trans (by rw [h.times]; exact k.f)⟩

lemma pos (h : r.Same r') (ht : t ∈ Icc r.a r.b) : r.pos t = r'.pos t := by
  rw [Ray.pos, Ray.pos, h.f ht]
lemma mom (h : r.Same r') (ht : t ∈ Icc r.a r.b) : r.mom t = r'.mom t := congrArg Prod.snd (h.f ht)

lemma src (h : r.Same r') (l : r.a ≤ r.b) : r.src = r'.src := by
  rw [Ray.src, Ray.src, h.pos (left_mem_Icc.mpr l), h.a]

lemma dst (h : r.Same r') (l : r.a ≤ r.b) : r.dst = r'.dst := by
  rw [Ray.dst, Ray.dst, h.pos (right_mem_Icc.mpr l), h.b]

lemma weight (h : r.Same r') (l : r.a ≤ r.b) (c : Cyl) : c.weight r = c.weight r' := by
  have b := right_mem_Icc.mpr l
  rw [Cyl.weight, Cyl.weight, Cyl.wave, Cyl.wave, h.pos b, h.mom b, h.dst l, h.b]

lemma endCov (h : r.Same r') (l : r.a ≤ r.b) (c : Cyl) : c.endCov r = c.endCov r' := by
  have b := right_mem_Icc.mpr l
  rw [Cyl.endCov, Cyl.endCov, h.weight l, Cyl.wave, Cyl.wave, h.pos b, h.mom b, h.b]

end Same

end Ray

namespace Cyl

lemma vel_zero (c : Cyl) (r : Ray) (t : ℝ) : c.vel r t 0 = 1 := rfl

namespace IsRay

lemma left (e : c.IsRay r) : r.a ∈ Icc r.a r.b := ⟨le_rfl, e.le⟩
lemma right (e : c.IsRay r) : r.b ∈ Icc r.a r.b := ⟨e.le, le_rfl⟩
lemma src_mem (e : c.IsRay r) : r.src ∈ c.dom := e.maps e.left
lemma dst_mem (e : c.IsRay r) : r.dst ∈ c.dom := e.maps e.right

lemma continuousOn (e : c.IsRay r) : ContinuousOn r.f (Icc r.a r.b) :=
  fun _ ht => (e.deriv _ ht).continuousWithinAt

lemma deriv_pos (e : c.IsRay r) (ht : t ∈ Icc r.a r.b) :
    HasDerivWithinAt r.pos (c.vel r t) (Icc r.a r.b) t :=
  (hasDerivAt_id t).hasDerivWithinAt.tx (e.deriv _ ht).fst

lemma deriv_mom (e : c.IsRay r) (ht : t ∈ Icc r.a r.b) :
    HasDerivWithinAt r.mom (Bichar.force c.g (r.pos t) (r.mom t)) (Icc r.a r.b) t :=
  (e.deriv _ ht).snd

lemma sub (e : c.IsRay r) (ha : r.a ≤ s) (l : s ≤ t) (hb : t ≤ r.b) :
    c.IsRay (r.sub s t) := by
  have u := Icc_subset_Icc ha hb
  exact ⟨l, e.maps.mono_left u, fun _ ht => e.mom_ne _ (u ht),
    fun _ ht => (e.deriv _ (u ht)).mono u⟩

end IsRay

lemma Ends.src_pos (e : c.Ends r) : 0 < x r.src := e.positive _ ⟨le_rfl, e.lt⟩

lemma Ends.sub (e : c.Ends r) (hs : s ∈ Ico r.a r.b) : c.Ends (r.sub s r.b) :=
  ⟨e.toIsRay.sub hs.1 hs.2.le le_rfl, hs.2,
    fun _ ht => e.positive _ ⟨hs.1.trans ht.1, ht.2⟩, e.dst⟩

end Cyl

/-! ### Varying cylinders -/

variable {ι ι' : Type} {l l₂ : Filter ι} {l' : Filter ι'} {a : ι' → ι}
  {cs : ι → Cyl} {Ss : ι → Set (V 4)} {fs : ι → V 3 → ℝ} {rs : ι → Ray}

namespace Cyl

lemma Tends.const (h : c.Good k M) : Tends k M l (fun _ => c) c :=
  ⟨h, .of_forall fun _ => h, fun _ ht => .of_forall fun _ => ht, tendsto_const_nhds,
    fun _ ha hz => ((h.smooth _ hz).power _ ha rfl).tendsCAt⟩

lemma SourceTends.const (h : c.Source S) : SourceTends l (fun _ => c) c (fun _ => S) S :=
  ⟨h, .of_forall fun _ => h, fun _ _ hs => .of_forall fun _ => hs,
    fun _ hp => ⟨_, tendsto_const_nhds, .of_forall fun _ => hp⟩⟩

lemma EdgeTends.const (e : c.Edge k f) : EdgeTends k l (fun _ => c) c (fun _ => f) f :=
  ⟨e, .of_forall fun _ => e, fun _ hn => (e.smooth _ hn).tendsCAt⟩

lemma Tends.of_le (h : Tends k M l cs c) (hj : 2 ≤ j) (le : j ≤ k) : Tends j M l cs c :=
  ⟨h.limit.of_le hj le, h.eventually.mono fun _ g => g.of_le hj le, h.times, h.width,
    fun _ ha hz => (h.metric _ ha hz).of_le (by exact_mod_cast le)⟩

lemma EdgeTends.of_le (e : EdgeTends k l cs c fs f) (le : j ≤ k) : EdgeTends j l cs c fs f :=
  ⟨e.limit.of_le le, e.eventually.mono fun _ g => g.of_le le,
    fun _ hn => (e.smooth _ hn).of_le (by exact_mod_cast le)⟩

lemma Tends.reindex (h : Tends k M l cs c) (ha : Tendsto a l' l) :
    Tends k M l' (cs ∘ a) c :=
  ⟨h.limit, ha.eventually h.eventually, fun _ ht => ha.eventually (h.times _ ht),
   h.width.comp ha, fun _ hx hz => (h.metric _ hx hz).reindex ha⟩

lemma SourceTends.reindex (h : SourceTends l cs c Ss S) (ha : Tendsto a l' l) :
    SourceTends l' (cs ∘ a) c (Ss ∘ a) S := by
  refine ⟨h.limit, ha.eventually h.eventually, fun _ o v => ha.eventually (h.upper _ o v), ?_⟩
  intro _ hp
  obtain ⟨_, t, m⟩ := h.lower _ hp
  exact ⟨_, t.comp ha, ha.eventually m⟩

lemma EdgeTends.reindex (e : EdgeTends k l cs c fs f) (ha : Tendsto a l' l) :
    EdgeTends k l' (cs ∘ a) c (fs ∘ a) f :=
  ⟨e.limit, ha.eventually e.eventually, fun _ hn => (e.smooth _ hn).reindex ha⟩

lemma Tends.filter_mono (h : Tends k M l cs c) (le : l₂ ≤ l) :
    Tends k M l₂ cs c :=
  h.reindex (tendsto_id.mono_left le)

lemma SourceTends.filter_mono (h : SourceTends l cs c Ss S) (le : l₂ ≤ l) :
    SourceTends l₂ cs c Ss S :=
  h.reindex (tendsto_id.mono_left le)

lemma EdgeTends.filter_mono (h : EdgeTends k l cs c fs f) (le : l₂ ≤ l) :
    EdgeTends k l₂ cs c fs f :=
  h.reindex (tendsto_id.mono_left le)

lemma SourceTends.singleton {Ps : ι → V 4} (hp : P ∈ c.dom) (hx : 0 < x P)
    (hPs : Tendsto Ps l (𝓝 P)) (hdom : ∀ᶠ i in l, Ps i ∈ (cs i).dom) :
    SourceTends l cs c (fun i => {Ps i}) {P} := by
  refine ⟨Source.singleton hp hx, ?_, fun U o s => ?_, ?_⟩
  · filter_upwards [hdom, ((continuous_x.tendsto _).comp hPs).eventually (lt_mem_nhds hx)]
      with i h hx using Source.singleton h hx
  · filter_upwards [hPs.eventually (o.mem_nhds (singleton_subset_iff.mp s))]
      with i h using singleton_subset_iff.mpr h
  · rintro _ rfl
    exact ⟨_, hPs, .of_forall fun _ => rfl⟩

end Cyl

namespace Ray.Tends

lemma pos {ts : ι → ℝ} (h : Ray.Tends l rs r) (ht : Tendsto ts l (𝓝 t))
    (hi : ∀ᶠ i in l, ts i ∈ Icc (rs i).a (rs i).b) :
    Tendsto (fun i => (rs i).pos (ts i)) l (𝓝 (r.pos t)) :=
  ((txCLE 3).continuous.tendsto _).comp (ht.prodMk_nhds (h.f ht hi).fst_nhds)

lemma src (h : Ray.Tends l rs r) (hle : ∀ᶠ i in l, (rs i).a ≤ (rs i).b) :
    Tendsto (fun i => (rs i).src) l (𝓝 r.src) :=
  h.pos h.a (hle.mono fun _ ab => left_mem_Icc.mpr ab)

lemma dst (h : Ray.Tends l rs r) (hle : ∀ᶠ i in l, (rs i).a ≤ (rs i).b) :
    Tendsto (fun i => (rs i).dst) l (𝓝 r.dst) :=
  h.pos h.b (hle.mono fun _ ab => right_mem_Icc.mpr ab)

end Ray.Tends

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
