module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Limits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.BridgeLaunch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Earliest arrivals and cap sources
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival

set_option autoImplicit false

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Cuts, winners and stability

We identify the earliest arrival at each reached generator, by closedness
of causal reachability and strict push-up to every later point. We collect
equivalences and stability results for these cuts and for their active
covectors. In particular, final causal segments of any arrival to a front
point give rise to active covectors via lifting.
-/

section

variable {c : Cyl} {k M : ℕ} {S : Set (V 4)} {r : Ray}
  {P Q p v : V 4} {n : V 3} {a b s t : ℝ}

namespace Front

variable {γ : ℝ → V 4}

lemma prepend (path : c.lor.CausalOn γ (Icc a b))
    (maps : MapsTo γ (Icc a b) c.dom) (w : c.Causal P (γ a)) :
    ∃ s, s ≤ a ∧ ∃ f : ℝ → V 4, c.lor.CausalOn f (Icc s b) ∧
      MapsTo f (Icc s b) c.dom ∧ f s = P ∧ EqOn f γ (Icc a b) := by
  obtain ⟨g, hg, mg, rfl, e⟩ := w
  let s := a - 1
  have sa : s ≤ a := sub_le_self _ zero_le_one
  have one : a - s = 1 := sub_sub_cancel _ _
  have ml : MapsTo (· - s) (Icc s b ∩ Iic a) (Icc 0 1) :=
    fun t m => ⟨sub_nonneg.mpr m.1.1, (sub_le_sub (show t ≤ a from m.2) le_rfl).trans one.le⟩
  have mr : Icc s b ∩ Ici a ⊆ Icc a b := fun _ m => ⟨m.2, m.1.2⟩
  have l := hg.reparam ml (continuous_id.sub continuous_const).continuousOn
    (fun _ _ _ _ h => sub_le_sub h le_rfl)
  have j : (g ∘ (· - s)) a = γ a := (congrArg g one).trans e
  refine ⟨s, sa, _, l.splice (path.mono mr) j, Lor.mapsTo_splice (mg.comp ml) (maps.mono_left mr),
    ?_, fun t m => Lor.splice_right j m.1⟩
  rw [Lor.splice_left sa, Function.comp_apply, sub_self]

section
variable [Cyl.TravelAPI]

lemma front (w : c.Winner S r) (h : c.Good k M) : c.Front S r.dst :=
  ⟨w.dst, ⟨_, w.src, w.causal h⟩, w.not_chron⟩

lemma activeFront (w : c.Active S Q p) (h : c.Good k M) : c.Front S Q := by
  obtain ⟨r, e, rfl, _⟩ := w
  exact front e h

end

variable [Cyl.LiftAPI]

lemma winner (w : c.Front S Q) (h : c.Good k M) (g : c.Source S) :
    ∃ r, c.Winner S r ∧ r.dst = Q := by
  obtain ⟨P, m, l⟩ := w.reached
  obtain ⟨r, e, rfl, rfl⟩ := h.lift_scri l (g.positive _ m) w.x_eq
    (fun v => w.not_chron ⟨_, m, v⟩)
  exact ⟨r, ⟨e, m, w.not_chron⟩, rfl⟩

lemma active (w : c.Front S Q) (h : c.Good k M) (g : c.Source S) :
    ∃ p, c.Active S Q p := by
  obtain ⟨_, e, rfl⟩ := winner w h g
  exact ⟨_, e.active⟩

variable [Cyl.TransverseAPI]

lemma active_of_terminal (h : c.Good k M) (m : P ∈ S) (hx : 0 < x P)
    (hq : x Q = 0) (nc : Q ∉ c.chronFuture S)
    (lt : a < b) (path : c.lor.CausalOn γ (Icc a b)) (maps : MapsTo γ (Icc a b) c.dom)
    (w : c.Causal P (γ a)) (q : γ b = Q)
    (d : HasDerivWithinAt γ v (Icc a b) b) (nv : v ≠ 0) :
    c.Active S Q ((bil (c.g Q) v (c.gen Q))⁻¹ • (c.g Q *ᵥ v)) := by
  obtain ⟨s, sa, f, pf, mf, rfl, eqn⟩ := prepend path maps w
  have mb : b ∈ Icc a b := ⟨lt.le, le_rfl⟩
  have fb := (eqn mb).trans q
  clear q
  subst Q
  have d' := d.congr (fun _ mt => eqn mt) (eqn mb)
  obtain ⟨r, e, src, dst, spec⟩ := h.lift (sa.trans lt.le) pf mf hx
    (fun l => hx.ne' ((congrArg x l).trans hq)) (fun l => nc ⟨_, m, l⟩)
  have endR := e.ends h (by rwa [src]) (by rwa [dst])
  have spec' t mt := spec t (Icc_subset_Icc_left sa mt)
  have prop : v = v 0 • c.vel r r.b := by
    rw [← show f b 0 = r.b from congrFun dst.symm 0]
    have derr := (e.deriv_pos (spec' b mb).1).scomp (h := fun t => f t 0) b
      ((hasDerivWithinAt_pi.mp d') 0) (fun t mt => (spec' t mt).1)
    exact (uniqueDiffOn_Icc lt b mb).eq_deriv _ d' (derr.congr
      (fun t mt => (spec' t mt).2.symm) (spec' b mb).2.symm)
  have ne : v 0 ≠ 0 := fun h => nv (prop.trans (by rw [h, zero_smul]))
  refine ⟨r, ⟨endR, by rwa [src], by rwa [dst]⟩, dst, ?_⟩
  rw [endR.endCov_vel h, dst, prop, bil_smul_left, mul_inv_rev, Matrix.mulVec_smul,
    smul_smul, mul_assoc, inv_mul_cancel₀ ne, mul_one]

variable [Cyl.TravelAPI]

lemma endsActive (e : c.Ends r) (h : c.Good k M) (g : c.Source S)
    (w : r.src ∈ c.future S) (nc : r.dst ∉ c.chronFuture S) :
    c.Active S r.dst (c.endCov r) := by
  obtain ⟨P, m, v⟩ := w
  rw [e.endCov_vel h]
  exact active_of_terminal h m (g.positive _ m) e.dst nc e.lt (e.causalOn h) e.maps v rfl
    (e.deriv_pos e.right) (fun q => one_ne_zero (congrFun q 0))

public theorem provider : Cyl.FrontAPI where
  winner := winner
  active := active
  front := front
  activeFront := activeFront
  active_of_terminal := active_of_terminal
  endsActive := endsActive

end Front

/-! ### Earliest arrival time -/

namespace Cut

lemma full_of_reaches (h : c.Good k M) (hs : s ∈ c.times)
    (all : ∀ n, rad n = 1 → c.Reaches S s n) : c.Full S := by
  intro a ma n hn
  have hn' : rad (Scri.fly c.g a s n) = 1 := Scri.fly_unit hn
  obtain ⟨t, mt, w⟩ := all _ hn'
  have eqn : c.face a t n = c.face s t (Scri.fly c.g a s n) := by
    rw [Cyl.face, Scri.toFace, Scri.toFace, dir_eq hn, dir_eq hn', h.air.fly_fly ma hs mt]
  exact ⟨t, mt, by rwa [eqn]⟩

lemma reaches (w : c.Front S Q) (h : c.Good k M) (hs : s ∈ c.times) :
    c.Reaches S s (c.label s Q) :=
  ⟨Q 0, w.mem.1, by rw [h.face_label hs w.mem w.x_eq]; exact w.reached⟩

variable [Cyl.BarrierAPI] [Cyl.CausalStableAPI]

lemma least (w : c.Reaches S s n) (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times)
    (hn : rad n = 1) : IsLeast (c.arrivals S s n) (c.cut S s n) := by
  have cont : ContinuousOn (fun t => c.face s t n) c.times :=
    fun t mt => (h.air.hasDerivAt_toFace hs mt
      (Scri.ne_of_unit hn)).continuousAt.continuousWithinAt
  have closed := cont.preimage_isClosed_of_isClosed h.closed (h.isClosed_future g.compact)
  refine closed.isLeast_csInf w ?_
  obtain ⟨z, hz⟩ := (g.compact.image (continuous_apply 0)).bddBelow
  use z
  rintro t ⟨_, P, m, v⟩
  exact (hz (mem_image_of_mem _ m)).trans (h.causal_time v)

lemma cut_mem (w : c.Reaches S s n) (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times)
    (hn : rad n = 1) : c.cut S s n ∈ c.times :=
  (least w h g hs hn).1.1

lemma cut_interior (w : c.Reaches S s n) (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times)
    (hn : rad n = 1) : c.cut S s n ∈ interior c.times := by
  obtain ⟨P, m, v⟩ := (least w h g hs hn).1.2
  exact h.interior_mem (g.sub m).1 (h.causal_time_lt v (fun e =>
    (g.positive _ m).ne' ((congrArg x e).trans (c.x_face _ _ hn))))

variable [Cyl.GeneratorAPI]

lemma future_face (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times) (hn : rad n = 1) :
    c.face s t n ∈ c.future S ↔ c.Reaches S s n ∧ c.cut S s n ≤ t := by
  constructor
  · rintro ⟨P, m, v⟩
    have mt : t ∈ c.arrivals S s n := ⟨v.right_mem.1, P, m, v⟩
    have w : c.Reaches S s n := ⟨t, mt⟩
    exact ⟨w, (least w h g hs hn).2 mt⟩
  · rintro ⟨w, l⟩
    obtain ⟨mt, P, m, v⟩ := (least w h g hs hn).1
    exact ⟨P, m, v.trans (h.causal_face hs hn mt l)⟩

variable [Cyl.LiftAPI]

lemma chronFuture_face (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times) (hn : rad n = 1) :
    c.face s t n ∈ c.chronFuture S ↔ c.Reaches S s n ∧ c.cut S s n < t := by
  constructor
  · rintro ⟨P, m, v⟩
    have mt : t ∈ c.times := v.right_mem.1
    have ev : c.times ∈ 𝓝 t :=
      mem_interior_iff_mem_nhds.mp (h.interior_mem (g.sub m).1 (h.chron_time v))
    have tf : Tendsto (fun t => (P, c.face s t n)) (𝓝 t) (𝓝[c.dom ×ˢ c.dom] (P, c.face s t n)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.prodMk_nhds (h.air.hasDerivAt_toFace hs mt
          (Scri.ne_of_unit hn)).continuousAt,
         mem_of_superset ev (fun _ m' => ⟨g.sub m, h.face_mem m' hn⟩)⟩
    have ev' := (tf.mono_left (nhdsWithin_le_nhds (s := Iio t))).eventually (h.chron_open v)
    obtain ⟨t', v', lt⟩ := (ev'.and self_mem_nhdsWithin).exists
    obtain ⟨w, l⟩ := (future_face (t := t') h g hs hn).mp ⟨P, m, h.causal_of_chron v'⟩
    exact ⟨w, l.trans_lt lt⟩
  · rintro ⟨w, lt⟩
    obtain ⟨mt, P, m, v⟩ := (least w h g hs hn).1
    exact ⟨P, m, h.chron_after v (g.positive _ m) (c.x_face _ _ hn)
      (h.causal_face hs hn mt lt.le) (fun e => lt.ne (congrFun e 0))⟩

lemma front_face (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times) (hn : rad n = 1) :
    c.Front S (c.face s t n) ↔ c.Reaches S s n ∧ c.cut S s n = t := by
  constructor
  · intro p
    obtain ⟨w, l⟩ := (future_face h g hs hn).mp p.reached
    exact ⟨w, l.eq_or_lt.resolve_right
      (fun lt => p.not_chron ((chronFuture_face h g hs hn).mpr ⟨w, lt⟩))⟩
  · rintro ⟨w, rfl⟩
    exact ⟨c.x_face _ _ hn, (least w h g hs hn).1.2,
      fun v => ((chronFuture_face h g hs hn).mp v).2.false⟩

lemma front (w : c.Reaches S s n) (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times)
    (hn : rad n = 1) : c.Front S (c.face s (c.cut S s n) n) :=
  (front_face h g hs hn).mpr ⟨w, rfl⟩

lemma cut_label (p : c.Front S Q) (h : c.Good k M) (g : c.Source S) (hs : s ∈ c.times) :
    c.cut S s (c.label s Q) = Q 0 :=
  ((front_face (t := Q 0) h g hs (h.rad_label p.mem)).mp
    (by rwa [h.face_label hs p.mem p.x_eq])).2

public theorem provider : Cyl.CutAPI where
  full_of_reaches := full_of_reaches
  cut_mem := cut_mem
  cut_interior := cut_interior
  front := front
  future_face := future_face
  chronFuture_face := chronFuture_face
  front_face := front_face
  cut_label := cut_label
  reaches := reaches

end Cut

/-! ### Stability -/

namespace CutStable

variable [Cyl.ChronStableAPI]
variable {ι : Type} {l : Filter ι} {u : Ultrafilter ι}
  {cs : ι → Cyl} {Ss : ι → Set (V 4)}
  {Qs ps : ι → V 4} {ss : ι → ℝ} {ns : ι → V 3}

section
variable [Cyl.CutAPI]
variable (h : Cyl.Tends k M l cs c) (g : Cyl.SourceTends l cs c Ss S)
  (w : c.Reaches S s n) (hs : s ∈ c.times) (hn : rad n = 1)
  (ts : Tendsto ss l (𝓝 s)) (tn : Tendsto ns l (𝓝 n))
  (ev : ∀ᶠ i in l, ss i ∈ (cs i).times ∧ rad (ns i) = 1)
include h g w hs hn ts tn ev

lemma upper (lt : c.cut S s n < t) :
    ∀ᶠ i in l, (cs i).Reaches (Ss i) (ss i) (ns i) ∧ (cs i).cut (Ss i) (ss i) (ns i) < t := by
  have cv := (h.limit.chronFuture_face g.limit hs hn).mpr ⟨w, lt⟩
  have ht := h.limit.up lt.le (w.cut_mem h.limit g.limit hs hn)
  have tf := h.face hs ht hn ts tendsto_const_nhds tn
  have e := h.chronFuture g cv tf (by
    filter_upwards [h.eventually, h.times t ht, ev] with i p m q using p.face_mem m q.2)
  filter_upwards [h.eventually, g.eventually, ev, e] with i p q d v using
    (p.chronFuture_face q d.1 d.2).mp v

lemma reaches : ∀ᶠ i in l, (cs i).Reaches (Ss i) (ss i) (ns i) := by
  obtain ⟨t, lt⟩ := exists_gt (c.cut S s n)
  exact (upper h g w hs hn ts tn ev lt).mono fun _ a => a.1

variable [Cyl.CausalStableAPI]

lemma cut : Tendsto (fun i => (cs i).cut (Ss i) (ss i) (ns i)) l (𝓝 (c.cut S s n)) := by
  refine tendsto_order.2 ⟨?_, fun _ lt => (upper h g w hs hn ts tn ev lt).mono fun _ a => a.2⟩
  intro a ha
  -- lower bound by closedness
  have nh : c.times ∈ 𝓝[<] c.cut S s n :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (w.cut_interior h.limit g.limit hs hn))
  obtain ⟨t, ⟨lo, hi⟩, mt⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT ha) nh)
  have tf := h.face hs mt hn ts tendsto_const_nhds tn
  have re := reaches h g w hs hn ts tn ev
  apply ev_ultra
  intro u hu
  by_contra! bad
  have v : c.face s t n ∈ c.future S := by
    refine (h.filter_mono hu).future (g.filter_mono hu) (tf.mono_left hu) ?_
    filter_upwards [h.eventually.filter_mono hu, g.eventually.filter_mono hu, ev.filter_mono hu,
      re.filter_mono hu, bad] with i p q d r lt
    exact (p.future_face q d.1 d.2).mpr ⟨r, lt.trans lo.le⟩
  exact hi.not_ge ((h.limit.future_face g.limit hs hn).mp v).2

lemma front_points (fr : ∀ᶠ i in l, (cs i).Front (Ss i) (Qs i) ∧
    (cs i).label (ss i) (Qs i) = ns i) :
    Tendsto Qs l (𝓝 (c.face s (c.cut S s n) n)) := by
  have tc := cut h g w hs hn ts tn ev
  refine (h.face hs (w.cut_mem h.limit g.limit hs hn) hn ts tc tn).congr' ?_
  filter_upwards [h.eventually, g.eventually, ev, fr] with i p q d v
  rw [← v.2, v.1.cut_label p q d.1, p.face_label d.1 v.1.mem v.1.x_eq]

end

lemma full [Cyl.CutAPI] (h : Cyl.Tends k M l cs c) (g : Cyl.SourceTends l cs c Ss S)
    (hs : s ∈ c.times) (w : c.Full S) : ∀ᶠ i in l, (cs i).Full (Ss i) := by
  have e : ∀ᶠ i in l, ∀ n, rad n = 1 → (cs i).Reaches (Ss i) s n := by
    refine ev_all_ultra fun u hu ns => u.eventually_imp.mpr fun ev => ?_
    obtain ⟨n, hn, tn⟩ := compact_lim (x := ns) (isCompact_rad_eq 1) ev
    exact reaches (h.filter_mono hu) (g.filter_mono hu) (w _ hs _ hn) hs hn tendsto_const_nhds tn
      (((h.times _ hs).filter_mono hu).and ev)
  filter_upwards [h.eventually, h.times _ hs, e] with i p m v using p.full_of_reaches m v

variable [Cyl.CausalStableAPI]

lemma cut_continuousOn [Cyl.CutAPI] (w : c.Full S) (h : c.Good k M)
    (g : c.Source S) (hs : s ∈ c.times) : ContinuousOn (c.cut S s) {n | rad n = 1} :=
  fun _ hn => cut (Cyl.Tends.const h) (Cyl.SourceTends.const g) (w _ hs _ hn) hs hn
    tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    ((Eventually.of_forall (fun _ => hs)).and self_mem_nhdsWithin)

lemma front [l.NeBot] (h : Cyl.Tends k M l cs c) (g : Cyl.SourceTends l cs c Ss S)
    (tq : Tendsto Qs l (𝓝 Q)) (ev : ∀ᶠ i in l, (cs i).Front (Ss i) (Qs i)) :
    c.Front S Q := by
  refine ⟨isClosed_singleton.mem_of_tendsto ((continuous_x.tendsto _).comp tq)
      (ev.mono fun _ w => w.x_eq),
    h.future g tq (ev.mono fun _ w => w.reached), ?_⟩
  intro v
  obtain ⟨_, w, z⟩ := (ev.and (h.chronFuture g v tq (ev.mono fun _ w => w.mem))).exists
  exact w.not_chron z

variable [Cyl.FrontAPI] [Cyl.CompactAPI] [Cyl.TransverseAPI]

lemma winner_ultra {rs : ι → Ray} (h : Cyl.Tends k M u cs c) (g : Cyl.SourceTends u cs c Ss S)
    (tq : Tendsto (fun i => (rs i).dst) u (𝓝 Q)) (ev : ∀ᶠ i in u, (cs i).Winner (Ss i) (rs i))
    (hd : 0 < a) (td : Tendsto (fun i => rad ((rs i).mom (rs i).a)) u (𝓝 a)) :
    ∃ r, c.Winner S r ∧ r.dst = Q ∧ Ray.Tends u rs r := by
  have f := front h g tq ((ev.and h.eventually).mono fun _ w => w.1.front w.2)
  obtain ⟨P, m, tp⟩ := g.ultra (ev.mono fun _ w => w.src)
  obtain ⟨r, e, _, _, tr⟩ := h.ray_ultra (rs := rs)
    (((continuous_apply 0).tendsto _).comp tp) (((continuous_apply 0).tendsto _).comp tq)
    (g.limit.sub m).1 (ev.mono fun _ w => w.toIsRay) hd td
  have le := ev.mono fun _ w => w.le
  obtain rfl := tendsto_nhds_unique tp (tr.src le)
  obtain rfl := tendsto_nhds_unique tq (tr.dst le)
  exact ⟨r, ⟨e.ends h.limit (g.limit.positive _ m) f.x_eq, m, f.not_chron⟩, rfl, tr⟩

variable [Cyl.TravelAPI]

lemma active_ultra (h : Cyl.Tends k M u cs c) (g : Cyl.SourceTends u cs c Ss S)
    (tq : Tendsto Qs u (𝓝 Q)) (ev : ∀ᶠ i in u, (cs i).Active (Ss i) (Qs i) (ps i)) :
    ∃ p, c.Active S Q p ∧ Tendsto ps u (𝓝 p) := by
  obtain ⟨rs, w⟩ := ev_choose (show ∀ᶠ i in u, ∃ r, (cs i).Winner (Ss i) r ∧ r.dst = Qs i ∧
      (cs i).endCov r = ps i ∧ rad (r.mom r.a) = 1 by
    filter_upwards [h.eventually, ev] with i p m
    obtain ⟨r, v, d, e⟩ := m
    have ne := v.mom_ne _ v.left
    have pos := inv_pos.mpr (rad_pos_iff.mpr ne)
    exact ⟨_, v.scale p pos, d, (v.endCov_scale p pos).trans e, rad_dir ne⟩)
  obtain ⟨r, e, dst, tr⟩ := winner_ultra (rs := rs) h g
    (tq.congr' (w.mono fun _ v => v.2.1.symm))
    (w.mono fun _ v => v.1) zero_lt_one
    (tendsto_const_nhds.congr' (w.mono fun _ v => v.2.2.2.symm))
  exact ⟨_, ⟨r, e, dst, rfl⟩,
    (h.endCov e.toEnds tr (w.mono fun _ v => v.1.toIsRay)).congr' (w.mono fun _ v => v.2.2.1)⟩

lemma active_upper (h : Cyl.Tends k M l cs c) (g : Cyl.SourceTends l cs c Ss S)
    (tq : Tendsto Qs l (𝓝 Q)) (O) (op : IsOpen O) (sub : {p | c.Active S Q p} ⊆ O) :
    ∀ᶠ i in l, {p | (cs i).Active (Ss i) (Qs i) p} ⊆ O := by
  change ∀ᶠ i in l, ∀ p, (cs i).Active (Ss i) (Qs i) p → p ∈ O
  refine ev_all_ultra fun u hu ps => u.eventually_imp.mpr fun ev => ?_
  obtain ⟨_, m, tp⟩ := active_ultra (h.filter_mono hu) (g.filter_mono hu) (tq.mono_left hu) ev
  exact tp.eventually (op.mem_nhds (sub m))

lemma compact_active (h : c.Good k M) (g : c.Source S) : IsCompact {p | c.Active S Q p} := by
  refine isCompact_iff_ultrafilter_le_nhds.mpr fun u hu => ?_
  obtain ⟨p, m, tp⟩ := active_ultra (ps := id) (Cyl.Tends.const h) (Cyl.SourceTends.const g)
    (tendsto_const_nhds (x := Q)) (le_principal_iff.mp hu)
  exact ⟨p, m, tendsto_id'.mp tp⟩

public theorem provider [Cyl.CutAPI] : Cyl.CutStableAPI where
  reaches := reaches
  cut h g w hs hn ts tn ev := cut h g w hs hn ts tn ev
  full := full
  cut_continuousOn := cut_continuousOn
  front := front
  front_points h g w hs hn ts tn ev := front_points h g w hs hn ts tn ev
  winner_ultra := winner_ultra
  active_ultra := active_ultra
  active_upper := active_upper
  compact_active := compact_active

end CutStable
end

/-!
## Caps as light sources

Winning rays (more generally rays to any nonchronological target) must
depart the cap edge with outward normal direction; we normalize to the
canonical edge momentum.
-/

namespace Edge
open SmoothBranching.Extensions

variable {c : Cyl} {k M j : ℕ} {f : V 3 → ℝ} {n : V 3} {P Q : V 4} {r : Ray}
  {ι : Type} {l : Filter ι} {u : Ultrafilter ι} {cs : ι → Cyl} {fs : ι → V 3 → ℝ}

/-! ### Stability of the cap -/

lemma ultra (e : Cyl.EdgeTends j u cs c fs f) (h : Cyl.Tends k M u cs c)
    {Ps : ι → V 4} (ev : ∀ᶠ i in u, Ps i ∈ (cs i).cap (fs i)) :
    ∃ P ∈ c.cap f, Tendsto Ps u (𝓝 P) := by
  obtain ⟨P, m, t, tp⟩ := h.slab (zs := Ps)
    tendsto_const_nhds (tendsto_const_nhds (x := 0)) e.limit.time
    (ev.mono fun _ v => v.1) (ev.mono fun _ v => ⟨v.2.1.ge, v.2.1.le⟩)
  have d := h.limit.depth_lt m
  have tn := (differentiableAt_ang d).continuousAt.tendsto.comp tp
  exact ⟨P, ⟨m, t.2.antisymm t.1, le_of_tendsto_of_tendsto
    ((e.smooth _ (rad_ang d)).tendsto_apply tn) ((continuous_x.tendsto _).comp tp)
    (ev.mono fun _ v => v.2.2)⟩, tp⟩

lemma source (e : c.Edge j f) (h : c.Good k M) : c.Source (c.cap f) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr ?_, fun _ v => v.1,
    fun _ v => (e.val _ (rad_ang (h.depth_lt v.1))).1.trans_le v.2.2⟩
  intro u m
  obtain ⟨P, p, tp⟩ := ultra (Ps := id) (Cyl.EdgeTends.const e) (Cyl.Tends.const h)
    (le_principal_iff.mp m)
  exact ⟨P, p, tendsto_id'.mp tp⟩

lemma polar_mem (e : c.Edge j f) (h : c.Good k M) (hn : rad n = 1) (t : ℝ) :
    polar 0 (max (f n) (min t c.w)) n ∈ c.cap f := by
  have v := e.val _ hn
  have l := max_le v.2.le (min_le_right t c.w)
  have d := l.trans_lt h.w_lt
  refine ⟨⟨e.time, ?_⟩, rfl, ?_⟩
  · rw [x_polar _ d hn]
    exact ⟨v.1.le.trans (le_max_left ..), l⟩
  · rw [ang_polar _ d hn, x_polar _ d hn]
    exact le_max_left ..

lemma sourceTends (e : Cyl.EdgeTends j l cs c fs f) (h : Cyl.Tends k M l cs c) :
    Cyl.SourceTends l cs c (fun i => (cs i).cap (fs i)) (c.cap f) := by
  refine ⟨source e.limit h.limit, ((e.eventually).and h.eventually).mono
    (fun _ v => source v.1 v.2), ?_, ?_⟩
  · intro U op sub
    change ∀ᶠ i in l, ∀ P, P ∈ (cs i).cap (fs i) → P ∈ U
    refine ev_all_ultra fun u hu Ps => u.eventually_imp.mpr fun ev => ?_
    obtain ⟨_, m, tp⟩ := ultra (e.filter_mono hu) (h.filter_mono hu) ev
    exact tp.eventually (op.mem_nhds (sub m))
  · intro P m
    let n := ang P
    have hn : rad n = 1 := rad_ang (h.limit.depth_lt m.1)
    refine ⟨_, ?_, (e.eventually.and h.eventually).mono fun _ v => polar_mem v.1 v.2 hn (x P)⟩
    have tx := ((e.smooth _ hn).tendsto_apply tendsto_const_nhds).max
      ((tendsto_const_nhds (x := x P)).min h.width)
    rw [min_eq_left m.1.2.2, max_eq_right m.2.2] at tx
    have cts : Continuous (fun y => polar 0 y n) :=
      continuous_const.tx ((continuous_const.sub continuous_id').smul continuous_const)
    have tp := (cts.tendsto _).comp tx
    have q : polar 0 (x P) n = P := by rw [← m.2.1]; exact polar_repr _
    rwa [q] at tp

/-! ### Initial normality -/

lemma proportional {p a u : V 3} (ne : p ≠ 0) (hu : a ⬝ᵥ u = 1)
    (h : ∀ v, 0 < a ⬝ᵥ v → 0 ≤ p ⬝ᵥ v) : ∃ μ : ℝ, 0 < μ ∧ p = μ • a := by
  let μ := p ⬝ᵥ u
  have l (v : V 3) : μ * (a ⬝ᵥ v) ≤ p ⬝ᵥ v := by
    have t : Tendsto (fun s => a ⬝ᵥ v - s) (𝓝[>] (0 : ℝ)) (𝓝 (a ⬝ᵥ v)) := by
      simpa using tendsto_const_nhds (x := a ⬝ᵥ v) |>.sub
        (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
    rw [mul_comm]
    apply le_of_tendsto (t.mul_const μ)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have z := h (v - (a ⬝ᵥ v - s) • u) (by
      rw [dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_sub_cancel]
      exact hs)
    rw [dotProduct_sub, dotProduct_smul, sub_nonneg] at z
    exact z
  have eqn : p = μ • a := by
    have eq (v : V 3) : p ⬝ᵥ v = μ * (a ⬝ᵥ v) :=
      le_antisymm (by simpa using l (-v)) (l v)
    funext i
    simpa using eq (Pi.single i 1)
  exact ⟨μ, lt_of_le_of_ne' (h u (hu.symm ▸ zero_lt_one))
    (fun z => ne (eqn.trans (by change μ = 0 at z; rw [z, zero_smul]))), eqn⟩

lemma pos_right {g : ℝ → ℝ} {d : ℝ} (zero : g 0 = 0) (der : HasDerivAt g d 0) (pos : 0 < d) :
    ∀ᶠ s in 𝓝[>] 0, 0 ≤ g s := by
  filter_upwards [self_mem_nhdsWithin, der.tendsto_slope_zero_right.eventually (le_mem_nhds pos)]
    with s hs v
  rw [zero_add, zero, sub_zero, smul_eq_mul, le_inv_mul_iff₀ (show 0 < s from hs), mul_zero] at v
  exact v

lemma initial {p : V 3} (ne : p ≠ 0)
    (e : c.Edge j f) (h : c.Good k M) (m : P ∈ c.cap f) (hj : 1 ≤ j)
    (test : ∀ v (q : ℝ → V 3), tx 0 (q 0) = P → HasDerivAt q v 0 →
      (∀ᶠ t in 𝓝[>] 0, 0 ≤ slack f (q t)) → 0 ≤ p ⬝ᵥ v) :
    P = edgePt f (ang P) ∧ ∃ μ : ℝ, 0 < μ ∧ p = μ • edgeMom f (ang P) := by
  have d := h.depth_lt m.1
  have unit := rad_ang d
  have lvl : f (ang P) = x P := by
    refine m.2.2.eq_or_lt.resolve_right (fun lt => ?_)
    obtain ⟨q, eqn, dq⟩ := Bichar.exists_curve (sp P) (-p)
    have eP : tx 0 (q 0) = P := by rw [← eqn, ← m.2.1, tx_sp]
    have tq : Tendsto (fun t => tx 0 (q t)) (𝓝[>] 0) (𝓝 P) := by
      rw [← eP]
      exact ((hasDerivAt_const ..).tx dq).continuousAt.continuousWithinAt
    have tg := (e.smooth _ unit).continuousAt.tendsto.comp
      ((differentiableAt_ang d).continuousAt.tendsto.comp tq)
    have v := test _ _ eP dq ((((continuous_x.tendsto _).comp tq).sub tg).eventually
      (le_mem_nhds (sub_pos.mpr lt)))
    rw [dotProduct_neg, neg_nonneg, ← rad_sq] at v
    exact (sq_pos_of_pos (rad_pos_iff.mpr ne)).not_ge v
  have eqn : P = edgePt f (ang P) := by rw [edgePt, lvl, ← m.2.1, polar_repr]
  have valid := (e.valid h.w_lt unit).of_le (by exact_mod_cast hj : (1 : ℕ∞ω) ≤ j)
  refine ⟨eqn, proportional ne valid.radial ?_⟩
  intro v hv
  obtain ⟨q, eq, dq⟩ := Bichar.exists_curve (launch f (ang P)).1 v
  refine test v q (by rw [← eq, tx_launch]; exact eqn.symm) dq ?_
  have dg := (valid.slack_smooth.differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 dq eq
  exact pos_right ((congrArg (slack f) eq.symm).trans valid.level) dg
    (by rwa [valid.pairing])

variable [Cyl.BarrierAPI] [Cyl.TravelAPI] [Cyl.VariationAPI]

lemma normal (w : c.IsRay r) (h : c.Good k M) (e : c.Edge j f) (hj : 1 ≤ j)
    (m : r.src ∈ c.cap f) (nc : r.dst ∉ c.chronFuture (c.cap f)) (lt : r.a < r.b) :
    r.a = 0 ∧ r.src = edgePt f (ang r.src) ∧
      ∃ μ : ℝ, 0 < μ ∧ r.mom r.a = μ • edgeMom f (ang r.src) := by
  have d₁ := (source e h).positive _ m
  have d₂ := h.causal_out e.out (w.causal h) (fun q => lt.ne (congrFun q 0))
  refine ⟨m.2.1, initial (w.mom_ne _ w.left) e h m hj ?_⟩
  intro v q eP dq pos
  by_contra! neg
  have neg' : c.wave r r.a ⬝ᵥ tx 0 v < 0 := by
    rwa [Bichar.dot_tx_zero, Cyl.wave, Bichar.sp_wav]
  have d := (hasDerivAt_const _ (0 : ℝ)).tx dq
  have ev := w.vary_src h lt (γ := fun t => tx 0 (q t)) eP d.hasDerivWithinAt neg'
  have tq : Tendsto (fun t => tx 0 (q t)) (𝓝[>] 0) (𝓝 r.src) := by
    rw [← eP]
    exact d.continuousAt.continuousWithinAt
  obtain ⟨t, ch, pos, mt⟩ := (ev.and (pos.and
    (((continuous_x.tendsto _).comp tq).eventually (Icc_mem_nhds d₁ d₂)))).exists
  have mem : tx 0 (q t) ∈ c.dom := ⟨e.time, mt⟩
  exact nc ⟨_, ⟨mem, rfl, sub_nonneg.mp pos⟩, ch mem⟩

lemma normalized (w : c.Winner (c.cap f) r) (h : c.Good k M) (e : c.Edge j f) (hj : 1 ≤ j) :
    ∃ ray, c.Winner (c.cap f) ray ∧ ray.src = r.src ∧ ray.dst = r.dst ∧
      c.endCov ray = c.endCov r ∧ ray.a = 0 ∧
      ray.src = edgePt f (ang r.src) ∧ ray.mom 0 = edgeMom f (ang r.src) := by
  obtain ⟨a, p, μ, pos, v⟩ := normal w.toIsRay h e hj w.src w.not_chron w.lt
  have i := inv_pos.mpr pos
  refine ⟨_, w.scale h i, rfl, rfl, w.endCov_scale h i, a, p, ?_⟩
  rw [← a, Ray.scale_mom, v, inv_smul_smul₀ pos.ne']

variable [Cyl.LiftAPI]

lemma lift (e : c.Edge j f) (h : c.Good k M) (hj : 1 ≤ j) (m : P ∈ c.cap f)
    (v : c.Causal P Q) (nc : Q ∉ c.chronFuture (c.cap f)) (hq : 0 < Q 0) :
    ∃ r, c.IsRay r ∧ r.dst = Q ∧ r.a = 0 ∧
      r.src = edgePt f (ang P) ∧ r.mom 0 = edgeMom f (ang P) := by
  have lt := m.2.1.trans_lt hq
  obtain ⟨r, w, rfl, rfl⟩ := h.lift_causal v ((source e h).positive _ m)
    (fun z => lt.ne (congrFun z 0)) (fun z => nc ⟨_, m, z⟩)
  obtain ⟨a, p, μ, pos, y⟩ := normal w h e hj m nc lt
  refine ⟨_, w.scale h (inv_pos.mpr pos), rfl, a, p, ?_⟩
  rw [← a, Ray.scale_mom, y, inv_smul_smul₀ pos.ne']

lemma launch (e : c.Edge j f) (h : c.Good k M) (hj : 1 ≤ j)
    (v : Q ∈ c.future (c.cap f)) (nc : Q ∉ c.chronFuture (c.cap f)) (hq : 0 < Q 0) :
    ∃ r n, c.IsRay r ∧ r.dst = Q ∧ rad n = 1 ∧ r.a = 0 ∧
      r.src = edgePt f n ∧ r.mom 0 = edgeMom f n := by
  obtain ⟨P, m, w⟩ := v
  obtain ⟨r, z, q, a, p, y⟩ := lift e h hj m w nc hq
  exact ⟨r, ang P, z, q, rad_ang (h.depth_lt m.1), a, p, y⟩

lemma launch_from (e : c.Edge j f) (h : c.Good k M) (hj : 1 ≤ j) (hn : rad n = 1)
    (v : c.Causal (edgePt f n) Q) (nc : Q ∉ c.chronFuture (c.cap f)) (hq : 0 < Q 0) :
    ∃ r, c.IsRay r ∧ r.dst = Q ∧ r.a = 0 ∧
      r.src = edgePt f n ∧ r.mom 0 = edgeMom f n := by
  simpa only [e.ang_edgePt h hn] using lift e h hj (e.mem_cap h hn) v nc hq

public theorem provider : Cyl.EdgeAPI where
  source := source
  sourceTends := sourceTends
  normal := normal
  normalized := normalized
  launch := launch
  launch_from := launch_from

end Edge

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival
