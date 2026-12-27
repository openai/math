module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Stretch

/-!
# Roaming holomorphic queries and movable subsolutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note Set
open scoped Classical

variable {e : Env} {A P : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}

/-- Amplified holomorphic operators. -/
lemma opHol_air {K : Set X} {Q : Slot} (A : Slot)
    {f : (ℕ → K) → Op P Q} (hf : OpHol (plot K) f) :
    OpHol (plot K) (fun z => air (A:=A) (f z)) := by
  rintro n ⟨i,a⟩ ⟨j,b⟩
  obtain ⟨g,⟨hc,hh⟩,he⟩ := hf n i j
  let c := (1 : Op A A) n a b
  refine ⟨fun z => g z * c,⟨hc.mul continuous_const,
    fun d hd z hz => (hh d hd z hz).mul (differentiableAt_const c)⟩,fun z => ?_⟩
  exact congrArg (· * c) (he z)

variable {p : Pane H g}

/-- Holomorphic motions indexed by sample slots. -/
abbrev Bow (X : Type) (P : Slot) := ∀ n, P n → X → X

structure Aim (p : Pane H g) (φ : Bow X P) (d : ℝ) : Prop where
  hol (n i) : HolOn (φ n i) H.outside
  maps (n i) : MapsTo (φ n i) H.outside p.domain
  near (n i) : ∀ z ∈ H.outside, dist z (φ n i z) ≤ d

def dest (φ : Bow X P) (z : Point H) (n : ℕ) (i : P n) := φ n i (z n)

def reachable (p : Pane H g) (d b : ℝ) :=
  ∀ z ∈ H.outside, ∀ y, dist z y ≤ b →
    ∃ φ, HolOn φ H.outside ∧ MapsTo φ H.outside p.domain ∧
      (∀ w ∈ H.outside, dist w (φ w) ≤ d) ∧ φ z = y

lemma reachable_small [CompactSpace X] (hs : Slides H) (p : Pane H g)
    {d : ℝ} (hd : 0 < d) : ∃ b > 0, b ≤ d ∧ reachable p d b := by
  obtain ⟨δ,hδ,h⟩ := margin H.compact_outside isOpen_interior p.neighborhood
  obtain ⟨C,r,hr,hC⟩ := hs
  have cp : 0 < max C 1 := lt_max_of_lt_right one_pos
  let b := min d (min (r/2) (min d δ / max C 1))
  refine ⟨b, lt_min hd (lt_min (half_pos hr) (div_pos (lt_min hd hδ) cp)),
    min_le_left ..,fun z hz y hy => ?_⟩
  unfold b at hy
  rw [le_min_iff,le_min_iff] at hy
  obtain ⟨_,ha,hb⟩ := hy
  obtain ⟨φ,hφ,he,k⟩ := hC z hz y (ha.trans_lt (half_lt_self hr))
  have hle : C * dist z y ≤ min d δ :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg).trans
      ((le_div_iff₀' cp).mp hb)

  exact ⟨φ,hφ,fun w hw => interior_subset (h w hw _ ((k w hw).trans
    (hle.trans (min_le_right ..)))), fun w hw => (k w hw).trans
      (hle.trans (min_le_left ..)),he⟩

lemma reachable.aim {d b : ℝ} (h : reachable p d b) (hb : 0 ≤ b)
    (w : Point H) (y : ∀ n, P n → X)
    (hy : ∀ᶠ n in e.u, ∀ i, dist (w n : X) (y n i) ≤ b) :
    ∃ φ, Aim p φ d ∧ ∀ᶠ n in e.u, dest φ w n = y n := by
  let t n i := if dist (w n : X) (y n i) ≤ b then y n i else (w n : X)
  have ht n i : dist (w n : X) (t n i) ≤ b := by
    unfold t
    split
    · assumption
    · simpa
  choose φ hφ m k he using fun n i => h _ (w n).property _ (ht n i)
  refine ⟨φ,⟨hφ,m,k⟩,?_⟩
  filter_upwards [hy] with n hn
  funext i
  rw [dest,he]
  exact _root_.ite_eq_left (hn i)

variable {d b c r : ℝ} {φ : Bow X P}

lemma Aim.mono (h : Aim p φ b) (hle : b ≤ d) : Aim p φ d :=
  ⟨h.hol,h.maps,fun n i z hz => (h.near n i z hz).trans hle⟩

variable [Fintype ι]

lemma Aim.op (h : Aim p φ d) (L : Run e) :
    OpHol (plot H.outside) (fun z => query p L (dest φ z)) := by
  rintro n i ⟨j,k⟩
  have hh := (p.hol j k).comp (h.hol n i) (h.maps n i)
  exact ⟨_,plot_hol hh.continuousOn (hh.mono interior_subset),fun _ => rfl⟩

variable [Nonempty ι] {L M : Run e}

/-- Range b and price c of roaming at a given choice of modes.
Aiming allowed through distance d, which covers at least b. -/
structure Reach (p : Pane H g) (L M : Run e) (r c d b : ℝ) : Prop where
  budget : 0 ≤ c
  pos : 0 < b
  room : b ≤ d
  reachable : reachable p d b
  edge {A P : Slot} [Live A] [Live P] [Span e P]
    {x : ι → Cloud e A} {φ : Bow X P} :
    (∀ j, Box r (x j)) → Aim p φ d → ∀ z : Point H, ∀ i, OnEdge e z i →
      Send (desk g L M x) (query p L (dest φ z)) (batch P (shift c (x i)))

lemma Accuracy.reach [GoodMetric X] [CompactSpace X] {α : ℝ} (ha : Accuracy p α)
    (hs : Slides H) (L M : Run e) (deep : 2*r ≤ α*M.w) (hc : 0 < c) :
    ∃ d b, Reach p L M r c d b := by
  obtain ⟨t,ht⟩ := exists_depth H
  obtain ⟨C,u,hbuf⟩ := ht.buffer
  have hp : 0 < 2*C := mul_pos (by norm_num) hbuf.c
  have lp := add_pos L.wp M.wp
  let s := min 1 (min α (c / (L.w + M.w)))
  have sp : 0 < s := lt_min one_pos (lt_min ha.1 (div_pos hc lp))
  let d := min u (s / (2*C))
  have dp : 0 < d := lt_min hbuf.pos (div_pos sp hp)
  have ds : 2*C*d ≤ s := (le_div_iff₀' hp).mp (min_le_right ..)
  unfold s at ds
  rw [le_min_iff, le_min_iff] at ds
  obtain ⟨b,hb,bd,hr⟩ := reachable_small hs p dp
  refine ⟨d,b,hc.le,hb,bd,hr,?_⟩
  intro A P _ _ _ x φ hx hφ z i hz
  refine (ha.collar (mul_pos hp dp).le ds.2.1 deep hx ?_).weaken (batch_mono
    (shift_mono ((le_div_iff₀ lp).mp ds.2.2) (le_refl (x i))))
  filter_upwards [hz] with n hn j
  obtain ⟨w,he,hw⟩ := hbuf.edge i hn (hφ.near n j _ (z n).property)
    (min_le_left ..) ds.1
  exact ⟨_,hw,he.symm⟩

variable [Live P] [Span e P] {x : ι → Cloud e A}

lemma Aim.tame (h : Aim p φ d) (L : Run e) (z : Point H) :
    e.Tame (query p L (dest φ z)) :=
  tame_query (.of_forall fun n i => h.maps n i (z n).property)

/-- Query extension upon a fixed floor, shifted back by cost c. -/
def beam (p : Pane H g) (L M : Run e) (x : ι → Cloud e A) (r c : ℝ)
    (φ : Bow X P) (z : Point H) : Cell e A P :=
  shift (-c) ((desk g L M x).extend (air (query p L (dest φ z)))
    (batch P (shift (-r) 0)))

lemma Aim.send_beam (h : Aim p φ d) (x : ι → Cloud e A) (r c : ℝ) (z : Point H) :
    Send (desk g L M x) (query p L (dest φ z)) (shift c (beam p L M x r c φ z)) := by
  simpa [beam] using Send.extend (h.tame L z) (desk g L M x) (batch P (shift (-r) 0))

lemma Aim.beam_le (h : Aim p φ d) {z : Point H} {Y : Cell e A P} :
    beam p L M x r c φ z ≤ Y ↔
      Send (desk g L M x) (query p L (dest φ z)) (shift c Y) ∧
      batch P (shift (-r) 0) ≤ shift c Y := by
  rw [beam,shift_le_iff,neg_neg,extend_le (admits (h.tame L z))]
  rfl

omit [Nonempty ι] [Live P] [Span e P] in
lemma query_congr {y y' : ∀ n, P n → X} (L : Run e) (h : ∀ᶠ n in e.u, y n = y' n) :
    ∀ᶠ n in e.u, query p L y n = query p L y' n := by
  filter_upwards [h] with n hn
  ext i j : 2
  rw [query_entry,query_entry,hn]

lemma Reach.voice (hr : Reach p L M r c d b)
    (hx : ∀ i, Box r (x i)) (hφ : Aim p φ d) :
    Voice H (batch P ∘ x) (beam p L M x r c φ) := by
  constructor
  · exact ((Positive.const _).extend (.const _) (opHol_air A (hφ.op L))
      (fun z => admits (hφ.tame L z))).shift (-c)
  · intro z i hi
    rw [hφ.beam_le,Function.comp_apply, ← batch_shift]
    exact ⟨hr.edge hx hφ z i hi,batch_mono ((hx i).1.trans (le_shift_self hr.budget _))⟩

lemma Reach.shuttle [CompactSpace X] (hr : Reach p L M r c d b)
    (hx : ∀ i, Box r (x i)) (hφ : Aim p φ (b/2)) {ε} (hε : 0 ≤ ε) :
    Shuttle H (batch P ∘ x) ε (beam p L M x r c φ) := by
  refine ⟨hr.voice hx (hφ.mono ((half_lt_self hr.pos).le.trans hr.room)),
    b/2,half_pos hr.pos,fun z w h => ?_⟩
  have vc := venue_outside H
  have hy : ∀ᶠ n in e.u, ∀ i, dist (w n : X) (dest φ z n i) ≤ b := by
    filter_upwards [((vc.tendsto e z).dist (vc.tendsto e w)).eventually (ge_mem_nhds h)]
      with n (hn : dist (z n : X) (w n : X) ≤ b/2) i

    refine (dist_triangle _ (z n : X) _).trans ?_
    rw [dist_comm (w n : X),dest]
    linarith [hφ.near n i _ (z n).property]
  obtain ⟨ψ,hψ,he⟩ := hr.reachable.aim hr.pos.le _ _ hy
  refine ⟨_,hr.voice hx hψ,le_trans ?_ (le_shift_self hε _)⟩
  rw [hφ.beam_le]
  have h := hψ.beam_le.mp (le_refl (beam p L M x r c ψ w))
  exact ⟨h.1.congr (query_congr L he),h.2⟩

variable [CompactSpace X] [ConnectedSpace X] {u : X → Cloud e A}

omit [Fintype ι] [Nonempty ι] [CompactSpace X] [ConnectedSpace X] in
lemma Track.batchMap (hu : Track H x u) (P : Slot) [Live P] :
    Track H (batch P ∘ x) (batch P ∘ u) :=
  (Track.const H (0 : Cloud e P)).ten hu

lemma Voice.below {v : Point H → Cloud e A} (h : Voice H x v) (hu : Track H x u) (w : Point H) :
    v w ≤ u (st e w) := by
  refine hu.silk.sheen.compare h.pos (venue_outside H) ?_ w
  intro y hy
  obtain ⟨i,hi⟩ := onEdge_exists e hy
  rw [hu.edge i _ hi.st_mem]
  exact h.edge y i hi

lemma Reach.roam (hr : Reach p L M r c d b) (hx : ∀ i, Box r (x i))
    (hu : Track H x u) {z : X} (hz : z ∈ H.outside) {y : ∀ n, P n → X}
    (hy : ∀ᶠ n in e.u, ∀ i, dist z (y n i) ≤ b) :
    Send (desk g L M x) (query p L y) (batch P (shift c (u z))) := by
  obtain ⟨φ,hφ,he⟩ := hr.reachable.aim hr.pos.le (fun _ => ⟨z,hz⟩) y hy
  have h := (hφ.beam_le.mp ((hr.voice hx hφ).below (hu.batchMap P)
    (fun _ => ⟨z,hz⟩))).1
  simpa [batch_shift] using h.congr (query_congr L he)

omit [CompactSpace X] [Live A] [Live P] [Span e P] in
lemma maximum_send {P Q : Slot} [Live P] [Live Q] [Span e P] [Span e Q]
    {A : Slot} [Live A] {K : Set X} (Kc : Venue K)
    (a : Cell e A Q)
    {f : (ℕ → K) → Op P Q} {v : (ℕ → K) → Cell e A P}
    (hv : Sheen K v) (hf : OpHol (plot K) f) (ht : ∀ w, e.Tame (f w))
    (hb : ∀ w : ℕ → K, (∀ n, (w n : X) ∈ frontier K) → Send a (f w) (v w))
    (w : ℕ → K) : Send a (f w) (v w) := by
  have pos := (Positive.const a).extend hv.pos (opHol_air A hf)
    (fun w => admits (ht w))
  exact ((extend_le (admits (ht w))).mp (hv.compare pos Kc
    (fun w hw => (extend_le (admits (ht w))).mpr ⟨(hb w hw).carry,le_rfl⟩) w)).1

/-- Narrow angular sample bound at all collar depths: the width of the
angular window may depend on global constants, but not on depth. -/
def Samples (H : Config X ι) (g : Note.Graph ι) (L M : Run e) (r t ε η : ℝ) :=
  ∀ {A : Slot} [Live A] {x : ι → Cloud e A} {u}, (∀ i, Box r (x i)) →
    Track H x u → ∀ (i : ι) (z : ℂ), z ∈ ann t →
    ∀ {P : Slot} [Live P] [Span e P] (σ : ∀ n, P n → ℂ),
    (∀ n j, ‖σ n j‖ = 1 ∧ dist 1 (σ n j) ≤ η) →

    Send (desk g L M x) (snap g L M i (fun n j => z * σ n j))
      (batch P (shift (ε * Real.log ‖z‖) (u ((H.hole i).map z))))

lemma Accuracy.samples [GoodMetric X] {α t ε : ℝ} (ha : Accuracy p α)
    (hs : Slides H) (L M : Run e) (deep : 2*r ≤ α*M.w)
    (ht : Depth H t) (hta : t ≤ α) (hε : 0 < ε) :
    ∃ η > 0, Samples H g L M r t ε η := by
  obtain ⟨d,b,hr⟩ := ha.reach hs L M deep (mul_pos hε ht.pos)
  obtain ⟨C,hC,hleg⟩ := ht.leg
  let η := (b/2) / (C * Real.exp t)
  have hb := hr.pos
  refine ⟨η,by unfold η; positivity,?_⟩
  intro A _ x u hx hu i z hz P _ _ σ hσ
  let k := (H.hole i).map
  have silk : Silk (ann t) (fun z => batch P (u (k z))) :=
    (hu.batchMap P).collar ht i
  have she := ann.shift_pos silk.sheen ε
  have norm (v : ℂ) n j : ‖v * σ n j‖ = ‖v‖ := by simp [(hσ n j).1]
  have maps (n j) : MapsTo (fun v => v * σ n j) (ann t) (ann t) :=
    fun v hv => by simpa [ann,(hσ n j).1] using hv
  let y (w : ℕ → ann t) n j := k ((w n : ℂ) * σ n j)
  let f w := query p L (y w)

  have mp : MapsTo k (ann t) p.domain :=
    fun _ hz => interior_subset (p.neighborhood (ht.ann_maps i hz))
  have hol : OpHol (plot (ann t)) f := by
    rintro n j ⟨o,l⟩
    have hh := ((p.hol o l).comp (ht.ann_hol i) mp).comp
      (fun _ _ => holAt_id.fun_mul holAt_const) (maps n j)
    exact ⟨_,plot_hol hh.continuousOn (hh.mono interior_subset),fun w => rfl⟩
  have tame w : e.Tame (f w) :=
    tame_query (.of_forall (fun _ _ => mp (maps _ _ (w _).property)))
  have st_mem := (ann.venue t).st_mem e
  have claim w : Send (desk g L M x) (f w)
      (shift (ε * Real.log ‖st e w‖) (batch P (u (k (st e w))))) := by
    refine maximum_send (ann.venue t) _ she hol tame ?_ w
    intro w hw
    rw [← batch_shift]
    have ev : (∀ᶠ n in e.u, ‖(w n : ℂ)‖ = 1) ∨
        (∀ᶠ n in e.u, ‖(w n : ℂ)‖ = Real.exp t) :=
      Ultrafilter.eventually_or.mp (.of_forall fun n => ann.edge (hw n))
    have tw := (ann.venue t).tendsto e w
    rcases ev with ev | ev
    · have eu := tendsto_nhds_unique_of_eventuallyEq tw.norm tendsto_const_nhds ev
      rw [eu,Real.log_one,mul_zero,shift_zero,
        show u (k (st e w)) = x i from hu.at_one i _ eu]

      have h' : ∀ᶠ n in e.u, ∀ j, ∃ v : ℂ, ‖v‖ ∈ Icc (Real.exp (-0)) (Real.exp 0) ∧ y w n j = k v :=
        ev.mono (fun n hn j => ⟨(w n : ℂ) * σ n j, by simp [(hσ n j).1,hn],rfl⟩)
      simpa using ha.collar (L:=L) (i:=i) le_rfl ha.1.le deep hx h'
    · have eu := tendsto_nhds_unique_of_eventuallyEq tw.norm tendsto_const_nhds ev
      rw [eu,Real.log_exp]
      refine hr.roam hx hu (ht.ann_maps i (st_mem _)) ?_
      have tk := (ann.venue t).tendsto_comp e w (ht.ann_hol i).continuousOn
      filter_upwards [Metric.tendsto_nhds.mp tk _ (half_pos hb)] with n hn j
      refine (dist_triangle _ (k (w n)) _).trans ?_
      rw [dist_comm _ (k (w n)), ← add_halves b]
      refine add_le_add hn.le ((hleg i _ (w n).property _ (maps n j (w n).property)).trans ?_)
      calc
        _ = C * (‖(w n : ℂ)‖ * dist 1 (σ n j)) := by
          rw [dist_eq_norm,dist_eq_norm, ← norm_mul,mul_sub,mul_one]
        _ ≤ C * (Real.exp t * η) := by
          gcongr
          · exact (w n).property.2
          · exact (hσ n j).2
        _ = b/2 := by unfold η; field_simp
  let w : ℕ → ann t := fun _ => ⟨z,hz⟩
  refine (ha.swap (y:=y w) ?_ deep (fun i => (hx i).2) ?_).mp ?_

  · refine .of_forall (fun n j => ⟨?_,rfl⟩)
    rw [norm]
    exact ⟨(Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.1.le)).trans hz.1,
      hz.2.trans (Real.exp_le_exp.mpr hta)⟩
  · exact ((Track.const H _).mono hu (fun i => (hx i).1) _).trans
      (le_shift_self (mul_nonneg hε.le (ann.log_mem hz).1) _)
  · simpa [w,f,batch_shift] using claim w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
