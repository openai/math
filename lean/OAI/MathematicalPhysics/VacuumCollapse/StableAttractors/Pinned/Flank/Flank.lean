module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Shade.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Microlocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank.Launch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Short
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice

/-!
# Eliminating node concentration [V M4] and finishing [V M5–6]

We follow the logic of the Node Lemma. Ray alternative only needed
in the strict interior of H. At the end, any remaining activity on H can
be excluded directly by short reach and horizon dynamics to the sink.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank

set_option autoImplicit false

noncomputable section

open Focus Aug Set Filter Topology Ray Pinned.Track Cyl

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {D : Shade j K p} [c.Ready]

/-- Support closure. -/
def ink (D : Shade j K p) := closure {x | D.Active x}

variable (h : D.Valid v) {x y : X 4}
include h

lemma echo (n : ℤ) (hx : D.Active x) : D.Active (j.echo n x) := by
  obtain ⟨hx, t, y, ht, hy, hz, hs, hne⟩ := hx
  refine ⟨(j.echo_arena h.deck n).mpr hx, t+((n : ℝ)*j.root.L), y, ?_, hy, hz, ?_, ?_⟩
  · rw [Job.echo_time]; exact ht.add_const _
  · rw [Job.echo_tail]
    intro z he
    apply hs
    have per : Function.Periodic j.base.slice j.root.L := h.toWorld.valid.echo
    evt [he] with he
    simpa only [← zsmul_eq_mul, per.zsmul n _] using he
  · have e := (h.periodic_negl t y).zsmul n 0
    simpa using (not_congr (iff_of_eq e)).mpr (by simpa using hne)

lemma ink_echo (n : ℤ) (hx : x ∈ ink D) : j.echo n x ∈ ink D :=
  Set.MapsTo.closure_of_continuousOn
    (show MapsTo (j.echo n) {x | D.Active x} {x | D.Active x} from fun _ => echo h n)
    (fun y _ => (j.echo_reg n y).continuousAt.continuousWithinAt) hx

lemma ink_tube : ink D ⊆ tube 1 :=
  closure_minimal (fun _ hx => h.toWorld.valid.small hx.1.1) (tube_closed 1)

/-- From ink can reach more ink, conceivably starting at a domain boundary.
Use short reach on *active points* (`Short.extend`), uniformly nearby. -/
lemma reach (hx : x ∈ ink D) (hoff : x ∈ j.D.punct) :
    ∀ᶠ t in 𝓝[>] (x 0), ∃ y ∈ ink D, y 0 = t ∧ (spacetime j.G).Le x y := by
  have q := Short.extend h hoff
  rw [nhds_prod_eq] at q
  obtain ⟨_, hp, _, hs, hq⟩ := eventually_prod_iff.mp q
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hxt
  let K := ink D ∩ slab {t}
  have hc : IsCompact K := (slab_compact isCompact_singleton).inter_left isClosed_closure
  by_contra! hn
  have ev : ∀ᶠ z in 𝓝 x, ∀ y ∈ K, ¬ (spacetime j.G).Le z y := by
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    exact (Geo.closed_le h.toWorld).isOpen_compl.eventually_mem (hn _ hy.1 hy.2.2)
  apply mem_closure_iff_frequently.mp hx
  filter_upwards [ev, hp, (isOpen_lt (continuous_apply 0) continuous_const).eventually_mem hxt]
    with z hz hzp hzt ha
  obtain ⟨y, hl, hyt, hy⟩ := hq hzp ht ha hzt
  exact hz y ⟨subset_closure ⟨hy.1, t, hy.2⟩, hl.right, hyt⟩ hl

lemma onward (hx : x ∈ ink D) (hoff : x ∈ j.D.punct) :
    ∃ᶠ y in 𝓝 x, y ∈ ink D ∧ x 0 < y 0 ∧ (spacetime j.G).Le x y := by
  intro he
  obtain ⟨T, hT, e⟩ := Short.briefly h.toWorld he
  obtain ⟨_, ⟨y, hy, rfl, hl⟩, ht, hlt⟩ := ((reach h hx hoff).and
    ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hT)).and
      (eventually_mem_set.mpr self_mem_nhdsWithin))).exists
  exact e.self_of_nhds y hl ht ⟨hy, hlt, hl⟩

/-! ### Support -/

omit h in
lemma cert_high {G : GField} {H : Horizon} (hg : GoodSide 1 .inner G)
    (hh : IsHorizon 1 .inner G univ H)
    {k : ℕ∞} {f : X 4 → ℝ} {δ : ℝ} (hc : Cert k .inner G univ H f δ) (hk : 1 ≤ k)
    (hx : 0 < gap H x) (hl : (spacetime G).Le x y) (hne : x ≠ y) :
    f x < f y := by
  have hl' : (spacetime G).LeIn (tube 1 ∩ {x | 0 < gap H x}) x y := by
    refine hl.shrink (fun z h₁ _ => ⟨h₁.right, ?_⟩)
    simpa [Side.sign] using hh.barrier_strict hg h₁ (by simpa [Side.sign])
  refine hl'.strict hg.regular (fun z hz => ?_) hne
  apply (ST.tempoAt_coord hg.regular hz.1
    ((hc.reg z trivial hz.1).of_le (by exact_mod_cast hk))).mpr
  intro v hv hn
  have he : 0 < gap H z := hz.2
  have hv₀ : 0 < v 0 := by
    rw [← dtCov_dot (n := 3) v]
    exact (hg.regular.oriented z hz.1).dot_pos hv hn
  have hf := (hc.gt trivial hz.1).mpr he
  have p := (mul_pos hc.pos (sub_pos.mpr hf)).trans_le
    (hc.speed z trivial hz.1 he.le _ (by simp [hv₀.ne']) (hv.smul (inv_pos.mpr hv₀).le))
  simp only [Side.sign, neg_neg, one_mul, map_smul, smul_eq_mul] at p
  exact pos_of_mul_pos_right p (inv_pos.mpr hv₀).le

/-- Maximize the radial certificate over ink: if there's any exterior ink,
the maximizer is exterior, so the certificate is strictly improved by short reach. -/
lemma ink_support (hx : x ∈ ink D) : j.root.airGap x ≤ 0 := by
  by_contra! he
  have g := h.toWorld
  have s := Geo.good g
  have e := Geo.charts g
  obtain ⟨f, δ, hc, per⟩ := s.geo.cert .inner
  let φ := j.root.orbit.phi
  have tube (z) (hz : z ∈ ink D) : φ z ∈ tube 1 :=
    (e.phi_tube (by norm_num)).mpr (ink_tube h hz)
  let F := f ∘ φ
  have eq (z) (hz : z ∈ ink D) : 0.25 < F z ↔ 0 < j.root.airGap z :=
    hc.gt trivial (tube z hz)
  let X₀ := ink D ∩ slab (Icc (x 0) (x 0 + j.root.L))
  have mem : x ∈ X₀ := ⟨hx, ink_tube h hx, le_rfl, (lt_add_of_pos_right _ g.positive).le⟩
  have cp : IsCompact X₀ := (slab_compact isCompact_Icc).inter_left isClosed_closure
  have cont : ContinuousOn F X₀ := fun z hz =>
    ((hc.reg _ trivial (tube z hz.1)).continuousAt.comp
      (e.phi_reg z).continuousAt).continuousWithinAt
  obtain ⟨z, hz, hm⟩ := cp.exists_isMaxOn ⟨x, mem⟩ cont
  have hez := (eq _ hz.1).mp (((eq x hx).mpr he).trans_le (hm mem))
  have off : z ∈ j.D.punct := by
    intro hf
    rw [← X.cons_tail z, hf, Geo.center g, s.airGap_focus] at hez
    exact lt_irrefl _ hez
  obtain ⟨y, hy, hlt, hl⟩ := (onward h hz.1 off).exists
  have hk : 1 ≤ (↑(c.M-10) : ℕ∞) := by
    have := Source.Config.Ready.large (c := c)
    exact_mod_cast (show 1 ≤ c.M-10 by omega)
  have boost : f (φ z) < f (φ y) := cert_high (s.sideTwo.of_le (by decide))
    (s.horTwo.of_le (by decide)) hc hk hez (g.toLab hl)
    (fun h => hlt.ne (by simpa [φ] using congrArg (fun x : X 4 => x 0) h))
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico g.positive (y 0) (x 0)
  have hi := ink_echo h n hy
  have hm' : j.echo n y ∈ X₀ :=
    ⟨hi, ink_tube h hi, by simpa [Job.echo_time] using Ico_subset_Icc_self hn⟩
  have fe : F (j.echo n y) = F y :=
    (congrArg f (e.phi_shift n y)).trans (per.int_mul n (φ y))
  exact boost.not_ge (fe.symm.trans_le (hm hm'))

lemma support (hx : D.Active x) : j.root.airGap x ≤ 0 :=
  ink_support h (subset_closure hx)

/-! ### Node exclusion -/

/-- Wave front cannot ride an escaping ray that misses the bad nodes. -/
lemma escape {σ a : ℝ} {z : Phase 3} (hs : σ ≠ 0)
    (hx : event a z ∈ clean j) (he : Safe j (ink D) a z) :
    ¬ D.WF (event a z) (finger j.G σ a z).2 := by
  intro hw
  obtain ⟨b, hab, hb, hen, hout⟩ := he
  let Z := (flow j.G 0 a · z)
  let e := j.root.land a z
  let U := {s ∈ Ico a b | e s ∈ clean j ∧ D.WF (e s) (path j.G σ a z s).2}
  have ha : a ∈ U := by
    simpa only [U, e, mem_ofPred_eq, Station.land, path, flow_self] using
      (And.intro (left_mem_Ico.mpr hab) (And.intro hx hw))
  let t := sSup U
  have upper : b ∈ upperBounds U := fun _ h => h.1.2.le
  have lub : IsLUB U t := isLUB_csSup ⟨a, ha⟩ ⟨b, upper⟩
  have hat : a ≤ t := lub.1 ha
  have htb := lub.2 upper
  have freq : ∃ᶠ s in 𝓝 t, s ∈ U := mem_closure_iff_frequently.mp (lub.mem_closure ⟨a, ha⟩)
  have ht := hb.mono (mem_uIcc_of_le hat htb)
  have hZ : Tendsto Z (𝓝 t) (𝓝 (Z t)) := ht.hasDerivAt.continuousAt
  have hFlows : ∀ᶠ s in 𝓝 t, Flows j.G 0 a s z :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually ht.eventually
  -- Ink at the obstruction. It cannot be the escaping end of the ray.
  have hf : e t ∈ ink D :=
    mem_closure_iff_frequently.mpr
      (fun hf' => freq <| ((Geo.land_cont ht).eventually hf').mono fun _ hh hU => hh (h.active hU.2.2))
  have hlt : t < b := by
    refine htb.lt_of_ne ?_
    intro heq
    rw [← heq] at hout
    rcases hout with ho | ⟨ho, ho'⟩
    · exact (ink_support h hf).not_gt ho
    · have ev := eventually_nhdsWithin_iff.mp (h.crossing hs ht.good.snd_ne ho (ho' σ hs))
      obtain ⟨s, ⟨⟨-, hsb⟩, hsc, hsw⟩, hsf, hn⟩ := (freq.and_eventually (hFlows.and ev)).exists
      specialize hn (show s < t by rwa [heq])
      unfold path at hn
      rw [ht.flow_change hsf] at hn
      exact hn hsc hsw
  -- Therefore transverse here: not a node; clean arc just before.
  have hein := hen t ⟨hat, hlt⟩
  have hd := Geo.dense h.toWorld hat ht hx hein.1
  have htr : Transverse j t (Z t) := by
    refine ⟨⟨hein.1, fun hno => hein.2 ⟨hno, hf⟩⟩, ?_⟩
    refine Eventually.frequently ?_
    filter_upwards [hd.filter_mono (nhdsLT_le_nhdsNE _), hFlows.filter_mono nhdsWithin_le_nhds]
      with s hsc hsf
    dsimp only [Z]
    rw [ht.flow_change hsf]
    exact hsc
  -- Jump from s ∈ U near t to clean u slightly after t, contradicting maximality.
  have hprop := h.transverse ht.good.snd_ne htr isOpen_univ (mem_univ _)
  rw [nhds_prod_eq] at hprop
  obtain ⟨s, hsU, hsf, hsp⟩ := (freq.and_eventually
    (hFlows.and ((tendsto_id.prodMk_nhds hZ).eventually hprop.curry))).exists
  suffices hevent : ∀ᶠ _u in 𝓝[>] t, False from hevent.exists.choose_spec
  filter_upwards [hsp.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hlt,
    hd.filter_mono (nhdsGT_le_nhdsNE _)] with u hup hub huc
  refine hub.1.not_ge (lub.1 ⟨⟨hat.trans hub.1.le, hub.2⟩, huc, ?_⟩)
  have hfwd := (hup σ hs hsU.2.1).1 ((lub.1 hsU).trans_lt hub.1)
  have huf := hb.mono (mem_uIcc_of_le (hat.trans hub.1.le) hub.2.le)
  dsimp only [path, id_eq, Z] at hfwd
  rw [hsf.flow_change huf] at hfwd
  exact hfwd huc hsU.2.2

lemma aimed {x ξ : X 4} (hx : x ∈ clean j) (hw : D.WF x ξ) :
    ∃ m ∈ shell 3, ∃ σ : ℝ, σ ≠ 0 ∧ σ • cov (j.G x) 0 m = ξ := by
  obtain ⟨σ, z, hs, hz, he⟩ := h.characteristic hx hw
  simp only [finger, Prod.mk.injEq] at he
  have hb : 0 < Ray.freq z := freq_pos.mpr hz
  refine ⟨_, freq_dir hz, σ * Ray.freq z, mul_ne_zero hs hb.ne', ?_⟩
  rw [he.1] at he
  rw [mul_smul, ← cov_dil _ _ hb.le, mul_zero, show Ray.freq z • (dir z).2 = z.2 from
    congrArg Prod.snd (dil_dir z)]
  exact he.2

lemma inactive {x : X 4} (hx : x ∈ clean j)
    (he : ∀ m ∈ shell 3, Safe j (ink D) (x 0) (x.tail, m)) :
    ¬ D.Active x := by
  intro ha
  obtain ⟨ξ, hw⟩ := h.front hx ha
  obtain ⟨m, hm, σ, hs, rfl⟩ := aimed h hx hw
  exact escape h hs (by simpa [event]) (he m hm) (by simpa [finger, event])

lemma behind (i : j.Id) :
    ∀ᶠ x in 𝓝 (j.vertex i), j.tv i < x 0 → x ∈ clean j → ¬ D.Active x := by
  filter_upwards [Geo.after_node h.toWorld i] with x hx hl hc
  exact inactive h hc (fun m hm => hx hl m hm _)

variable {a b : ℝ} {i : j.Id} (L : Lane j i a b)
include L

/-- Near a lane point, clean WF must admit a backward probe ending outside
the causal future of the launch. `Geo.angles` gives escape or geometric
separation, locally around each direction; use compact normalized directions. -/
lemma separate {t : ℝ} (ht : t ∈ Ioo a b) {U : Set (X 4)}
    (hu : IsOpen U) (hu' : Geo.arc j i t ∈ U) :
    ∀ᶠ x in 𝓝 (Geo.arc j i t), x ∈ clean j → ∀ ξ, D.WF x ξ →
      ∃ y, Probe K p U x ξ y ∧ ¬ (spacetime j.G).Le (Geo.arc j i a) y := by
  let e := Geo.arc j i t
  let Q (x ξ : X 4) := x ∈ clean j → D.WF x ξ →
    ∃ y, Probe K p U x ξ y ∧ ¬ (spacetime j.G).Le (Geo.arc j i a) y
  have main (w : Phase 3) (hw : w.2 ≠ 0) (hx : event t w = e) :
      ∀ᶠ r in 𝓝 (t, w), ∀ σ : ℝ, σ ≠ 0 →
        Q (event r.1 r.2) (finger j.G σ r.1 r.2).2 := by
    rcases Geo.angles h.toWorld L ht hw hx with he | ⟨ht', hfeet⟩
    · filter_upwards [he] with r hr σ hs hr' hw'
      exact (escape h hs hr' (hr _) hw').elim
    have ev := h.transverse hw ht' hu (hx.symm ▸ hu')
    rw [nhds_prod_eq] at ev
    obtain ⟨P, hp, O, ho, he⟩ := eventually_prod_iff.mp ev
    have hs : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    obtain ⟨s, hs', hso, hsf⟩ := (hs.and ((ho.filter_mono nhdsWithin_le_nhds).and hfeet)).exists
    have hsnear : ∀ᶠ r in 𝓝 (t, w), s < r.1 :=
      (isOpen_lt continuous_const continuous_fst).eventually_mem hs'
    filter_upwards [hp, hsnear, hsf] with r hr hlt hr' σ hσ hc _
    exact ⟨_, (he hr hso σ hσ hc).2 hlt, hr'⟩
  have ev := Geo.all_directions (x := e)
    (P := fun s w => ∀ σ : ℝ, σ ≠ 0 → Q (event s w) (finger j.G σ s w).2)
    (fun w hw hx => main w hw hx)
  filter_upwards [ev] with x hx hc ξ hw
  obtain ⟨m, hm, σ, hs, rfl⟩ := aimed h hc hw
  have : Q x (σ • cov (j.G x) 0 m) := by simpa [finger, event] using hx m hm σ hs
  exact this hc hw

/-- Collar argument. Lane can't start active if clean activity is ruled out
in a neighborhood of that starting point. We would launch a fresh active
witness there, then taper the resulting wave along the lane, generating a
detectable force (`launch`). There would have to be WF heard in that force;
only possible in the clean collar. But this is ruled out if we taper in a
sufficiently thin tube (use set S below); indeed the backward probe of
`separate` would require primal activity at its foot, which is outside the
launch's causal future. -/
lemma guard (hbase : ∀ᶠ x in 𝓝 (Geo.arc j i a), x ∈ clean j → ¬ D.Active x) :
    ¬ D.Active (Geo.arc j i a) := by
  intro ha
  obtain ⟨t, u, ht, hpure, hl⟩ := launch h L ha
  let reach := (spacetime j.G).Le (Geo.arc j i a)
  let S := {x | x ∈ clean j → ∀ ξ, D.WF x ξ →
    ∃ U y, Pure K p u U reach ∧ Probe K p U x ξ y ∧ ¬ reach y}
  have hS (s) (hs : s ∈ Ico a b) : S ∈ 𝓝 (Geo.arc j i s) := by
    rcases hs.1.eq_or_lt with rfl | hlt
    · filter_upwards [hbase] with x hx hc ξ hw
      exact (hx hc (h.active hw)).elim
    · obtain ⟨U, hu, hU, hp⟩ := hpure _ ⟨hlt, hs.2⟩
      filter_upwards [separate h L ⟨hlt, hs.2⟩ hu hU] with x hx hc ξ hw
      obtain ⟨y, hy⟩ := hx hc _ hw
      exact ⟨U, y, hp, hy⟩
  obtain ⟨χ, f, hc, hf, hs, hn⟩ := hl S hS
  have hs' (y : ℋ (X 4)) (hy : Ev (f y ≠ 0)) :
      ∃ x ∈ j.arena, Cv y x ∧ x 0 ∈ Ioo a b := by
    obtain ⟨x, hx, he, ht, -⟩ := hs y hy
    exact ⟨x, hx, he, ht⟩
  have htb : Ev (t < b ∧ b ≤ t + j.root.L) :=
    (ht.eventually_lt tendsto_const_nhds L.start).and
      ((tendsto_const_nhds.eventually_lt (ht.add_const _) L.short).mono fun _ => le_of_lt)
  obtain ⟨y, x, ξ, hy, hx, hw, hh⟩ := h.extract ht cv_const htb hf hs' hn
  obtain ⟨x', -, hx', -, hm, hclean, O, hO, he⟩ := hs y hy
  obtain rfl := tendsto_nhds_unique hx hx'
  obtain ⟨U, w, hp, hprobe, hnot⟩ := hm (hclean (support h (h.active hw))) ξ hw
  obtain ⟨y', hy', hyy⟩ := hprobe u f χ O hp.eqn hp.bound hO (fun _ _ => hc _ trivial) he hh
  exact hnot (hp.origin hy' hyy)

omit L

lemma after (i : j.Id) (hq : j.vertex i ∈ ink D) :
    ∃ᶠ x in 𝓝 (j.vertex i), j.tv i < x 0 ∧ D.Active x := by
  have hi := Geo.nongap h.toWorld (Geo.vertex_gap h.toWorld i)
  intro he
  obtain ⟨y, ⟨hy, hlt, -⟩, he⟩ := ((onward h hq (interior_subset hi).2).and_eventually
    he.eventually_nhds).exists
  apply mem_closure_iff_frequently.mp hy
  filter_upwards [he, (isOpen_lt continuous_const (continuous_apply 0)).eventually_mem hlt]
    with x hx hl ha
  exact hx ⟨hl, ha⟩

/-- Ink at a node would force activity right after (`after`); this would
have to be at the start of a lane, without nearby clean activity (`Geo.behind`,
`behind`), which is impossible (`guard`). -/
lemma no_node : Disjoint j.nodes (ink D) := by
  refine disjoint_left.mpr fun q hq hq' => ?_
  obtain ⟨i, n, rfl⟩ := Geo.node hq
  have hi := ink_echo h (-n) hq'
  rw [Job.echo_neg_echo] at hi
  obtain ⟨x, ⟨ht, ha⟩, hl, hb⟩ := ((after h i hi).and_eventually
    ((Geo.behind h.toWorld i).and (behind h i).eventually_nhds)).exists
  have hb' : ∀ᶠ y in 𝓝 x, y ∈ clean j → ¬ D.Active y := by
    filter_upwards [hb, (isOpen_lt continuous_const (continuous_apply 0)).eventually_mem ht]
      with y h h'
    exact h h'
  rcases hl ht with hc | ⟨a, b, rfl, hlane⟩
  · exact hb'.self_of_nhds hc ha
  · exact guard h hlane hb' ha

/-- And so clean activity can only lie on H. -/
lemma clean_gap (x : X 4) (hx : x ∈ clean j) (ha : D.Active x) :
    j.root.airGap x = 0 := by
  refine (support h ha).eq_or_lt.resolve_right fun hlt => inactive h hx ?_ ha
  intro m hm
  have hz := freq_pos.mp ((show Ray.freq (x.tail, m) = 1 from hm).symm ▸ one_pos)
  exact Geo.safe h.toWorld hz (by simpa [event]) (no_node h)

/-! ### Beyond node exclusion: eliminate H, then lines -/

/-- Propagate ink to a prescribed time provided the axis is not met on the way. -/
lemma extend (hx : x ∈ ink D)
    (hoff : ∀ y ∈ ink D, (spacetime j.G).Le x y → y ∈ j.D.punct)
    (t) (ht : x 0 ≤ t) :
    ∃ y ∈ ink D, y 0 = t ∧ (spacetime j.G).Le x y := by
  let U := slab (Icc (x 0) t) ∩ ink D ∩ {y | (spacetime j.G).Le x y}
  have cp : IsCompact U :=
    ((slab_compact isCompact_Icc).inter_right isClosed_closure).inter_right
      ((Geo.closed_le h.toWorld).preimage (continuous_const.prodMk continuous_id))
  have mem : x ∈ U :=
    ⟨⟨⟨ink_tube h hx, le_rfl, ht⟩, hx⟩, ST.Le.refl (ink_tube h hx)⟩
  obtain ⟨y, ⟨⟨⟨-, l, r⟩, hy⟩, hl⟩, hm⟩ :=
    cp.exists_isMaxOn ⟨_, mem⟩ (continuous_apply 0).continuousOn
  refine ⟨y, hy, r.eq_or_lt.resolve_right (fun lt => ?_), hl⟩
  obtain ⟨_, ⟨z, hz, rfl, hz'⟩, lz, rz⟩ := ((reach h hy (hoff y hy hl)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT lt))).exists
  exact lz.not_ge (hm ⟨⟨⟨ink_tube h hz, l.trans lz.le, rz.le⟩, hz⟩, hl.trans hz'⟩)

/-- Thus any off-axis ink must actually be strictly *inside*; otherwise it
would reach any sink patch, contrary to the sink argument. -/
lemma gap (hx : x ∈ ink D) (off : x ∈ j.D.punct) : j.root.airGap x < 0 := by
  refine (ink_support h hx).lt_of_ne fun he => ?_
  obtain ⟨S, hs⟩ := (Geo.good h.toWorld).hasNS
  obtain ⟨t, ht⟩ := h.sink hs (clean_gap h)
  have hy : south j S t ∈ ink D := h.toWorld.attract hs isClosed_closure
    (fun n _ => ink_echo h n) (fun {_} => ink_support h) off he (extend h hx) t
  exact mem_closure_iff_frequently.mp hy ht

/-- Therefore off-axis ink can only lie on beam lines. -/
lemma line (hx : x ∈ ink D) (off : x ∈ j.D.punct) : x ∈ j.lines := by
  by_contra he
  have hc : x ∈ clean j := ⟨Geo.nongap h.toWorld (gap h hx off), he⟩
  apply mem_closure_iff_frequently.mp hx
  filter_upwards [h.clean_open.eventually_mem hc] with y hy ha
  exact (gap h (subset_closure ha) ha.1.2).ne (clean_gap h y hy ha)

/-- Impossible by short reach: ink would have to continue along such a line. -/
lemma finish {i : j.Id} (hx : x ∈ ink D) (hl : x ∈ Geo.line j i) : False := by
  have g := h.toWorld
  have ht := g.guard.beam_of (Geo.width g) i
  have cp := (ht.tube_compact (x 0)).inter_left (show IsClosed (ink D) from isClosed_closure)
  obtain ⟨y, ⟨hy, hyl, hxy⟩, hm⟩ := cp.exists_isMaxOn ⟨x, hx, hl, le_rfl⟩
    (continuous_apply 0).continuousOn
  have off := g.guard.avoids i (Veil.Beam.tube_mono (Geo.width g) hyl)
  apply onward h hy off
  filter_upwards [Geo.line_near g hyl,
    (isOpen_ne_fun X.continuous_tail continuous_const).eventually_mem off] with z hz off'
  rintro ⟨hi, hlt, -⟩
  exact hlt.not_ge (hm ⟨hi, hz (line h hi off'), hxy.trans hlt.le⟩)

/-- Spectral exclusion ([V] M) formal endgame: there's no valid dual. -/
public theorem exclude : False := by
  obtain ⟨x, hx⟩ := h.point
  have hi : x ∈ ink D := subset_closure hx
  obtain ⟨i, n, hn⟩ := line h hi hx.1.2
  exact finish h (ink_echo h (-n) hi) hn

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank
