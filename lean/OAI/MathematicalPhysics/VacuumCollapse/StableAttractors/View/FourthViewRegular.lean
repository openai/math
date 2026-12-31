module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

-- internal

/-!
# Interpolation on regular views

`Reg x` is geometry on the scales below the cap. At each domain point,
an inward cone persists on all strictly smaller scales with weight increasing
by at most a subpower factor.

Results:

* Finite-order interpolation on a regular view.
* At fixed cap, a low estimate renews to `Band`.
* Segment propagation, even without regularity.
* Regularity with exponential weights and past restriction.
* Localization of regular views to a power neighborhood.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

section

variable {K : Scale} {E F ι : Type} {d : View K E}
variable {n : ℕ} {x b : ℝ} {f : ℋ (E → F)}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma all_reg : (all K E).Reg x := /-impl-/
  fun _ _ => ⟨0, 1, K.const_bd 0, Ev.all one_pos, (K.const_mag one_ne_zero).lo,
    fun _ _ _ _ _ _ _ => ⟨trivial, .refl⟩⟩

lemma Reg.mono (h : d.Reg x) {x' : ℝ} (hx : x ≤ x') : d.Reg x' := /-impl-/ by
  intro y hy
  obtain ⟨v, δ, hv, hp, hd, hs⟩ := h y hy
  exact ⟨v, δ, hv, hp, hd, fun u hu r hr =>
    hs u hu r (lt_of_le_of_lt (max_le_max hx le_rfl) hr)⟩

/-- Pass to a smaller domain with possibly changed weight, provided the
conclusion passes to the new view for fine steps. -/
lemma Reg.shrink {s : View K E} (h : d.Reg x)
    (sub : ∀ y : ℋ E, s.has y → d.has y)
    (step : ∀ (y z : ℋ E) (r : ℝ), max x 0 < r → K.Bd (-r) (z-y) →
      s.has y → d.has z → K.g.Dom (d.w z) (d.w y) →
      s.has z ∧ K.g.Dom (s.w z) (s.w y)) : s.Reg x := /-impl-/ by
  intro y hy
  obtain ⟨v, δ, hv, hp, hd, hs⟩ := h y (sub y hy)
  refine ⟨v, min δ 1, hv, hp.mono (fun h => lt_min h one_pos), ?_, ?_⟩
  · intro b hb
    evt [hd b hb, (K.const_mag (one_ne_zero (α := ℝ))).lo b hb] with h h'
    rcases min_choice δ 1 with e | e <;> rw [e] <;> assumption
  intro u hu r hr t ht ht'
  obtain ⟨hz, hw⟩ := hs u (hu.mono fun h => (le_min_iff.mp h).1) r hr t ht ht'
  apply step y _ r hr _ hy hz hw
  have ha : K.Bd 0 (u - v) :=
    .of_le (by evt [hu]; rw [Real.rpow_zero, ← dist_eq_norm]; exact (le_min_iff.mp hu).2)
  have hb : K.Bd 0 u := by simpa using ha.add hv
  simpa using ht.smul hb

lemma Reg.bare (h : d.Reg x) : d.bare.Reg x := /-impl-/
  h.shrink (fun _ hy => hy) fun _ _ _ _ _ _ hz _ => ⟨hz, .refl⟩

/-! ## Interpolation -/

variable [Axes E ι] [Finite ι]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

-- begin internal

private lemma rich (h : d.Reg x) {r : ℝ} (hr : max x 0 < r) :
    K.g.Rich (fun _ => K.val ^ r) d.has d.w := by
  let := Fintype.ofFinite ι
  refine Gauge.rich_cone (Ev.all <| Real.rpow_pos_of_pos K.pos r) fun y hy => ?_
  obtain ⟨v, δ, hv, hp, hd, hs⟩ := h y hy
  refine ⟨v, δ, by simpa using hv.dom, hp, ?_, fun u hu t ht =>
    hs u hu r hr t ?_ (ht.mono fun h => h.1)⟩
  · simpa using hd.dom.congr_right (hp.mono fun h => Real.norm_of_nonneg h.le)
  · refine (K.pow_mag (-r)).bd.mono_left ?_
    evt [ht]
    rw [Real.rpow_neg K.pos.le, Real.norm_of_nonneg ht.1]
    exact ht.2.trans (le_abs_self _)

omit [Finite ι] in
private lemma top {s : ℋ ℝ} {r : ℝ} {y : ℋ E} (h : d.Low n b f)
    (hy : d.has y) (hs : K.g.Dom (d.w y * K.val ^ b) (s * K.val ^ (n * r))) :
    K.g.TopBound n f y (fun _ => K.val ^ r) s := by
  refine ⟨(h y hy).uc _ le_rfl, fun w hw =>
    ((h.jet w hw.le y hy).trans hs).congr_right ?_⟩
  evt []
  rw [mul_comm _ r, Real.rpow_mul_natCast K.pos.le]
  simp [hw]

private lemma split [Cur] (K : Scale) (a b : ℝ) :
    K.val ^ (a + b) = K.val ^ a * K.val ^ b :=
  Real.rpow_add K.pos a b

private lemma interpolate_here (h : d.Reg x) (hb : d.Bd b f)
    (hn : d.Low n (b + n * max x 0) f) (y : ℋ E) (hy : d.has y) :
    K.g.Sym n f y (fun _ => K.val ^ max x 0) (d.w y * K.val ^ b) := by
  let := Fintype.ofFinite ι
  refine Gauge.Sym.close_cost fun ε hε => ?_
  simp_rw [← split]
  refine (rich h (lt_add_of_pos_right _ hε)).sym (fun z hz => ⟨?_, hb z hz⟩) hy
  have hn' : d.Low n (b + n * (max x 0 + ε)) f :=
    hn.grow (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hε.le) (by positivity)))
  refine top hn' hz (Gauge.Dom.refl.congr_right ?_)
  evt []
  rw [Real.rpow_add K.pos, mul_assoc]

-- end internal

/-- From a value estimate and a fixed-order bound, all intermediate
orders on the same slope. -/
lemma Reg.interpolate (h : d.Reg x) (hb : d.Bd b f)
    (hn : d.Low n (b + n * max x 0) f)
    {m : ℕ} (hm : m ≤ n) :
    d.Low m (b + m * max x 0) f := /-impl-/ by
  obtain ⟨_, hj⟩ := sym_iff_jet.mp (interpolate_here h hb hn)
  refine Low.intro (hn.lower hm).uc fun w hw =>
    (hj w (by exact_mod_cast hw.trans hm)).mono ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hw) (le_max_right ..))

lemma Reg.sym_of_low (h : d.Reg x) (hx : 0 ≤ x) (hb : d.Bd b f)
    (hn : d.Low n (b + n * x) f) (y : ℋ E) (hy : d.has y) :
    K.g.Sym n f y (fun _ => K.val ^ x) (d.w y * K.val ^ b) := /-impl-/ by
  simpa only [max_eq_left hx] using
    interpolate_here h hb (n := n) (by simpa only [max_eq_left hx] using hn) y hy

/-! ## Renewal -/

lemma Reg.renew_bd (h : d.Reg x) (hc : d.Cap x f) (hb : d.Bd b f) :
    d.Band 0 x b f := /-impl-/ by
  let := Fintype.ofFinite ι
  have hy (y : ℋ E) (hy : d.has y) :
      K.g.Sym ⊤ f y (fun _ => K.val ^ max x 0) (d.w y * K.val ^ b) := by
    refine Gauge.renew (S := d.has) ?_ ?_ hb hy
    · intro ε hε
      simp_rw [← split]
      exact rich h (lt_add_of_pos_right _ hε)
    · obtain ⟨c, hc⟩ := hc
      refine ⟨c-b, fun z hz => ?_⟩
      simp_rw [mul_assoc, ← split, add_sub_cancel]
      exact hc.sym_max z hz
  refine (Band.of_sym hy).weaken .refl le_rfl ?_ le_rfl
  exact max_le le_rfl (le_max_right ..)

/-- Renew a low estimate to a whole band at given cap. -/
lemma Reg.renew (h : d.Reg x) (hc : d.Cap x f) (hb : d.Low n b f) :
    d.Band n x b f := /-impl-/ by
  -- Renew from size also for each jet through n.
  have hjet (v : List ι) (hv : v.length ≤ n) : d.Band 0 x b (pds v f) :=
    h.renew_bd (hc.pds v) (hb.jet v hv)
  -- Thus the first n derivatives are free.
  refine Band.intro hc.uc fun w => ?_
  let u := w.take (w.length - n)
  let v := w.drop (w.length - n)
  have hu : u.length = w.length - n := by simp [u]
  have hv : v.length ≤ n := by simp only [v, List.length_drop]; omega
  have happ : u ++ v = w := List.take_append_drop ..
  simpa only [← pds_append, happ, hu, Nat.sub_zero] using (hjet v hv).jet u

lemma Reg.null (h : d.Reg x) (hc : d.Cap x f) (hb : ∀ b, d.Bd b f) :
    d.Null f := /-impl-/
  (null_iff_band 0 x).mpr fun b => h.renew_bd hc (hb b)

lemma Reg.null_of_eq (h : d.Reg x) (hc : d.Cap x f)
    (he : ∀ y : ℋ E, d.has y → Ev (f y = 0)) :
    d.Null f := /-impl-/
  h.null hc fun _ y hy => Gauge.Dom.zero.congr ((he y hy).mono fun e => e.symm)

set_option linter.unusedSectionVars false in -- Keep existing finite-axes API. -- internal
lemma Null.sym (h : d.Null f) (p : ℋ E) (hp : d.has p) (r c : ℝ) :
    K.g.Sym ⊤ f p (fun _ => K.val ^ r) (d.w p * K.val ^ c) := /-impl-/
  sym_iff_jet.mpr ⟨h.uc, fun w _ => (h _ _).jet w le_rfl⟩ p hp

lemma Null.bare_sym (h : d.bare.Null f) (p : ℋ E) (hp : d.has p) (r c : ℝ) :
    K.g.Sym ⊤ f p (fun _ => K.val ^ r) (K.val ^ c) := /-impl-/ by
  simpa only [bare, weigh, one_mul] using h.sym p hp r c

/-! ## Propagation along segments -/

/-- Propagate a symbol along a segment given the top-order bound. -/
lemma Low.sym_move {p q : ℋ E} {r : ℝ} {s : ℋ ℝ}
    (h : d.Low n b f) (hq : K.Bd (-r) (q - p))
    (hseg : ∀ y : ℋ E, Ev (y ∈ segment ℝ p q) →
      d.has y ∧ K.g.Dom (d.w y * K.val ^ b) (s * K.val ^ (n * r)))
    (hp : K.g.Sym n f p (fun _ => K.val ^ r) s) :
    K.g.Sym n f q (fun _ => K.val ^ r) s := /-impl-/ by
  let := Fintype.ofFinite ι
  have hv : K.g.Box (fun _ => K.val ^ r) (q-p) 1 := by
    refine (Gauge.Box.iso (Ev.all (Real.rpow_pos_of_pos K.pos r).ne')).mpr ?_
    exact hq.dom.congr_right (by evt []; rw [Real.rpow_neg K.pos.le, mul_one])
  have hout : K.g.Sym n f (p + (q-p)) (fun _ => K.val ^ r) s := by
    refine hp.move hv fun t ht => ?_
    obtain ⟨hy, hs⟩ := hseg (p + t • (q-p)) (by
      evt [ht]
      rw [segment_eq_image']
      exact ⟨t, ht, rfl⟩)
    exact top h hy hs
  simpa only [add_sub_cancel] using hout

lemma Low.sym_move_all {p q : ℋ E} {r : ℝ}
    (h : (all K E).Low n b f) (hq : K.Bd (-r) (q - p))
    (hp : K.g.Sym n f p (fun _ => K.val ^ r) (K.val ^ (b - n * r))) :
    K.g.Sym n f q (fun _ => K.val ^ r) (K.val ^ (b - n * r)) := /-impl-/ by
  refine h.sym_move hq (fun _ _ => ⟨trivial, ?_⟩) hp
  simp_rw [all, one_mul, ← split, sub_add_cancel]
  exact .refl

/-- Propagate band estimate along segments at strictly finer scales,
given a cap bound on the segments (and suitable weights). No
regularity of views required. -/
lemma Band.extend {D out : View K E}
    (h : d.Band n x b f) (hc : D.Cap x f)
    (near : ∀ y : ℋ E, out.has y →
      ∃ (z : ℋ E) (r : ℝ), max x 0 < r ∧
        K.Bd (-r) (y - z) ∧ d.has z ∧ K.g.Dom (d.w z) (out.w y) ∧
        (∀ v : ℋ E, Ev (v ∈ segment ℝ z y) →
          D.has v ∧ K.g.Dom (D.w v) (out.w y))) :
    out.Band n x b f := /-impl-/ by
  refine Band.intro ?_ (fun w y hy => ?_)
  · intro y hy
    obtain ⟨_, _, _, _, _, _, hs⟩ := near y hy
    exact hc.uc y (hs y (Ev.all (right_mem_segment ..))).1
  let a := b + ((w.length - n : ℕ) : ℝ) * max x 0
  have h' : d.Band 0 x a (StableAttractors.pds w f) :=
    Band.pds_free w (by simpa using h.trade w.length)
  obtain ⟨z, r, hr, hq, hz, hw, hs⟩ := near y hy
  obtain ⟨c, hc⟩ := hc.pds w
  -- Find m high enough that even the bound coming from
  -- the (perhaps very costly) cap meets our price at slope r.
  obtain ⟨m, hm⟩ := exists_nat_gt ((c-a)/(r-max x 0))
  have hm' : D.Low m (a + m * r) (StableAttractors.pds w f) := by
    refine (hc m).grow ?_
    rw [Nat.sub_zero]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hr)).mp hm]
  have hp := (h'.floor.widen hr.le).sym ((le_max_right ..).trans hr.le) z hz
  have hp' := hp.mono (hw.mul_right _)
  refine (hm'.sym_move hq ?_ (hp'.lower le_top)).val
  intro v hv
  obtain ⟨h1, h2⟩ := hs v hv
  refine ⟨h1, ?_⟩
  simp_rw [split, mul_assoc]
  exact h2.mul_right _

lemma Null.extend {D out : View K E}
    (h : d.Null f) (hc : D.Cap x f)
    (near : ∀ y : ℋ E, out.has y →
      ∃ (z : ℋ E) (r : ℝ), max x 0 < r ∧
        K.Bd (-r) (y - z) ∧ d.has z ∧ K.g.Dom (d.w z) (out.w y) ∧
        (∀ v : ℋ E, Ev (v ∈ segment ℝ z y) →
          D.has v ∧ K.g.Dom (D.w v) (out.w y))) :
    out.Null f := /-impl-/
  (null_iff_band 0 x).mpr fun _ => h.band.extend hc near

/-! ## More regular views -/

variable {k : ℕ} {q : View K (X (k+1))}

-- begin internal

private lemma shift_le {y z : ℋ (X (k+1))} {r : ℝ} (hr : max x 0 < r)
    (hzy : K.Bd (-r) (z-y)) {γ : ℋ ℝ} (hg : K.Bd 0 γ) :
    Ev (γ * z 0 ≤ 1 + γ * y 0) := by
  have hr0 := (le_max_right ..).trans_lt hr
  have hz : K.Bd (-r) (z 0 - y 0) :=
    hzy.mono_left (Ev.all (norm_le_pi_norm (z-y) 0))
  have hb : K.Bd (-r) (γ * (z 0 - y 0)) := by simpa using hg.mul hz
  evt [hb 0 (neg_neg_of_pos hr0)] with h
  rw [Real.rpow_zero, mul_sub] at h
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans h)

-- end internal

lemma Reg.past (h : q.Reg x) : q.past.Reg x := /-impl-/ by
  refine h.shrink (fun _ h => h.1) fun y z r hr hzy hy hz hw =>
    ⟨⟨hz, hy.2.of_le_add (b := 1) ?_⟩, hw⟩
  simpa only [one_mul, add_comm (1 : ℝ)] using shift_le hr hzy (K.const_bd (1 : ℝ))

lemma Reg.growth (h : q.Reg x) {γ : ℋ ℝ} (hg : K.Bd 0 γ) :
    (q.growth γ).Reg x := /-impl-/ by
  refine h.shrink (fun _ h => h) fun y z r hr hzy _ hz _ => ⟨hz, ?_⟩
  change K.g.Dom (Real.exp (γ * z 0)) (Real.exp (γ * y 0))
  refine Gauge.Dom.of_const (C := Real.exp 1) ?_
  evt [shift_le hr hzy hg] with he
  rw [abs_of_pos (Real.exp_pos _), Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, Real.exp_le_exp]
  exact he

lemma Reg.growth_const (h : q.Reg x) (γ : ℝ) : (q.growth γ).Reg x := /-impl-/
  h.growth (K.const_bd γ)

end

variable {K : Scale} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : View K E} {c : ℝ}

/-! ## Localization

Regular views remain regular when restricted at a point to a power
neighborhood (raise slope as necessary). In particular, if a capped
field vanishes in powers on such a neighborhood, so do all its jets.
-/

lemma Reg.restrict_bd (h : d.Reg c) (x : ℋ E) (a : ℝ) :
    (d.restrict (fun y => K.Bd (-a) (y-x))).Reg (max c a) := /-impl-/ by
  refine (h.mono (le_max_left ..)).shrink (fun _ h => h.1)
    fun y z r hr hzy hy hz hw => ⟨⟨hz, ?_⟩, hw⟩
  have ha : a ≤ r := (max_le_iff.mp (max_le_iff.mp hr.le).1).2
  exact ((hzy.mono (neg_le_neg ha)).add hy.2).congr (Ev.all (sub_add_sub_cancel ..))

variable {ι F : Type} [Axes E ι] [Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (E → F)}

lemma Reg.local_null (h : d.Reg c) (a : ℝ) (hc : d.bare.Cap c f) (x : ℋ E)
    (hb : ∀ y : ℋ E, d.has y → K.Bd (-a) (y-x) → K.Negl (f y)) :
    (d.restrict (fun y => K.Bd (-a) (y-x))).bare.Null f := /-impl-/
  (h.restrict_bd x a).bare.null
    (hc.weaken restrict_sub.bare (max_le_max (le_max_left ..) le_rfl))
    (fun b => bd_bare.mpr fun y hy => hb y hy.1 hy.2 b)

lemma Reg.local_negl (h : d.Reg c) (a : ℝ) (hc : d.bare.Cap c f)
    {x : ℋ E} (hx : d.has x)
    (hb : ∀ y : ℋ E, d.has y → K.Bd (-a) (y-x) → K.Negl (f y)) (w : List ι) :
    K.Negl (pds w f x) := /-impl-/
  fun b => bd_bare.mp (((h.local_null a hc x hb).pds w).bd b)
    x ⟨hx, by simp only [sub_self]; exact .zero⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
