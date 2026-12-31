module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Leaf

/-!
# Reading at late seams

Intrinsic slots, Hb3.3. Proofs of TransferAPI and GaugeAPI.

* Detect peeling and compare labels at late seams.
* For matching addresses we also need persistence of matching,
  using the tail characterization. This works in families and
  with a locality condition.
* Compare screens (for Hb6.4).
* The reading method is stable through a family of
  coordinate changes from identity. Use the seam-to-seam map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
open scoped Snappy

section

open Bichar hiding Phase

variable {ι : Type} {l : Filter ι}
variable {c c' : Cell} {p p' : ℝ} {g g' : Met} {s : End} {a b : Address}

/-- A subsequence of seams agreeing with the seams for period p'. -/
structure Rhythm (p p' : ℝ) (r : ℤ → ℤ) : Prop where
  time (j : ℤ) : (r j : ℝ)*p = j*p'
  tends (s : End) : Tendsto r s.towards s.towards

lemma Rhythm.self (p : ℝ) : Rhythm p p id :=
  ⟨fun _ => rfl, fun _ => tendsto_id⟩

lemma Rhythm.multiple {k : ℕ} (hk : 0 < k) (he : p' = (k:ℝ)*p) :
    Rhythm p p' (fun j => j*k) := by
  have h : 0 < (k:ℤ) := by exact_mod_cast hk
  exact ⟨fun j => by rw [he, Int.cast_mul, Int.cast_natCast, mul_assoc],
    fun
    | .stable => tendsto_id.atTop_mul_const' h
    | .unstable => tendsto_id.atBot_mul_const' h⟩

variable {r : ℤ → ℤ}

/-! ## Peeling is detectable at first order -/

namespace Address.Stays

lemma tone (ha : a.Stays c p g s) (hc : c.Pinned p g) :
    ∃ v, Tendsto (fun j : ℤ => taut (c.dir 0) ((j*p) • (a.samples c p g s j - c.dir 0)))
        s.towards (𝓝 v) ∧
      (a.Valid c p g s ↔ v ≠ 0) ∧ (v ≠ 0 → v = p * c.pitch 0) := by
  have d {u}
      (t : Tendsto (fun j : ℤ => (j:ℝ) • (a.samples c p g s j - c.dir 0)) s.towards (𝓝 u)) :
      Tendsto (fun j : ℤ => taut (c.dir 0) ((j*p) • (a.samples c p g s j - c.dir 0)))
        s.towards (𝓝 (p * tautB (c.dir 0) u)) := by
    refine (((tautB (c.dir 0)).continuous.tendsto u).comp t |>.const_mul p).congr fun j => ?_
    rw [taut_eq, mul_comm (j:ℝ), ← smul_smul, map_smul]
    rfl
  by_cases h : a.Valid c p g s
  · have hv := mul_pos hc.valid.pos (hc.valid.pitch_pos hc.valid.zero_lt.le)
    exact ⟨_, d ((ha.cruise hc).tangent (h.scalar hc)), iff_of_true h hv.ne', fun _ => rfl⟩
  have hz : signed s a.x.2.1 = 0 :=
    ha.sign.eq_or_lt.resolve_right (fun hh => h ⟨ha.good, hh⟩) |>.symm
  have t := d ((ha.tails hc).central (by rw [← signed_signed s a.x.2.1, hz, signed_zero]))
  rw [map_zero, mul_zero] at t
  exact ⟨_, t, iff_of_false h (· rfl), fun h => (h rfl).elim⟩

lemma peel_iff (ha : a.Stays c p g s) (hb : b.Stays c' p' g' s)
    (hc : c.Pinned p g) (hc' : c'.Pinned p' g')
    (he : c.dir 0 = c'.dir 0) (hr : Rhythm p p' r)
    (hs : ∀ᶠ j in s.towards, a.samples c p g s (r j) = b.samples c' p' g' s j) :
    (a.Valid c p g s ↔ b.Valid c' p' g' s) ∧
      (a.Valid c p g s → p' * c'.pitch 0 = p * c.pitch 0) := by
  obtain ⟨u, tu, au, vu⟩ := ha.tone hc
  obtain ⟨v, tv, bv, vv⟩ := hb.tone hc'
  obtain rfl : u = v :=
    tendsto_nhds_unique_of_eventuallyEq (tu.comp (hr.tends s)) tv (hs.mono fun _ h => by
      rw [Function.comp_apply, hr.time, h, he])
  rw [au, bv]
  exact ⟨Iff.rfl, fun hu => (vv hu).symm.trans (vu hu)⟩

end Address.Stays

/-! ## Label at second order

Measure a scalar using any smooth instrument zero at the bridge.
If its center expansion begins d a + q a² and d ≠ 0, the label
can also be read from the measurements at late seams, with an
explicit offset independent of ray or side. The transverse part
doesn't affect the expansion.
-/

structure Instrument (c : Cell) (u : Bichar.Phase → ℝ) (d q : ℝ) : Prop where
  cd : ContDiffAt ℝ 2 u (c.dir 0)
  center : ∃ Q : ℝ → ℝ, Tendsto Q (𝓝 0) (𝓝 q) ∧
    ∀ᶠ a in 𝓝 0, u (c.dir (axis a)) = a*(d + a*Q a)

def Cell.scale (c : Cell) (y : Bichar.Phase) :=
  c.win.z (c.cut.chart y) - c.win.z (c.cut.chart (c.dir 0))

lemma Cell.Valid.instrument (hc : c.Valid p g) :
    ∃ d > 0, Instrument c c.scale d 0 := by
  obtain ⟨d, hd, ha⟩ := hc.chart.dynamics.affine
  refine ⟨d, hd, ?_, fun _ => 0, tendsto_const_nhds, ?_⟩
  · exact (c.win.z.contDiff.contDiffAt.comp _
      (Seam.sheet (c.valid_dir 0)).chart).sub contDiffAt_const
  · filter_upwards [continuous_abs.continuousAt.eventually
      (ge_mem_nhds (abs_zero.trans_lt hc.chart.pos))] with a h
    rw [Cell.scale, c.chart_dir, c.chart_dir]
    change c.win.z (c.chart.center a) - c.win.z (c.chart.center 0) = _
    rw [ha a h, mul_zero, add_zero, add_sub_cancel_left, mul_comm]

lemma div_one_variable {n : ℕ∞ω} (hn : n ≠ ω) {f : ℝ → ℝ}
    (d : ContDiffAt ℝ (n+1) f 0) (hz : f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ n g 0 ∧ ∀ᶠ a in 𝓝 0, f a = a * g a := by
  obtain ⟨b, db, _, he⟩ := Shrink.factor_real hn
    (d.comp ((0:ℝ), 0) (f := Prod.snd) contDiffAt_snd) (.of_forall fun _ => hz)
  exact ⟨_, db.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he⟩

lemma Cell.Valid.make_instrument (hc : c.Valid p g) {u : Bichar.Phase → ℝ}
    (d : ContDiffAt ℝ 2 u (c.dir 0)) (hz : u (c.dir 0) = 0) :
    ∃ s q, Instrument c u s q := by
  obtain ⟨b, db, be⟩ := div_one_variable (n := 1) (by decide)
    ((d.comp _ (hc.cd_core.of_le (by decide))).comp 0 (f := axisL) axisL.contDiff.contDiffAt) hz
  obtain ⟨Q, dQ, qe⟩ := div_one_variable (n := 0) (by decide)
    (db.sub (contDiffAt_const (c := b 0))) (sub_self _)
  refine ⟨b 0, _, d, Q, dQ.continuousAt.tendsto, ?_⟩
  filter_upwards [be, qe] with x hx hx'
  rw [← hx', add_sub_cancel]
  exact hx

lemma Journey.Cruise.excess {r : Journey} {i} (h : r.Cruise s i)
    {u : Bichar.Phase → ℝ} (d : ContDiffAt ℝ 2 u (r.c.dir 0)) :
    Tendsto (fun j : ℤ => (j:ℝ)^2 * (u (r.sample j) - u (r.c.dir (axis (r.long j)))))
      s.towards (𝓝 0) := by
  have hv : Tendsto (fun j : ℤ => (j:ℝ)^2 • (r.x j - axis (r.long j))) s.towards (𝓝 0) := by
    have t := (s.embed.continuous.tendsto _).comp
      ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (h.transverse 2))
    rw [show ((0, 0) : Wing) = 0 from rfl, map_zero] at t
    refine t.congr' ((s.eventually_later i).mono fun j hj => ?_)
    have e : s.embed (r.long j, 0) = axis (r.long j) := by rw [End.embed_apply, wing_zero]
    dsimp only
    rw [Function.comp_apply, ← e, ← h.wing hj, ← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext ?_ ?_)
    · exact (show (j:ℝ)^2 • (r.long j - r.long j) = 0 by simp).symm
    · rw [Prod.smul_snd, Prod.snd_sub, sub_zero]
  have f := (d.comp _ (h.pin.valid.cd_core.of_le (by decide))).of_le
    (show (1:ℕ∞ω) ≤ 2 by decide)
  have hy : Tendsto (fun j => axis (r.long j)) s.towards (𝓝 0) :=
    (axisL.continuous.tendsto 0).comp h.scalar.1
  have t := f.tendsCAt.tendsto_smul_sub hy h.zero hv
  rw [map_zero] at t
  exact t.congr' ((s.eventually_later i).mono fun j hj => by dsimp only; rw [(h.seat hj).eq]; rfl)

def correction (p R d q : ℝ) := p * (q / d + R * Real.log d)

lemma Instrument.measure {d q} {u : Bichar.Phase → ℝ} (hu : Instrument c u d q)
    (ha : a.Valid c p g s) (hc : c.Pinned p g) :
    let S j := u (a.samples c p g s j)
    let R := clockRes c.chart
    Tendsto S s.towards (𝓝 0) ∧
    Tendsto (fun j : ℤ => j*p * S j) s.towards (𝓝 (p*d)) ∧
    (d ≠ 0 →
      Tendsto (fun j : ℤ => j*p - p*d/S j + p*R * Real.log (S j)) s.towards
        (𝓝 (a.value c p s 0 + correction p R d q))) := by
  intro S R
  let r := a.trip c p g s
  have h : r.Cruise s a.i := ha.stays.cruise hc
  let x := r.long
  have t : Tendsto x s.towards (𝓝 0) := h.scalar.1
  have tx : Tendsto (fun j : ℤ => (j:ℝ)*x j) s.towards (𝓝 1) := ha.scalar hc
  let Q j := (S j - x j*d) / x j^2
  have ne := tx.eventually_ne one_ne_zero
  have tq : Tendsto Q s.towards (𝓝 q) := by
    obtain ⟨P, tP, e⟩ := hu.center
    have v := (tP.comp t).add ((h.excess hu.cd).div (tx.pow 2) (by simp))
    rw [zero_div, add_zero] at v
    refine v.congr' ?_
    filter_upwards [t.eventually e, ne] with j hj hn
    change P (x j) + ((j:ℝ)^2 * (S j - u (c.dir (axis (x j))))) / ((j:ℝ)*x j)^2 = _
    unfold Q
    rw [hj]
    obtain ⟨_, _⟩ := mul_ne_zero_iff.mp hn
    field_simp
    ring
  let D j := d + x j * Q j
  have td : Tendsto D s.towards (𝓝 d) := by
    simpa using (t.mul tq).const_add d
  have e : ∀ᶠ j in s.towards, S j = x j * D j := ne.mono fun j hn => by
    have := right_ne_zero_of_mul hn
    unfold D Q; field_simp; ring
  refine ⟨by simpa using (t.mul td).congr' (show _ =ᶠ[_] S from EventuallyEq.symm e), ?_, fun hd => ?_⟩
  · have w := (tx.mul td).const_mul p
    rw [one_mul] at w
    refine w.congr' ?_
    filter_upwards [e] with j hj
    rw [hj]; ring
  · have w := (((ha.asymptote hc).const_mul p).add
      (((tq.div td hd).add ((td.log hd).const_mul R)).const_mul p))
    rw [mul_div_cancel₀ _ hc.valid.pos.ne'] at w
    refine w.congr' ?_
    filter_upwards [e, ne, td.eventually_ne hd] with j hj hn hD
    have hX := right_ne_zero_of_mul hn
    change p * (j - 1 / x j + R * Real.log (x j)) +
      p * (Q j / D j + R * Real.log (D j)) = _
    rw [hj, Real.log_mul hX hD]
    field_simp
    unfold D
    ring

lemma Instrument.compare {u u' : Bichar.Phase → ℝ} {d q d' q' : ℝ}
    (h : Instrument c u d q) (h' : Instrument c' u' d' q') (hd' : d' ≠ 0)
    (hc : c.Pinned p g) (hc' : c'.Pinned p' g')
    (hr : Rhythm p p' r) (ha : a.Valid c p g s) (hb : b.Valid c' p' g' s)
    (he : ∀ᶠ j in s.towards,
      u (a.samples c p g s (r j)) = u' (b.samples c' p' g' s j)) :
    p*d = p'*d' ∧ p*clockRes c.chart = p'*clockRes c'.chart ∧
      b.value c' p' s 0 = a.value c p s 0 +
        (correction p (clockRes c.chart) d q - correction p' (clockRes c'.chart) d' q') := by
  obtain ⟨_, t, hu⟩ := h.measure ha hc
  obtain ⟨v, t', hu'⟩ := h'.measure hb hc'
  have e : p*d = p'*d' :=
    tendsto_nhds_unique_of_eventuallyEq (t.comp (hr.tends s)) t'
      (he.mono fun j hj => by dsimp; rw [hr.time, hj])
  have ne := mul_ne_zero hc'.valid.pos.ne' hd'
  specialize hu (right_ne_zero_of_mul (e.symm ▸ ne))
  specialize hu' hd'
  have tl := Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨v, (t'.eventually_ne ne).mono fun _ hx => right_ne_zero_of_mul hx⟩)
  have er : p*clockRes c.chart = p'*clockRes c'.chart := by
    rw [← sub_eq_zero]
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (((hu.comp (hr.tends s)).sub hu').div_atBot tl) ?_
    filter_upwards [he, tl.eventually (eventually_lt_atBot 0)] with j hj hne
    rw [eq_div_iff hne.ne]
    dsimp
    rw [hr.time, e, hj]; ring
  refine ⟨e, er, ?_⟩
  rw [← add_sub_assoc, eq_sub_iff_add_eq]
  exact (tendsto_nhds_unique_of_eventuallyEq (hu.comp (hr.tends s)) hu'
    (he.mono fun j hj => by dsimp; rw [hr.time, e, hj, er])).symm

lemma offset {H : Bichar.Phase → Bichar.Phase}
    (hc : c.Pinned p g) (hc' : c'.Pinned p' g') (hr : Rhythm p p' r)
    (dH : ContDiffAt ℝ 2 H (c.dir 0)) (he : H (c.dir 0) = c'.dir 0) :
    ∃ k : ℝ, ∀ {a b : Address} {s}, a.Valid c p g s → b.Valid c' p' g' s →
      (∀ᶠ j in s.towards, H (a.samples c p g s (r j)) = b.samples c' p' g' s j) →
      b.value c' p' s 0 = a.value c p s 0 + k := by
  obtain ⟨_, hd, h'⟩ := hc'.valid.instrument
  have d : ContDiffAt ℝ 2 (c'.scale ∘ H) (c.dir 0) :=
    (he.symm ▸ h'.cd).comp _ dH
  obtain ⟨_, _, h⟩ := hc.valid.make_instrument d
    (by rw [Function.comp_apply, he, Cell.scale, sub_self])
  exact ⟨_, fun ha hb eq =>
    (h.compare h' hd.ne' hc hc' hr ha hb (eq.mono fun _ hj => congrArg c'.scale hj)).2.2⟩

lemma no_offset
    (hc : c.Pinned p g) (hc' : c'.Pinned p g')
    (he : c.dir 0 = c'.dir 0) (hz : c.win.z = c'.win.z) (hf : c.face = c'.face)
    (ha : a.Valid c p g s) (hb : b.Valid c' p g' s)
    (eq : ∀ᶠ j in s.towards, a.samples c p g s j = b.samples c' p g' s j) :
    b.value c' p s 0 = a.value c p s 0 := by
  have hs : c.scale = c'.scale := by
    unfold Cell.scale Cell.cut; rw [hf, hz, he]
  obtain ⟨_, _, h⟩ := hc.valid.instrument
  obtain ⟨_, hd, h'⟩ := hc'.valid.instrument
  rw [hs] at h
  obtain ⟨ed, er, k⟩ := h.compare h' hd.ne' hc hc' (Rhythm.self _) ha hb
    (eq.mono fun _ hj => congrArg c'.scale hj)
  rw [k, mul_left_cancel₀ hc.valid.pos.ne' ed, mul_left_cancel₀ hc.valid.pos.ne' er,
    sub_self, add_zero]

/-! ## Recovering a representation from deep seams -/

namespace Journey

structure Arrives (s : End) (l : Filter ι) (R : ι → Journey) (r : Journey) : Prop where
  landing : Landing l R s (r.c.dir 0)
  lands : ∀ᶠ j in s.towards, Land l R j (r.sample j)

variable {R : ι → Journey}

lemma Fleet.arrives {t : Journey} {i} (h : Fleet l R t s i) : Arrives s l R t :=
  ⟨h.landing, (s.eventually_later i).mono fun _ => h.land⟩

lemma Arrives.pull {S : ι → Journey} {t t' : Journey} (h : Arrives s l S t)
    (hr : Tendsto r s.towards s.towards)
    (he : t.c.dir 0 = t'.c.dir 0)
    (hs : ∀ᶠ j in s.towards, t.sample (r j) = t'.sample j)
    (hv : ∀ᶠ z in l ×ˢ s.towards,
      Lives (R z.1).g (R z.1).t (R z.1).y (z.2 * (R z.1).p) ∧
      (R z.1).sample z.2 = (S z.1).sample (r z.2)) :
    Arrives s l R t' := by
  refine ⟨⟨hv.mono fun _ => And.left, ?_⟩, ?_⟩
  · rw [← he]
    exact (h.landing.sample.comp (tendsto_id.prodMap hr)).congr'
      (hv.mono fun _ hz => hz.2.symm)
  · filter_upwards [hr.eventually h.lands, hs, ((tendsto_snd.prodMk tendsto_fst).eventually hv).curry]
      with j hj he hu
    rw [← he]
    exact ⟨hu.mono (fun _ => And.left), hj.sample.congr' (hu.mono fun _ hz => hz.2.symm)⟩

lemma Arrives.refit (h : Arrives s l R (a.trip c p g s)) (ha : a.Stays c p g s)
    (hc : c.Pinned p g) (hp : ∀ᶠ z in l, (R z).c.Pinned (R z).p (R z).g)
    (tc : TendsBox 1 l (fun z => (R z).c) c)
    (tt : Tendsto (fun z => (R z).t) l (𝓝 a.x.1)) :
    let B z := (R z).ticket s a.i
    Tendsto B l (𝓝 a) ∧
    ∀ᶠ z in l, (B z).Stays (R z).c (R z).p (R z).g s ∧
      (B z).direction (R z).c (R z).p (R z).g s = normed (R z).y ∧
      (a.Valid c p g s → (B z).Valid (R z).c (R z).p (R z).g s) := by
  obtain ⟨_, hj, l⟩ := ((s.eventually_later a.i).and h.lands).exists
  obtain ⟨t, e⟩ := ha.of_fleet ((ha.cruise hc).fleet hp tc h.landing hj l)
  exact ⟨t tt, e⟩

end Journey

/-! ## Protected half rays -/

lemma signed_sub_nonneg (s) (x y) :
    0 ≤ signed s (x-y) ↔ signed s y ≤ signed s x := by
  cases s <;> simp [signed]

lemma signed_mul (s) (x y) : signed s (x*y) = signed s x * y := by
  cases s <;> simp [signed]

lemma End.farther (s) (t) (hp : 0 < p) :
    ∀ᶠ j in s.towards, signed s t ≤ signed s (((j:ℤ):ℝ)*p) := by
  simp only [signed_mul]
  exact (s.tendsto_signed.atTop_mul_const hp).eventually (eventually_ge_atTop _)

lemma signed_between {x y z} (h : signed s x ≤ signed s y) (k : signed s y ≤ signed s z) :
    y ∈ uIcc x z := by
  cases s
  · exact mem_uIcc_of_le h k
  · rw [uIcc_comm]; exact mem_uIcc_of_le (neg_le_neg_iff.mp k) (neg_le_neg_iff.mp h)

def Echo.Returns (U : Set (V 4)) (p : ℝ) :=
  ∀ z, z ∈ U ↔ z + tx p 0 ∈ U

variable {U W : Set (V 4)}

lemma Echo.through (hp : Function.Periodic g (tx p 0)) (hw : Echo.Returns W p)
    (j : ℤ) (t : ℝ) (y : Bichar.Phase) (t' : ℝ) :
    Through g W (t + j*p) y (t' + j*p) ↔ Through g W t y t' := by
  have hv : Function.Periodic (· ∈ W) (tx p 0) := fun z => propext (hw z).symm
  rw [← through_shift _ (U := W), Echo.periods hp]
  have he : tx (j*p) (0 : V 3) = j • tx p 0 := by
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul p (0 : V 3) j
  rw [he]
  exact fun z => iff_of_eq (hv.zsmul j z).symm

def Echo.germs (g g' : Met) := {z | g =ᶠ[𝓝 z] g'}

lemma Echo.germs_returns (h : Function.Periodic g (tx p 0))
    (h' : Function.Periodic g' (tx p 0)) : Echo.Returns (Echo.germs g g') p := by
  intro z
  rw [Echo.germs, mem_ofPred, mem_ofPred, ← map_add_right_nhds]
  simp only [EventuallyEq, eventually_map, h _, h' _]

namespace Address

lemma protect (hp : 0 < p) {i}
    (hs : ∀ j, s.later i j →
      Lives g a.x.1 (a.direction c p g s) (j*p) ∧
      Through g W (j*p) (a.samples c p g s j) (((j+1:ℤ):ℝ)*p))
    (hi : Through g W a.x.1 (a.direction c p g s) (i*p)) :
    a.half c p g s W := by
  intro t ht
  obtain ⟨k, hk, hk'⟩ := ((s.eventually_later i).and (s.farther t hp)).exists
  let P (j : ℤ) := Through g W a.x.1 (a.direction c p g s) (j*p)
  suffices hh : P k from hh.sub (signed_between ((signed_sub_nonneg ..).mp ht) hk')
  refine propagate (P := P) hi ?_ k right_mem_uIcc

  intro j hj hj'
  obtain ⟨lj, strip⟩ := hs j ((End.between hk).mp hj).1
  constructor
  · exact fun h => h.p_iff.mp strip
  · intro h
    have rev := strip.p_rev
    rw [samples, lj.p_comp h.lives] at rev
    exact h.p_iff.mp rev

def Strip (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (i : ℤ) (W : Set (V 4)) :=
  ∀ j, s.later i j →
    Lives g a.x.1 (a.direction c p g s) (j*p) ∧
    Through g W (j*p) (a.samples c p g s j) (((j+1:ℤ):ℝ)*p)

lemma strip_near (hc : c.Pinned p g) (ha : a.Stays c p g s)
    (ho : IsOpen U) (hu : Through g U 0 (c.dir 0) p) :
    ∀ᶠ i in s.towards, ∀ᶠ b in 𝓝 a, b.Stays c p g s →
      ∀ W, U ⊆ W → Echo.Returns W p → b.Strip c p g s i W := by
  let L := 𝓝[{b | Stays b c p g s}] a
  have stays : ∀ᶠ b in L, b.Stays c p g s := self_mem_nhdsWithin
  have h := (ha.fleet hc (C := fun _ => c) (G := fun _ => g) (A := id)
    (stays.mono fun _ t => ⟨hc, t⟩) (hc.valid.tendsBox.of_le (by decide))
    (tendsto_id.mono_left nhdsWithin_le_nhds)).landing
  have e : ∀ᶠ v in L ×ˢ s.towards, Through g U 0 (v.1.samples c p g s v.2) p :=
    (tendsto_const_nhds.prodMk_nhds (h.sample.prodMk_nhds tendsto_const_nhds)).eventually
      (hu.eventually ho)
  filter_upwards [End.eventually_pair (h.lives.and e)] with i hi
  filter_upwards [eventually_nhdsWithin_iff.mp hi] with b hb st W hUW hw j hj
  obtain ⟨l, t⟩ := hb st j hj
  refine ⟨l, ?_⟩
  rw [seam_add]
  simpa only [zero_add] using (Echo.through hc.per hw j _ _ _).mpr (t.mono hUW)

lemma half_near (hc : c.Pinned p g) (ha : a.Stays c p g s)
    (ho : IsOpen U) (hp : Echo.Returns U p)
    (hu : Through g U 0 (c.dir 0) p) (hh : a.half c p g s U) :
    ∀ᶠ b in 𝓝 a, b.Stays c p g s → b.half c p g s U := by
  obtain ⟨i, hi, st⟩ := ((s.farther a.x.1 hc.valid.pos).and (strip_near hc ha ho hu)).exists
  have e : ∀ᶠ b in 𝓝 a, Through g U b.x.1 (b.direction c p g s) (i*p) := by
    rw [eventually_iff]
    exact (continuousAt_fst.tendsto.prodMk_nhds
      ((ha.good.cd_direction hc.valid).continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
      ).eventually ((hh _ ((signed_sub_nonneg ..).mpr hi)).eventually ho)
  filter_upwards [st, e] with b hb he h
  exact protect hc.valid.pos (hb h U Subset.rfl hp) he

lemma Strip.deep {i} (st : a.Strip c p g s i W)
    (ha : a.Stays c p g s) (hp : 0 < p) :
    let b := a.atTime (i*p)
    b.Stays c p g s ∧ b.half c p g s W ∧ b.direction c p g s = a.samples c p g s i := by
  intro b
  obtain ⟨li, ti⟩ := st i (s.later_self _)
  have l := ha.good.lives.p_iff.mp li
  have e : b.direction c p g s = a.samples c p g s i := (ha.good.lives.p_comp l).symm
  refine ⟨⟨⟨ha.good.bound, l⟩, ha.sign⟩, protect hp (i := i) ?_ ?_, e⟩
  · intro j hj
    obtain ⟨lj, tj⟩ := st j hj
    rw [samples, e]
    change Lives _ (i*p) _ _ ∧ Through _ _ _ (pRay _ (i*p) (pRay _ _ _ _) _) _
    rw [li.p_comp lj]; exact ⟨li.p_iff.mpr lj, tj⟩
  · rw [e]; exact ti.sub left_mem_uIcc

lemma Stays.half_self (ha : a.Stays c p g s) (hc : c.Pinned p g) :
    a.half c p g s (Echo.germs g g) := by
  intro t ht
  obtain ⟨k, hk, hk'⟩ := ((s.eventually_later a.i).and (s.farther t hc.valid.pos)).exists
  have hl := ((ha.cruise hc).seat hk).lives
  exact (through_univ.mpr (hl.sub (signed_between ((signed_sub_nonneg ..).mp ht) hk'))).mono
    (fun _ _ => .of_forall fun _ => rfl)

/-! ## Switching -/

/-- Prepared to switch from the first to second cell. -/
structure Source (a : Address) (s : End) (c : Cell) (p : ℝ) (g : Met)
    (c' : Cell) (p' : ℝ) (g' : Met) : Prop where
  pin : c.Pinned p g
  pin' : c'.Pinned p' g'
  eq : c.dir 0 = c'.dir 0
  left : a.Stays c p g s
  safe : a.half c p g s (Echo.germs g g')

structure Link (a b : Address) (s : End) (c : Cell) (p : ℝ) (g : Met)
    (c' : Cell) (p' : ℝ) (g' : Met) : Prop extends Source a s c p g c' p' g' where
  right : b.Stays c' p' g' s
  time : a.x.1 = b.x.1
  direction : a.direction c p g s = b.direction c' p' g' s

lemma Source.cross (h : a.Source s c p g c' p' g') (hr : Rhythm p p' r)
    {j : ℤ} (hj : signed s a.x.1 ≤ signed s (j*p')) :
    Lives g' a.x.1 (a.direction c p g s) (j*p') ∧
    pRay g' a.x.1 (a.direction c p g s) (j*p') = a.samples c p g s (r j) := by
  have t := h.safe _ ((signed_sub_nonneg ..).mpr hj)
  obtain ⟨t', eq⟩ := t.congr (g' := g') fun _ he => EventuallyEq.symm he
  rw [samples, hr.time]
  exact ⟨t'.lives, congrArg normed eq⟩

namespace Link

variable (h : a.Link b s c p g c' p' g')
include h

lemma sample (hr : Rhythm p p' r) :
    ∀ᶠ j in s.towards, a.samples c p g s (r j) = b.samples c' p' g' s j := by
  filter_upwards [s.farther a.x.1 h.pin'.valid.pos] with j hj
  rw [← (h.toSource.cross hr hj).2, h.time, h.direction]; rfl

lemma peel (hr : Rhythm p p' r) : a.Valid c p g s ↔ b.Valid c' p' g' s :=
  (h.left.peel_iff h.right h.pin h.pin' h.eq hr (h.sample hr)).1

lemma toMatch (hr : Rhythm p p' r) (ha : a.Valid c p g s) :
    a.Match b s c p g c' p' g' :=
  ⟨ha, (h.peel hr).mp ha, h.time, h.direction⟩

/-- The switch persists when varying the cells, provided the germ condition
is still met. No convergence assumption on the metrics themselves. -/
lemma persist (hr : Rhythm p p' r)
    {C C' : ι → Cell} {G G' : ι → Met} {A : ι → Address}
    (hs : ∀ᶠ z in l, (A z).Source s (C z) p (G z) (C' z) p' (G' z))
    (tc : TendsBox 1 l C c) (tc' : TendsBox 1 l C' c')
    (ta : Tendsto A l (𝓝 a)) :
    let B z := (C' z).decode p' (G' z) s b.i (A z).x.1 ((A z).direction (C z) p (G z) s)
    Tendsto B l (𝓝 b) ∧ ∀ᶠ z in l, (A z).Link (B z) s (C z) p (G z) (C' z) p' (G' z) := by
  let R z : Journey := ⟨C' z, p', G' z, (A z).x.1, (A z).direction (C z) p (G z) s⟩
  have tt := (continuous_x.fst.tendsto _).comp ta
  have arr : Journey.Arrives s l R (b.trip c' p' g' s) := by
    refine (h.left.fleet h.pin (hs.mono fun _ v => ⟨v.pin, v.left⟩) tc ta).arrives.pull
      (hr.tends s) h.eq (h.sample hr) ?_
    let M := signed s a.x.1 + 1
    have far := s.farther (signed s M) h.pin'.valid.pos
    simp only [signed_signed] at far
    have bd := ((continuous_signed s).continuousAt.tendsto.comp tt).eventually
      (ge_mem_nhds (lt_add_one _))
    filter_upwards [(hs.and bd).prod_mk far] with z ⟨⟨v, hv⟩, hj⟩ using v.cross hr (hv.trans hj)
  rw [h.time] at tt
  obtain ⟨tb, hb⟩ := arr.refit h.right h.pin' (hs.mono fun _ v => v.pin') tc' tt
  refine ⟨tb, ?_⟩
  filter_upwards [hs, hb] with z v hz
  exact ⟨v, hz.1, rfl, (hz.2.1.trans v.left.good.unit_dir).symm⟩

end Link

lemma Link.self (hc : c.Pinned p g) (ha : a.Stays c p g s) :
    a.Link a s c p g c p g :=
  ⟨⟨hc, hc, rfl, ha, ha.half_self hc⟩, ha, rfl, rfl⟩

lemma valid_retime (ha : a.Stays c p g s) {t} (hb : (a.atTime t).Stays c p g s) :
    (a.atTime t).Valid c p g s ↔ a.Valid c p g s :=
  ⟨fun h => ⟨ha.good, h.sign⟩, fun h => ⟨hb.good, h.sign⟩⟩

lemma tiny {c p g s} {a : Address} {U}
    (hc : Cell.Pinned c p g) (ha : a.Stays c p g s)
    (hu : Through g (interior U) 0 (c.dir 0) p) :
  ∀ᶠ j in s.towards, ∀ {ι : Type} {l : Filter ι}
    {G : ι → Met} {C : ι → Cell} {A : ι → Address},
    (∀ᶠ i in l, (C i).Pinned p (G i) ∧ (C i).dir 0 = c.dir 0 ∧ EqOn (G i) g U ∧
      (A i).Stays c p g s) → TendsBox 1 l C c → Tendsto A l (𝓝 a) →
    let t := ((j:ℤ):ℝ) * p
    let Y := fun i => (A i).samples c p g s j
    let B := fun i => (C i).decode p (G i) s a.i t (Y i)
    Tendsto B l (𝓝 (a.atTime t)) ∧
      ∀ᶠ i in l,
        let e := (A i).atTime t
        e.Stays c p g s ∧ e.half c p g s {z | g =ᶠ[𝓝 z] G i} ∧
        (B i).Stays (C i) p (G i) s ∧
        ((B i).Valid (C i) p (G i) s ↔ (A i).Valid c p g s) ∧
        (B i).direction (C i) p (G i) s = e.direction c p g s := by
  filter_upwards [strip_near hc ha isOpen_interior hu] with j st
  intro ι l G C A hv tc ta t Y B
  have sta : (a.atTime t).Stays c p g s :=
    ((st.self_of_nhds ha univ (subset_univ _) (by intro; simp)).deep ha hc.valid.pos).1
  let E i := (A i).atTime t
  have hs : ∀ᶠ i in l,
      (E i).Source s c p g (C i) p (G i) ∧ (E i).direction c p g s = Y i := by
    filter_upwards [hv, ta.eventually st] with i ⟨pc, ce, ge, ai⟩ st
    have sub : interior U ⊆ Echo.germs g (G i) := by
      intro x hx
      exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)).mono
        (fun _ hz => (ge hz).symm)
    obtain ⟨u, v, e⟩ := (st ai _ sub (Echo.germs_returns hc.per pc.per)).deep ai hc.valid.pos
    exact ⟨⟨hc, pc, ce.symm, u, v⟩, e⟩
  obtain ⟨ti, tx⟩ := tendsto_iff.mp ta
  have te : Tendsto E l (𝓝 (a.atTime t)) :=
    tendsto_iff.mpr ⟨ti, tendsto_const_nhds.prodMk_nhds tx.snd_nhds⟩
  obtain ⟨tb, hb⟩ := (Link.self hc sta).persist (Rhythm.self _) (C := fun _ => c)
    (G := fun _ => g) (hs.mono fun _ v => v.1) (hc.valid.tendsBox.of_le (by decide)) tc te
  refine ⟨tb.congr' (hs.mono fun _ v => by rw [v.2]; rfl), ?_⟩
  filter_upwards [hb, hs, hv] with i hi si vi
  rw [si.2] at hi
  exact ⟨hi.left, hi.safe, hi.right,
    (hi.peel (Rhythm.self _)).symm.trans (valid_retime vi.2.2.2 hi.left),
    hi.direction.symm⟩

end Address

lemma End.fill {k : ℤ} (hk : 0 < k) {P : ℤ → Prop}
    (h : ∀ i : ℤ, 0 ≤ i → ∀ᶠ j in s.towards, P (j*k+i)) :
    ∀ᶠ j in s.towards, P j := by
  obtain ⟨n, hn⟩ := eventually_towards.mp
    ((eventually_all_finite (finite_Ico 0 k)).mpr fun i hi => h i hi.1)
  filter_upwards [s.eventually_later (n*k)] with j hj
  have hq : s.later n (j/k) := by
    cases s
    · exact stable_later.mpr ((Int.le_ediv_iff_mul_le hk).mpr (stable_later.mp hj))
    · rw [unstable_later] at hj ⊢
      exact Int.ediv_le_of_le_mul hk hj
  convert hn _ hq (j%k) ⟨Int.emod_nonneg j hk.ne', Int.emod_lt_of_pos j hk⟩ using 1
  rw [add_comm, Int.emod_add_ediv_mul]

/-- Recognizing a slot at a stride. -/
lemma Cell.Pinned.catchup (hc : c.Pinned p g) {t : ℝ} {y : Bichar.Phase}
    {k : ℤ} (hk : 0 < k)
    (hl : ∀ᶠ j : ℤ in s.towards, Lives g t y (((j*k:ℤ):ℝ)*p))
    (ht : Tendsto (fun j : ℤ => pRay g t y (((j*k:ℤ):ℝ)*p)) s.towards (𝓝 (c.dir 0))) :
    ∃ b : Address, b.Stays c p g s ∧ b.x.1 = t ∧ b.direction c p g s = normed y := by
  let t' (m : ℤ) := (m:ℝ)*p
  let Y m := pRay g t y (t' m)
  have hv := hc.valid
  have arrive (i : ℤ) (hi : 0 ≤ i) :
      (∀ᶠ j in s.towards, Lives g t y (t' (j*k+i))) ∧
      Tendsto (fun j => Y (j*k+i)) s.towards (𝓝 (c.dir 0)) := by
    induction i, hi using Int.leInduction with
    | base =>
      simp only [add_zero]
      exact ⟨hl, ht⟩
    | succ i _ ih =>
      have l := hv.lives_dir (hv.outer hv.zero_lt.le)
      have tt := (tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
        (ih.2.prodMk_nhds (tendsto_const_nhds (x := p)))
      have hh : ∀ᶠ j in s.towards, Lives g t y (t' (j*k+(i+1))) := by
        filter_upwards [ih.1, tt.eventually l.eventually] with j hj h
        rw [← add_assoc]
        apply hj.p_iff.mp
        unfold t'
        rw [seam_add]
        simpa only [zero_add] using (Echo.lives hc.per (j*k+i) _ _ _).mpr h
      have f : pRay g 0 (c.dir 0) p = c.dir 0 := by
        rw [pRay, hv.fixed hc.zero, normed_eq (c.unit _)]
      have tt' := l.p_cd1.continuousAt.tendsto.comp tt
      have th : Tendsto (fun j => pRay g 0 (Y (j*k+i)) p)
          s.towards (𝓝 (pRay g 0 (c.dir 0) p)) :=
        tt'
      rw [f] at th
      refine ⟨hh, th.congr' ?_⟩
      filter_upwards [ih.1, hh] with j hj hj'
      rw [← Echo.pRay hc.per (j*k+i), zero_add]
      have e : t' (j*k+(i+1)) = p + t' (j*k+i) := by rw [← add_assoc]; exact seam_add ..
      simpa only [e, Y] using hj.p_comp hj'
  let R : Journey := ⟨c, p, g, t, y⟩
  have v : ∀ᶠ j in s.towards, R.visit j :=
    End.fill hk fun i hi => (arrive i hi).1.and
      ((arrive i hi).2.eventually (hv.isOpen_inside.eventually_mem (hv.inside_dir hv.zero_lt)))
  obtain ⟨i, hi⟩ := End.eventually_towards.mp v
  have w : R.Cruise s i := ⟨hc, hi⟩
  exact ⟨_, w.read.1, rfl, w.read.2⟩

open Address

lemma forward_match
    (hc : c.Pinned p g) (hc' : c'.Pinned p' g)
    (he : c.dir 0 = c'.dir 0) (hr : Rhythm p p' r) (ha : a.Valid c p g s) :
    ∃ b, a.Match b s c p g c' p' g := by
  have h := ha.stays.cruise hc
  have v := h.sample_limit.comp (hr.tends s)
  have t := (hr.tends s).eventually (s.eventually_later a.i)
  obtain ⟨b, hb, e, u⟩ := hc'.catchup (t := a.x.1) (y := a.direction c p g s) (s := s)
    one_pos (t.mono fun j hj => by rw [mul_one, ← hr.time]; exact (h.seat hj).lives)
    (by rw [← he]; exact v.congr fun j => by rw [mul_one, ← hr.time]; rfl)
  have l : a.Link b s c p g c' p' g :=
    ⟨⟨hc, hc', he, ha.stays, ha.stays.half_self hc⟩, hb, e.symm, (u.trans ha.good.unit_dir).symm⟩
  exact ⟨_, l.toMatch hr ha⟩

lemma reverse_match
    (hc : c.Pinned p g) (hc' : c'.Pinned p' g)
    (he : c.dir 0 = c'.dir 0) {k : ℤ} (hk : 0 < k) (hr : Rhythm p p' (· * k))
    (hb : b.Valid c' p' g s) :
    ∃ a : Address, a.Match b s c p g c' p' g := by
  have h := hb.stays.cruise hc'
  obtain ⟨a, ha, e, u⟩ := hc.catchup (s := s) hk
    ((s.eventually_later b.i).mono fun j hj => by rw [hr.time]; exact (h.seat hj).lives)
    (by rw [he]; exact h.sample_limit.congr fun j => by rw [hr.time]; rfl)
  have l : a.Link b s c p g c' p' g :=
    ⟨⟨hc, hc', he, ha, ha.half_self hc⟩, hb.stays, e, u.trans hb.good.unit_dir⟩
  exact ⟨_, l.toMatch hr ((l.peel hr).mpr hb)⟩

lemma Address.Match.toLink (hm : a.Match b s c p g c' p' g')
    (hc : c.Pinned p g) (hc' : c'.Pinned p' g')
    (he : c.dir 0 = c'.dir 0) (hh : a.half c p g s (Echo.germs g g')) :
    a.Link b s c p g c' p' g' :=
  ⟨⟨hc, hc', he, hm.left.stays, hh⟩, hm.right.stays, hm.time, hm.direction⟩

lemma pitch_scale
    (hc : c.Pinned p g) (hc' : c'.Pinned p' g)
    (he : c.dir 0 = c'.dir 0) (hr : Rhythm p p' r) :
    p' * c'.pitch 0 = p * c.pitch 0 := by
  obtain ⟨x, hx, hx'⟩ := exists_between hc.valid.chart.pos
  let a : Address := ⟨0, ((↑(0:ℤ):ℝ)*p, x, 0)⟩
  have hb : ‖(x, (0 : Side))‖ < c.win.r :=
    max_lt ((Real.norm_of_nonneg hx.le).trans_lt hx')
      (norm_zero.trans_lt (hx.trans hx'))
  have ht := hc.valid.lives_dir (hc.valid.outer
    ((End.stable.norm_embed _).trans_lt hb).le)
  have ha : a.Valid c p g .stable := ⟨⟨hb, by
    simp only [a, Int.cast_zero, zero_mul]; exact ht.sub left_mem_uIcc⟩, hx⟩
  obtain ⟨b, m⟩ := forward_match hc hc' he hr ha
  have l := m.toLink hc hc' he (ha.stays.half_self hc)
  exact (ha.stays.peel_iff l.right hc hc' he hr (l.sample hr)).2 ha

/-! ## Common transfer data -/

/-- Common hypotheses used both for transfer and privacy. -/
structure Pact (c : Cell) (p : ℝ) (g : Met) (c' : Cell) (p' : ℝ) (g' : Met)
    (r : ℤ → ℤ) (k : ℝ) : Prop where
  pin : c.Pinned p g
  pin' : c'.Pinned p' g'
  rhythm : Rhythm p p' r
  eq : c.dir 0 = c'.dir 0
  safe : Through g (Echo.germs g g') 0 (c.dir 0) p
  returns : Echo.Returns (Echo.germs g g') p
  label {s : End} {a b : Address} : a.Match b s c p g c' p' g' →
    a.half c p g s (Echo.germs g g') →
    b.value c' p' s 0 = a.value c p s 0 + k

namespace Pact

lemma multiple (hc : c.Pinned p g) (hc' : c'.Pinned p' g)
    (he : c.dir 0 = c'.dir 0) (hr : Rhythm p p' r) :
    ∃ k, Pact c p g c' p' g r k := by
  obtain ⟨k, e⟩ := offset hc hc' hr contDiffAt_id he
  exact ⟨_, hc, hc', hr, he,
    (through_univ.mpr (hc.valid.lives_dir (hc.valid.outer hc.valid.zero_lt.le))).mono
      (fun _ _ => .of_forall fun _ => rfl),
    Echo.germs_returns hc.per hc.per,
    fun m hh => e m.left m.right ((m.toLink hc hc' he hh).sample hr)⟩

lemma private_pact
    (hc : c.Pinned p g) (hc' : c'.Pinned p g')
    (he : c.dir 0 = c'.dir 0) (hz : c.win.z = c'.win.z) (hf : c.face = c'.face)
    (hu : Through g (Echo.germs g g') 0 (c.dir 0) p) :
    Pact c p g c' p g' id 0 :=
  ⟨hc, hc', Rhythm.self _, he, hu, Echo.germs_returns hc.per hc'.per, fun m hh =>
    (no_offset hc hc' he hz hf m.left m.right ((m.toLink hc hc' he hh).sample
      (Rhythm.self _))).trans (add_zero _).symm⟩

variable {k : ℝ} (h : Pact c p g c' p' g' r k)
include h

lemma agreement (hm : a.Match b s c p g c' p' g')
    (hh : a.half c p g s (Echo.germs g g')) :
    a.Agreement b s c p g c' p' g' k := by
  have near := hm.left.nearby h.pin.valid
  have ho : IsOpen (Echo.germs g g') :=
    isOpen_iff_mem_nhds.mpr fun _ hz => eventually_eventually_nhds.mpr hz
  have hs : ∀ᶠ e in 𝓝 a, e.Source s c p g c' p' g' := by
    filter_upwards [near, half_near h.pin hm.left.stays ho h.returns h.safe hh]
      with e ne he using ⟨h.pin, h.pin', h.eq, ne.stays, he ne.stays⟩
  obtain ⟨_, hv⟩ := (hm.toLink h.pin h.pin' h.eq hh).persist h.rhythm (A := id)
    hs (h.pin.valid.tendsBox.of_le (by decide)) (h.pin'.valid.tendsBox.of_le (by decide))
    tendsto_id
  have g0 : g =ᶠ[𝓝 (a.event c p g s)] g' :=
    (hh a.x.1 ((signed_sub_nonneg ..).mpr le_rfl)).start
  obtain ⟨v, u, w, d⟩ := align h.pin.valid h.pin'.valid h.pin.range h.pin'.range hm
    g0.eq_of_nhds ((near.and hv).mono fun _ ⟨ne, l⟩ =>
      ⟨_, by rfl, l.toMatch h.rhythm ne, h.label (l.toMatch h.rhythm ne) l.safe⟩)
  exact ⟨v, u, w, d _⟩

end Pact

/-! ## Relative spin

At a matching pair, compare the screen frames by first shifting them
to a deep seam. There the transition rotation has a canonical limit,
unaffected by the pair. And the effects of shifting, even if they have
no limit, are the same for every pair at the same label with the same
seam conventions.
-/

namespace Address

lemma common_limit {J : Type} {l : Filter J} [l.NeBot] {e f : ι → Spin.Pair}
    (coord : ι → Spin.Pair → ℂ)
    (hc : ∀ i z, coord i (Spin.rot (e i) z) = z)
    {E F : J → ι → Spin.Pair} {z : ℂ}
    (he : ∀ᶠ j in l, Common e (E j)) (hf : ∀ᶠ j in l, Common f (F j))
    (h : ∀ i, ∃ u, Tendsto u l (𝓝 z) ∧
      ∀ᶠ j in l, ‖u j‖ = 1 ∧ F j i = Spin.rot (E j i) (u j)) :
    Common e f := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, norm_one, fun i => isEmptyElim i⟩
  rename_i hι
  obtain ⟨a⟩ := hι
  choose u t r using h
  let q i := coord i (f i)
  have hz : ‖z‖ = 1 := tendsto_nhds_unique_of_eventuallyEq (t a).norm tendsto_const_nhds
    ((r a).mono fun _ => And.left)
  have fit : ∀ᶠ j in l, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ i,
      F j i = Spin.rot (E j i) (u i j) →
      q i = u i j * v ∧ f i = Spin.rot (e i) (q i) := by
    filter_upwards [he, hf] with j hj kj
    obtain ⟨x, hx, ex⟩ := hj
    obtain ⟨y, hy, ey⟩ := kj.symm
    refine ⟨x*y, by rw [norm_mul, hx, hy, one_mul], fun i hi => ?_⟩
    unfold q
    rw [ey, hi, ex, Spin.rot_rot, Spin.rot_rot, hc, mul_left_comm]
    exact ⟨rfl, rfl⟩
  have pos i : ‖q i‖ = 1 ∧ f i = Spin.rot (e i) (q i) := by
    obtain ⟨j, ⟨v, hv, h⟩, hu, r⟩ := (fit.and (r i)).exists
    exact ⟨by rw [(h i r).1, norm_mul, hu, hv, one_mul], (h i r).2⟩
  refine ⟨_, (pos a).1, fun i => ?_⟩
  have cross : q i * z = q a * z := by
    refine tendsto_nhds_unique_of_eventuallyEq ((t a).const_mul _) ((t i).const_mul _) ?_
    filter_upwards [fit, r i, r a] with j ⟨v, _, h⟩ hi ha
    rw [(h i hi.2).1, (h a ha.2).1]
    ac_rfl
  rw [← mul_right_cancel₀ (norm_ne_zero_iff.mp (hz ▸ one_ne_zero)) cross]
  exact (pos i).2

end Address

namespace Journey

def metric (r : Journey) (j : ℤ) := r.g (tx (j*r.p) (r.sample j).1)

def frame (r : Journey) (j : ℤ) := r.c.seamFrame r.g (j*r.p) (r.x j)

lemma Cruise.frames {r : Journey} {i} (h : r.Cruise s i) :
    Tendsto r.metric s.towards (𝓝 (r.g (tx 0 (r.c.dir 0).1))) ∧
    Tendsto r.frame s.towards (𝓝 (r.c.seamFrame r.g 0 0)) := by
  have pin := h.pin
  have v := pin.valid
  have hx := v.outer v.zero_lt.le
  have reg := (v.lives_dir hx).start.1
  have tg := reg.cd.continuousAt.tendsto.comp
    (((txCLE 3).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h.sample_limit.fst_nhds))
  have tm : Tendsto r.metric s.towards (𝓝 (r.g (tx 0 (r.c.dir 0).1))) :=
    tg.congr fun j => by rw [metric, ← zero_add ((j:ℝ)*_), Echo.metric pin.per]; rfl
  have tf := (Spin.contDiffAt_std (m := 0) reg.sliced (r.c.axis_ne 0)).continuousAt.tendsto.comp
    (tm.prodMk_nhds h.sample_limit.snd_nhds)
  have tu := (Spin.contDiff_cis (m := 0) |>.continuous.tendsto _).comp
    ((v.chart.reg.cd_gauge _ hx).continuousAt.tendsto.comp h.zero)
  refine ⟨tm, ((Spin.contDiff_rot (m := 0) |>.continuous.tendsto _).comp
    (tf.prodMk_nhds tu)).congr' ?_⟩
  filter_upwards [s.eventually_later i] with j hj
  simp only [Function.comp_apply, metric, (h.seat hj).eq]
  rfl

end Journey
namespace Address

def late (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (j : ℤ) :=
  (a.shift c p g s j).screen c p g s

lemma Valid.late (ha : a.Valid c p g s) (hc : c.Pinned p g) :
    let t := a.trip c p g s
    ∀ᶠ j in s.towards,
      Spin.Pos (t.metric j) (t.sample j).2 (t.frame j) ∧
      a.late c p g s j = Spin.moved g (j*p) (t.sample j) a.x.1 (t.frame j) := by
  intro t
  filter_upwards [s.eventually_later a.i] with j hj
  have h := (ha.travels hc hj).seat _ right_mem_uIcc
  have reg := h.lives.p_rev.start.1
  change Regular g (tx (j*p) (t.sample j).1) at reg
  rw [Journey.metric, h.eq, Journey.frame, h.x hc.loop]
  rw [h.eq] at reg
  exact ⟨c.frame_pos reg, rfl⟩

lemma Match.late (hm : a.Match b s c p g c' p' g')
    (hl : a.Link b s c p g c' p' g') (hr : Rhythm p p' r) :
    ∃ u, Tendsto u s.towards (𝓝 (Spin.ratio (g (tx 0 (c.dir 0).1))
        (c.seamFrame g 0 0) (c'.seamFrame g' 0 0))) ∧
      ∀ᶠ j in s.towards, ‖u j‖ = 1 ∧
        b.late c' p' g' s j = Spin.rot (a.late c p g s (r j)) (u j) := by
  let t := a.trip c p g s
  let v := b.trip c' p' g' s
  let u j := Spin.ratio (t.metric (r j)) (t.frame (r j)) (v.frame j)
  obtain ⟨t₁, t₂⟩ := (hl.left.cruise hl.pin).frames
  have t₃ := (hl.right.cruise hl.pin').frames.2
  have tr := hr.tends s
  have tu := ((Spin.contDiff_ratio (m := 0)).continuous.tendsto _).comp
    ((t₁.comp tr).prodMk_nhds ((t₂.comp tr).prodMk_nhds t₃))
  refine ⟨u, tu, ?_⟩
  filter_upwards [tr.eventually (hm.left.late hl.pin), hm.right.late hl.pin', hl.sample hr,
    tr.eventually (s.farther a.x.1 hl.pin.valid.pos)] with j ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ eq fj
  change t.sample (r j) = v.sample j at eq
  have h : Through g (Echo.germs g g') (r j * p) (t.sample (r j)) a.x.1 :=
    (hl.safe _ ((signed_sub_nonneg ..).mpr fj)).p_rev
  have v0 : g =ᶠ[𝓝 _] g' := h.start
  have me : t.metric (r j) = v.metric j := v0.eq_of_nhds.trans (by rw [eq, hr.time]; rfl)
  rw [← me, ← eq] at p₂
  refine ⟨p₁.norm_ratio p₂, ?_⟩
  rw [e₁, e₂, ← eq, ← hr.time, ← hm.time, ← Spin.moved_rot,
    Spin.moved_congr h (f := g') (fun _ hx => EventuallyEq.symm hx)]
  exact congrArg _ (p₁.rot_ratio p₂).symm

lemma common_late [CurvatureAPI] (hc : c.Pinned p g) (hs : c.Spins p g) {i d}
    (A : ι → Address)
    (h : ∀ x, (A x).Valid c p g s ∧ (A x).i = i ∧ (A x).value c p s 0 = d) :
    ∀ᶠ j in s.towards, Common (fun x => (A x).screen c p g s)
      (fun x => (A x).late c p g s j) := by
  filter_upwards [s.eventually_later i] with j hj
  cases isEmpty_or_nonempty ι
  · exact ⟨1, norm_one, fun x => isEmptyElim x⟩
  rename_i hι
  obtain ⟨x⟩ := hι
  have t y := (h y).1.travels hc (show s.later (A y).i j by rwa [(h y).2.1])
  refine (t x).rotation hc.loop hc.match_zero hc.range hs A (fun y => ?_) j right_mem_uIcc
  rw [(h x).2.1, (h x).2.2]
  exact ⟨(h y).2.1, t y, (h y).2.2⟩

end Address

lemma Pact.spin [CurvatureAPI] {k : ℝ} (h : Pact c p g c' p' g' r k)
    (hs : c.Spins p g) (hs' : c'.Spins p' g') (s) (i j : ℤ) (d : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ a b : Address, a.i = i → b.i = j → a.Match b s c p g c' p' g' →
        a.half c p g s (Echo.germs g g') → a.value c p s 0 = d →
        b.screen c' p' g' s = Spin.rot (a.screen c p g s) z := by
  let I := {x : Address × Address //
    x.1.Match x.2 s c p g c' p' g' ∧ x.1.half c p g s (Echo.germs g g') ∧
    x.1.i = i ∧ x.2.i = j ∧ x.1.value c p s 0 = d}
  let A (x : I) := x.1.1
  let B (x : I) := x.1.2
  have t := common_late h.pin hs A fun x => ⟨x.2.1.left, x.2.2.2.1, x.2.2.2.2.2⟩
  have t' := common_late h.pin' hs' B (d := d+k) fun x =>
    ⟨x.2.1.right, x.2.2.2.2.1, (h.label x.2.1 x.2.2.1).trans (by rw [x.2.2.2.2.2])⟩
  obtain ⟨z, hz, e⟩ := common_limit _
    (fun x w => x.2.1.left.good.screen_pos.ratio_rot w)
    ((h.rhythm.tends s).eventually t) t' (fun x =>
      x.2.1.late (x.2.1.toLink h.pin h.pin' h.eq x.2.2.1) h.rhythm)
  exact ⟨z, hz, fun a b ha hb m p d => e ⟨(a, b), m, p, ha, hb, d⟩⟩

theorem transferProvider [CurvatureAPI] : TransferAPI where
  transfer hc hc' he k hp := by
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => hc'.valid.pos.ne'
      (by rw [hp, h, Nat.cast_zero, zero_mul])
    have hr := Rhythm.multiple hk hp
    obtain ⟨_, h⟩ := Pact.multiple hc hc' he hr
    refine ⟨_, forward_match hc hc' he hr,
      reverse_match hc hc' he (by exact_mod_cast hk) hr,
      fun m => h.agreement m (m.left.stays.half_self hc),
      pitch_scale hc hc' he hr,
      fun hs hs' s i j d => ?_⟩
    obtain ⟨_, hz, e⟩ := h.spin hs hs' s i j d
    exact ⟨_, hz, fun a b ha hb m => e a b ha hb m (m.left.stays.half_self hc)⟩
  privacy hc hc' he hz hf hu :=
    let h := Pact.private_pact hc hc' he hz hf hu
    ⟨h.agreement, h.spin⟩
  half_near hc _ _ ha _ ho := half_near hc ha ho
  tiny := tiny

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.transferProvider

/-! ## Varying the bridge -/

section
open Bichar hiding Phase
open Address

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} {l : Filter ι} {C D : E → Cell} {G : E → Met} {x : E}
variable {p q : ℝ} {U : Set (V 4)} {e : Bichar.Phase} {s : End} {z : V 4} {k : ℕ}

structure Scene (p : ℝ) (C : E → Cell) (G : E → Met) (U : Set (V 4)) (x : E) : Prop where
  op : IsOpen U
  plot : ∀ z ∈ U, PlotAt 3 (⊥ : Filter Unit) (fun _ => G) G (x, z)
  cells : TendsCellAt 1 (⊥ : Filter Unit) (fun _ => C) C x
  loops : ∀ᶠ y in 𝓝 x, (C y).Loop p (G y)
  zero : (C x).chart.d = 0

lemma Reader.address_seam (b : Reader) c p g s z : (b.address c p g s z).i = b.i := rfl
namespace Scene

variable (h : Scene p C G U x)
include h
lemma pin : (C x).Pinned p (G x) :=
  ⟨h.loops.self_of_nhds.valid, h.zero, h.loops.self_of_nhds.per⟩

lemma inside : ∀ᶠ y in 𝓝 (x, (C x).dir 0), (C y.1).inside y.2 := by
  rw [nhds_prod_eq]
  have v := h.pin.valid
  exact (boxConvergence h.cells.box₀ v).inside (v.inside_dir v.zero_lt)

lemma dir : ContDiffAt ℝ 1 (fun y => (C y.1).dir y.2) (x, 0) :=
  ((cellVar h.cells).dir (h.pin.valid.outer h.pin.valid.zero_lt.le)).contDiffAt

lemma reader [CompleteSpace E] {b : Reader} (hb : b.Pass (C x) p (G x) s z)
    (hu : b.within (C x) p (G x) s U)
    {Y : ι → E} {Z : ι → V 4} (ty : Tendsto Y l (𝓝 x)) (tz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => b.address (C (Y i)) p (G (Y i)) s (Z i)) l
      (𝓝 (b.address (C x) p (G x) s z)) ∧
    ∀ᶠ i in l, b.Pass (C (Y i)) p (G (Y i)) s (Z i) := by
  have v := Reader.variation h.cells le_rfl h.pin.valid h.plot hb (by rwa [h.op.interior_eq])
  have t := ty.prodMk_nhds tz
  refine ⟨Address.tendsto_iff.mpr ⟨.of_forall fun i => ?_, ?_⟩, t.eventually v.pass₀⟩
  · exact (b.address_seam ..).trans (b.address_seam ..).symm
  · have w := v.x.contDiffAt.continuousAt.tendsto.comp t
    exact w

lemma variation (he : (C x).dir 0 = e)
    (hr : DifferentiableAt ℝ (fun y => ray (G y.1) 0 y.2 p) (x, e)) (v : E) :
    (C x).pitch 0 * fderiv ℝ (fun y => (C y).chart.d) x v =
      tautB e (fderiv ℝ (fun y => ray (G y) 0 e p) x v) :=
  variation_d (h.loops.mono fun _ => Cell.Loop.valid) h.zero he h.dir.differentiableAt_one
    (h.cells.chart.d h.pin.valid.chart.pos.le).contDiffAt.differentiableAt_one hr v

lemma flow [CompleteSpace E] {a b} (hu : Through (G x) U a e b) :
    ContDiffAt ℝ 2 (fun y : E × ℝ × Bichar.Phase × ℝ =>
      ray (G y.1) y.2.1 y.2.2.1 y.2.2.2) (x, a, e, b) ∧
    ∀ᶠ y in 𝓝 (x, a, e, b), Lives (G y.1) y.2.1 y.2.2.1 y.2.2.2 :=
  let w := hu.lives.tends_param (k := 2) (by decide) (by decide)
    (fun t ht => h.plot _ (hu.mem t ht))
  ⟨w.1.contDiffAt, w.2.2⟩

/-- First variation of any return, at the periodic ray. -/
lemma multiple_flow [CompleteSpace E] (hu : Through (G x) U 0 e p)
    (he : ray (G x) 0 e p = e) (hk : 0 < k) (v : E) :
    let R (q : ℝ) (y : E × Bichar.Phase) := ray (G y.1) 0 y.2 q
    let d q := tautB e (fderiv ℝ (fun y => R q (y, e)) x v)
    (∀ᶠ y in 𝓝 (x, e), Lives (G y.1) 0 y.2 (k*p)) ∧
    R (k*p) (x, e) = e ∧ DifferentiableAt ℝ (R (k*p)) (x, e) ∧
    d (k*p) = k * d p := by
  intro R d
  obtain ⟨df, lf⟩ := h.flow hu
  have insert : DifferentiableAt ℝ (fun y => (y.1, (0:ℝ), y.2, p)) (x, e) :=
    differentiableAt_fst.prodMk ((differentiableAt_const _).prodMk
      (differentiableAt_snd.prodMk (differentiableAt_const _)))
  have dr : DifferentiableAt ℝ (R p) (x, e) :=
    (df.differentiableAt (by decide)).comp (x, e) (f := fun y => (y.1, 0, y.2, p)) insert
  have lr := insert.continuousAt.eventually lf
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, one_mul, one_mul]
    exact ⟨lr, he, dr, rfl⟩
  | succ k _ ih =>
    obtain ⟨l₁, e₁, d₁, v₁⟩ := ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (↑k*p)]
    let q := (k:ℝ)*p
    let Q y := (y.1, R q y)
    have eQ : Q (x, e) = (x, e) := Prod.ext rfl e₁
    have dQ : DifferentiableAt ℝ Q (x, e) := differentiableAt_fst.prodMk d₁
    have t := dQ.continuousAt.tendsto
    rw [eQ] at t
    have w : ∀ᶠ y in 𝓝 (x, e),
        Lives (G y.1) 0 y.2 (p+q) ∧ R (p+q) y = R p (Q y) := by
      filter_upwards [continuousAt_fst.eventually h.loops, l₁, t.eventually lr]
        with y vp l₁ l₂
      have ll := (Echo.lives vp.per k _ _ _).mpr l₂
      have rr := Echo.ray vp.per k 0 (R q y) p
      rw [zero_add, Int.cast_natCast] at ll rr
      exact ⟨l₁.trans ll, (l₁.comp (l₁.trans ll)).symm.trans rr⟩
    have eq : R (p+q) =ᶠ[𝓝 (x, e)] R p ∘ Q := w.mono fun _ => And.right
    refine ⟨w.mono fun _ => And.left, eq.self_of_nhds.trans (by rwa [Function.comp_apply, eQ]),
      ((eQ.symm ▸ dr).comp _ dQ).congr_of_eventuallyEq eq, ?_⟩
    have j := differentiableAt_id (𝕜 := ℝ) (x := x) |>.prodMk (differentiableAt_const e)
    have dr' := variation_graph dr (d₁.comp (f := fun x => (x, e)) _ j) e₁ v
    have taut v := hu.lives.taut_ray v
    rw [he] at taut
    change ∀ v, tautB e (fderiv ℝ (fun y => R p (x, y)) e v) = tautB e v at taut
    have dstep : d (p+q) = d p + d q := by
      refine (congrArg (tautB e) ((DFunLike.congr_fun
        ((eq.comp_tendsto j.continuousAt.tendsto).fderiv_eq (𝕜 := ℝ)) v).trans dr')).trans ?_
      rw [map_add, taut]
      rfl
    rw [dstep, v₁]; ring

variable (h' : Scene q D G U x) (hk : 0 < k) (hq : q = (k:ℝ)*p)
  (he : (C x).dir 0 = (D x).dir 0)
include h' hk hq he

lemma variation_scale [CompleteSpace E] (hu : Through (G x) U 0 ((C x).dir 0) p) :
    fderiv ℝ (fun y => (D y).chart.d) x =
      (k : ℝ)^2 • fderiv ℝ (fun y => (C y).chart.d) x := by
  subst q
  have ps := pitch_scale h.pin h'.pin he (Rhythm.multiple hk rfl)
  rw [mul_comm (k:ℝ), mul_assoc] at ps
  have ps := mul_left_cancel₀ h.pin.valid.pos.ne' ps
  refine ContinuousLinearMap.ext fun v => ?_
  have f := h.pin.valid.fixed h.zero
  have d := (h.multiple_flow hu f (show 0 < 1 from one_pos) v).2.2.1
  rw [Nat.cast_one, one_mul] at d
  obtain ⟨d', dv⟩ := (h.multiple_flow hu f hk v).2.2
  have v' := h'.pin.valid
  dsimp only at dv
  apply mul_left_cancel₀ (v'.pitch_pos v'.zero_lt.le).ne'
  rw [smul_apply, smul_eq_mul,
    h'.variation he.symm d', dv, ← h.variation rfl d, ← ps]
  ring

lemma persist :
    ∀ᶠ y in 𝓝 x, (C y).chart.d = 0 →
      (D y).chart.d = 0 ∧ (C y).dir 0 = (D y).dir 0 ∧
        (D y).chart.exponent = k * (C y).chart.exponent := by
  subst q
  have t : Tendsto (fun y => (C y).dir 0) (𝓝 x) (𝓝 ((D x).dir 0)) := by
    rw [← he]
    have w := h.dir.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact w
  filter_upwards [h.loops, h'.loops, (tendsto_id.prodMk_nhds t).eventually h'.inside] with y v v' hy hz
  have b := (v.valid.pin_bridge hz).many v.per k hk
  obtain ⟨hz', eq⟩ := v'.valid.of_fixed_ray hy b.fixed
  rw [normed_eq ((C y).unit _)] at eq
  rw [eq] at b
  exact ⟨hz', eq, ((v'.valid.pin_bridge hz').exponent_sheet b).trans (exponent_pow ..)⟩

end Scene

lemma Reader.Pass.invert_near {b : Reader} {c : Cell} {g : Met}
    (hb : b.Pass c p g s z) {A : ι → Address}
    (ta : Tendsto A l (𝓝 (b.address c p g s z))) :
    ∀ᶠ i in l, ∀ {c' g' z'}, b.Pass c' p g' s z' →
      (A i).event c' p g' s = z' → A i = b.address c' p g' s z' := by
  obtain ⟨ti, tx⟩ := tendsto_iff.mp ta
  filter_upwards [ti, (tx.dist tendsto_const_nhds).eventually (ge_mem_nhds hb.near)]
    with i ti hi _ _ _ hb using hb.invert ti hi

lemma choose_often {P : ι → ℝ → Prop} (h : ∀ᶠ i in l, ∃ y, P i y) :
    ∃ y : ι → ℝ, ∀ᶠ i in l, P i (y i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

lemma Scene.repeatAt [CompleteSpace E] (h : Scene p C G U x) (h' : Scene q D G U x)
    (hq : q = (k:ℝ)*p) (he : (C x).dir 0 = (D x).dir 0)
    (hu : Through (G x) U 0 ((C x).dir 0) p) :
    RepeatAt k p q C D G U x := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun e =>
    h'.pin.valid.pos.ne' (by rw [hq, e, Nat.cast_zero, zero_mul])
  have hp := h.persist h' hk hq he
  refine ⟨h.variation_scale h' hk hq he hu, hp, ?_⟩
  have hr := Rhythm.multiple hk hq
  let S := {y | (C y).chart.d = 0}
  obtain ⟨d, hd⟩ := choose_often (show ∀ᶠ y in 𝓝[S] x, ∃ d,
      Pact (C y) p (G y) (D y) q (G y) (fun j => j*k) d from
    eventually_nhdsWithin_iff.mpr (by
      filter_upwards [hp, h.loops, h'.loops] with y hp v v' hz
      exact Pact.multiple ⟨v.valid, hz, v.per⟩ ⟨v'.valid, (hp hz).1, v'.per⟩ (hp hz).2.1 hr))
  refine ⟨d, fun {s b c z} hb hc ub uc eq => ?_⟩
  let a y z := b.address (C y) p (G y) s z
  have st := hb.visible.valid.stays
  have L : (a x z).Link (c.address (D x) q (G x) s z) s
      (C x) p (G x) (D x) q (G x) :=
    ⟨⟨h.pin, h'.pin, he, st, st.half_self h.pin⟩, hc.visible.valid.stays, by
      simpa only [Address.event, tx_zero, a] using
        congrArg (fun z => z 0) (hb.event.trans hc.event.symm), eq⟩
  let l := 𝓝[Prod.fst ⁻¹' S] (x, z)
  apply (eventually_nhdsWithin_iff (s := Prod.fst ⁻¹' S)).mp
  have t : Tendsto Prod.fst l (𝓝 x) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
  have u : Tendsto Prod.snd l (𝓝 z) := continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
  have hd := (tendsto_nhdsWithin_iff.mpr ⟨t, self_mem_nhdsWithin⟩).eventually hd
  obtain ⟨ta, nb⟩ := h.reader hb ub t u
  have v : ∀ᶠ y in l, (a y.1 y.2).Source s (C y.1) p (G y.1) (D y.1) q (G y.1) :=
    (nb.and hd).mono fun _ ⟨b, o⟩ =>
      let s := b.visible.valid.stays
      ⟨o.pin, o.pin', o.eq, s, s.half_self o.pin⟩
  obtain ⟨tc, links⟩ := L.persist hr v (h.cells.box₀.reindex t) (h'.cells.box₀.reindex t) ta
  filter_upwards [hd, nb, (h'.reader hc uc t u).2, links, hc.invert_near tc] with y o b c l i
  have m := l.toMatch hr b.visible.valid
  rw [Reader.phase, ← i c (m.event.symm.trans b.event)]
  exact o.label m l.safe

/-! ## Change of coordinates

Push at a seam, then flow the short distance back to that seam. This
induces an exact intertwiner for ray return (including frequency), or
after projectivization just for directions. Do this also along the two
tails, using the change of coordinates on one segment at a time, then
the late seam comparison again.
-/

namespace Carry

def zone (H : Change) (g g' : Met) := {z | H.At g g' z}

/-- Room to land on the original time slice. -/
def room (H : Change) (g g' : Met) (t : ℝ) (e : Bichar.Phase) :=
  Lives g' (H.time (tx t e.1)) (H.phase g t e) t

def land (H : Change) (g g' : Met) (t : ℝ) (e : Bichar.Phase) :=
  ray g' (H.time (tx t e.1)) (H.phase g t e) t

def seat (H : Change) (g g' : Met) (e : Bichar.Phase) :=
  normed (land H g g' 0 e)

variable {H : Change} {g g' : Met} {t u : ℝ} {f : Bichar.Phase} {c c' : Cell}

lemma depart [ChangeAPI] (h : Through g (zone H g g') t e u)
    (hf : room H g g' u f) {r : ℝ} (hr : 0 < r) (he : rescale r (ray g t e u) = f) :
    let x := H.time (tx t e.1)
    let y := H.phase g t e
    Lives g' x y u ∧ rescale r (ray g' x y u) = land H g g' u f := by
  subst f
  intro x y
  have hz : ∀ z ∈ zone H g g', H.At g g' z := fun _ => id
  let v := H.time (tx u (ray g t e u).1)
  have l : Lives g' x y v := (h.map hz).lives
  have eq : H.phase g u (rescale r (ray g t e u)) = rescale r (ray g' x y v) := by
    rw [show ray g' x y v = _ from h.ray_map hz]
    exact Prod.ext rfl ((hz _ h.finish).push_smul hr.le _)
  rw [room, eq, lives_rescale hr] at hf
  have w := l.trans hf
  refine ⟨w, ?_⟩
  rw [land, eq, ray_rescale hr, ← l.comp w]
  rfl

structure Route (p : ℝ) (c : Cell) (g g' : Met) (H : Change) : Prop where
  pin : c.Pinned p g
  per : Function.Periodic g' (tx p 0)
  comm (z : V 4) : H.f (z + tx p 0) = H.f z + tx p 0
  initial {x : BP} : ‖x‖ ≤ c.win.r →
    room H g g' 0 (c.dir x) ∧ Through g (zone H g g') 0 (c.dir x) p

namespace Route

variable (h : Route p c g g' H) {x y : BP}
include h

lemma seam (hx : ‖x‖ ≤ c.win.r) (j : ℤ) :
    room H g g' (j*p) (c.dir x) ∧ land H g g' (j*p) (c.dir x) = land H g g' 0 (c.dir x) := by
  let v := tx (j*p) (0 : V 3)
  have f (z) : H.f (z + v) = H.f z + v := by
    have e : v = j • tx p 0 := by
      simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul p (0 : V 3) j
    have d : Function.Periodic (fun z => H.f z - z) (tx p 0) :=
      fun z => by dsimp only; rw [h.comm, add_sub_add_right_eq_sub]
    rw [e]; exact sub_left_inj.mp ((d.zsmul j z).trans
      (add_sub_add_right_eq_sub ..).symm)
  have jac (z) : H.jac (z + v) = H.jac z := Matrix.ext_of_mulVec_single fun i => by
    rw [Change.jac, Change.jac, jacmat_mulVec, jacmat_mulVec,
      ← fderiv_comp_add_right, funext f, fderiv_add_const]
  have add y : tx (0+j*p) y = tx 0 y + v := by unfold v; rw [← tx_add, add_zero]
  have time y : H.time (tx (0+j*p) y) = H.time (tx 0 y) + j*p := by
    rw [Change.time, add, f, Pi.add_apply, show v 0 = _ from tx_zero ..]; rfl
  have phase y : H.phase g (0+j*p) y = H.phase g 0 y := by
    rw [Change.phase, Change.push, Echo.metric h.pin.per, add, jac, f, sp_add,
      show sp v = 0 by simp [v], add_zero]
    rfl
  rw [← zero_add ((j:ℝ)*p), room, land, time, phase, Echo.lives h.per, Echo.ray h.per]
  exact ⟨(h.initial hx).1, rfl⟩

variable [ChangeAPI]

lemma step_raw (hx : ‖x‖ ≤ c.win.r) (hy : ‖y‖ ≤ c.win.r)
    {r : ℝ} (hr : 0 < r) (e : rescale r (ray g 0 (c.dir x) p) = c.dir y) :
    let L := land H g g' 0
    Lives g' 0 (L (c.dir x)) p ∧ rescale r (ray g' 0 (L (c.dir x)) p) = L (c.dir y) := by
  obtain ⟨roomed, w⟩ := h.initial hx
  have s := h.seam hy 1
  rw [Int.cast_one, one_mul] at s
  obtain ⟨l, d⟩ := depart w s.1 hr e
  dsimp only [land]
  unfold room at roomed
  rw [roomed.comp l]
  exact ⟨lives_normed.mp (roomed.p_iff.mpr l), d.trans s.2⟩

lemma fixed :
    ray g' 0 (land H g g' 0 (c.dir 0)) p = land H g g' 0 (c.dir 0) := by
  have z := h.pin.valid.zero_lt.le
  simpa using (h.step_raw z z one_pos (by rw [h.pin.valid.fixed h.pin.zero]; simp)).2

lemma step (hx : ‖x‖ ≤ c.win.r) (hy : ‖y‖ ≤ c.win.r)
    (e : c.chart.step x = y) :
    let S := seat H g g'
    Lives g' 0 (S (c.dir x)) p ∧ pRay g' 0 (S (c.dir x)) p = S (c.dir y) := by
  have v := h.pin.valid.seam hx
  rw [e, pRay] at v
  obtain ⟨_, r, f⟩ := exists_rescale (ray g 0 (c.dir x) p)
  obtain ⟨l, d⟩ := h.step_raw hx hy r (f.symm.trans v)
  dsimp only [seat]
  rw [lives_normed, pRay_normed, pRay, ← d, normed_rescale r]
  exact ⟨l, rfl⟩

lemma center (hc : c'.Valid p g')
    (safe : ∀ᶠ x in 𝓝 0, c'.inside (seat H g g' (c.dir x)))
    (d : DifferentiableAt ℝ (c'.coords ∘ seat H g g' ∘ c.dir) 0)
    (j : (fderiv ℝ (c'.coords ∘ seat H g g' ∘ c.dir) 0).IsInvertible) :
    c'.Pinned p g' ∧ seat H g g' (c.dir 0) = c'.dir 0 ∧
      c.chart.exponent = c'.chart.exponent := by
  obtain ⟨z, (e : seat H g g' (c.dir 0) = _)⟩ :=
    hc.of_fixed_ray (Cell.inside_normed.mp safe.self_of_nhds) h.fixed
  let F := c'.coords ∘ seat H g g' ∘ c.dir
  have v := h.pin.valid
  have o : F 0 = 0 := (congrArg c'.coords e).trans (hc.coords_dir (hc.outer hc.zero_lt.le))
  have oo : c.chart.step 0 = 0 := by rw [v.chart.step_zero, h.pin.zero]; rfl
  have ds := (v.chart.reg.cd_step _ v.zero_lt.le).differentiableAt (by decide)
  have ds' := (hc.chart.reg.cd_step _ hc.zero_lt.le).differentiableAt (by decide)
  have t := ds.continuousAt.tendsto
  rw [oo] at t
  have eq : F ∘ c.chart.step =ᶠ[𝓝 0] c'.chart.step ∘ F := by
    have b := continuous_norm.continuousAt.eventually (ge_mem_nhds v.zero_lt)
    filter_upwards [safe, b, t.eventually b] with x hx hu hw
    exact (congrArg _ (h.step hu hw rfl).2.symm).trans (hc.coords_seam hx)
  have w := eq.fderiv_eq (𝕜 := ℝ)
  change DifferentiableAt ℝ F 0 at d
  obtain ⟨L, (hL : L.toContinuousLinearMap = fderiv ℝ F 0)⟩ := j
  rw [fderiv_comp _ (by rwa [oo]) ds, fderiv_comp _ (by rwa [o]) d, oo, o, ← hL] at w
  refine ⟨⟨hc, z, h.per⟩, e, v.chart.dynamics.hyper.exponent_conj hc.chart.dynamics.hyper L ?_⟩
  have diag {c : Cell} {g} (v : c.Valid p g) (u : BP) :
      Make.lin c.chart.blocks.1 c.chart.blocks.2 u = fderiv ℝ c.chart.step 0 u :=
    (v.chart.diagonal u.1.1 u.1.2 u.2).symm
  intro u; rw [diag v, diag hc]
  exact DFunLike.congr_fun w u

lemma tail {a : Address} (ha : a.Stays c p g s) (hu : a.within c p g s (zone H g g')) :
    let w := a.direction c p g s
    let z := a.event c p g s
    let t := H.time z
    let y := H.phase g a.x.1 w
    ∀ j, s.later a.i j →
      Lives g' t y (j*p) ∧ pRay g' t y (j*p) = seat H g g' (a.samples c p g s j) := by
  intro w z t y k hk
  let S j := seat H g g' (a.samples c p g s j)
  let P (j : ℤ) := Lives g' t y (j*p) ∧ pRay g' t y (j*p) = S j
  refine propagate (i := a.i) (P := P) ?_ ?_ k right_mem_uIcc
  · obtain ⟨r, hr, eq⟩ := exists_rescale (ray g a.x.1 w (a.i*p))
    have start : a.samples c p g s a.i = c.dir (a.u s) := ha.good.seam
    obtain ⟨room, e⟩ := h.seam ha.good.bound_u.le a.i
    obtain ⟨l, d⟩ := depart hu.p_rev room hr (eq.symm.trans start)
    refine ⟨l, (normed_rescale hr _).symm.trans ?_⟩
    rw [show rescale r (ray g' t y (a.i*p)) = _ from d, e]
    unfold S; rw [start]; rfl
  · intro j hj hj'
    have cruise := ha.cruise h.pin
    have a₀ := cruise.seat ((End.between hk).mp hj).1
    have a₁ := cruise.seat ((End.between hk).mp hj').1
    obtain ⟨l, e⟩ := h.step a₀.bound.le a₁.bound.le (a₀.pair h.pin.loop a₁)
    erw [← a₀.eq, ← Echo.lives h.per j, zero_add, ← seam_add] at l
    erw [← a₀.eq, ← a₁.eq, ← Echo.pRay h.per j, zero_add, ← seam_add] at e
    change pRay _ _ (S j) _ = S (j+1) at e
    change Lives _ _ (S j) _ at l
    constructor
    · rintro ⟨m, w⟩
      rw [← w] at l e
      have n := m.p_iff.mp l
      exact ⟨n, (m.p_comp n).symm.trans e⟩
    · rintro ⟨m, w⟩
      have l' := l.p_rev
      have e' := l.p_back
      rw [e, ← w] at l' e'
      have n := m.p_iff.mp l'
      exact ⟨n, (m.p_comp n).symm.trans (e'.trans (normed_normed _))⟩

end Route

end Carry

open Carry

structure Theater (p : ℝ) (C : E → Cell) (G : E → Met) (U : Set (V 4)) (x : E)
    (H : E → Change) : Prop extends Scene p C G U x where
  strip {u} : ‖u‖ ≤ (C x).win.r → Through (G x) U 0 ((C x).dir u) p
  id : (H x).f = id
  echo : ∀ᶠ y in 𝓝 x, (H y).σ = 1 ∧ ∀ z, (H y).f (z + tx p 0) = (H y).f z + tx p 0
  cd {z : V 4} : z ∈ U → ContDiffAt ℝ 4 (fun y => (H y.1).f y.2) (x, z)
  ok {z : V 4} : z ∈ U → ∀ᶠ y in 𝓝 (x, z), y.2 ∈ zone (H y.1) (G x) (G y.1)

namespace Theater

variable {H : E → Change} (h : Theater p C G U x H)
include h

lemma jac (hz : z ∈ U) : ContDiffAt ℝ 2 (fun y => (H y.1).jac y.2) (x, z) := by
  have d : ContDiffAt ℝ 2 (fun y => fderiv ℝ (H y.1).f y.2) (x, z) :=
    ContDiffAt.fderiv ((h.cd hz).comp ((x, z), z) (f := fun y => (y.1.1, y.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by decide)
  exact contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp
    (d.clm_apply (contDiffAt_const (c := Pi.single j 1))) i

lemma jac₀ (z) : (H x).jac z = 1 := by rw [Change.jac, h.id, jacmat_id]
lemma time₀ (t y) : (H x).time (tx t y) = t := by rw [Change.time, h.id]; exact tx_zero ..
lemma phase₀ (t e) : (H x).phase (G x) t e = e := by
  simp [Change.phase, Change.push, h.id, h.jac₀, h.echo.self_of_nhds.1]

lemma seat₀ (e) : seat (H x) (G x) (G x) e = normed e := by
  rw [seat, Carry.land, h.time₀, h.phase₀, ray_self]

variable [CompleteSpace E]

lemma landing (hu : Through (G x) U 0 e p) :
    ContDiffAt ℝ 2 (fun y => seat (H y.1) (G x) (G y.1) y.2) (x, e) ∧
    ∀ᶠ y in 𝓝 (x, e), room (H y.1) (G x) (G y.1) 0 y.2 := by
  let Z (y : E × Bichar.Phase) := tx 0 y.2.1
  have dz : ContDiffAt ℝ 2 Z (x, e) := contDiffAt_const.tx contDiffAt_snd.fst
  have df := ((h.cd hu.start).of_le (by decide : (2:ℕ∞ω) ≤ 4)).comp (x, e)
    (f := fun y => (y.1, Z y)) (contDiffAt_fst.prodMk dz)
  have dj := ((h.jac hu.start).matrix_inv
    (by dsimp; rw [h.jac₀, Matrix.det_one]; exact one_ne_zero)).comp
    (x, e) (f := fun y => (y.1, Z y)) (contDiffAt_fst.prodMk dz)
  have reg := hu.lives.start
  have dw := (cd_wav reg.1.sliced reg.2).comp (x, e)
    (f := fun y => (G x (Z y), y.2.2))
    ((reg.1.cd.comp _ (f := Z) dz).prodMk contDiffAt_snd.snd)
  have ds : ContDiffAt ℝ 2 (fun y => (H y.1).σ) (x, e) :=
    contDiffAt_const.congr_of_eventuallyEq
      ((continuousAt_fst.eventually h.echo).mono fun _ => And.left)
  let F y := (y.1, (H y.1).time (Z y), (H y.1).phase (G x) 0 y.2, (0:ℝ))
  have d : ContDiffAt ℝ 2 F (x, e) :=
    contDiffAt_fst.prodMk ((contDiffAt_pi.mp df 0).prodMk
      ((df.sp.prodMk (ds.smul (dj.matrix_transpose.matrix_mulVec dw)).sp).prodMk contDiffAt_const))
  have e₀ : F (x, e) = (x, 0, e, 0) := by unfold F Z; rw [h.time₀, h.phase₀]
  obtain ⟨r, l⟩ := h.toScene.flow (hu.sub left_mem_uIcc)
  rw [← e₀] at r l
  let L (y : E × Bichar.Phase) := Carry.land (H y.1) (G x) (G y.1) 0 y.2
  have v : L (x, e) = e := by unfold L; rw [Carry.land, h.time₀, h.phase₀, ray_self]
  have dn := cd_normed (n := 2) (e := L (x, e)) (by rw [v]; exact reg.2)
  have w := r.comp _ d
  change ContDiffAt ℝ 2 L _ at w
  exact ⟨dn.comp _ w, d.continuousAt.eventually l⟩

omit [CompleteSpace E] in
lemma passage {s t} (hu : Through (G x) U s e t)
    {Y : ι → E} {S T : ι → ℝ} {A : ι → Bichar.Phase}
    (ty : Tendsto Y l (𝓝 x)) (ts : Tendsto S l (𝓝 s))
    (ta : Tendsto A l (𝓝 e)) (tt : Tendsto T l (𝓝 t)) :
    ∀ᶠ i in l, Through (G x) (zone (H (Y i)) (G x) (G (Y i))) (S i) (A i) (T i) := by
  refine eventually_through (g := G x) (e := e) ts tt
    ((ts.prodMk_nhds (ta.prodMk_nhds tt)).eventually hu.lives.eventually) ?_ ?_
  · intro v hv
    have t := ((hu.lives.sub hv).cd1.continuousAt.tendsto).comp
      ((ts.comp tendsto_fst).prodMk_nhds ((ta.comp tendsto_fst).prodMk_nhds tendsto_snd))
    exact t
  · intro v hv
    exact ((ty.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually (h.ok (hu.mem v hv))

lemma route : ∀ᶠ y in 𝓝 x, Route p (C x) (G x) (G y) (H y) := by
  let K := {u : BP | ‖u‖ ≤ (C x).win.r}
  have hc : IsCompact K := by
    simpa [Metric.closedBall, K] using isCompact_closedBall (0:BP) (C x).win.r
  have e : ∀ᶠ y in 𝓝 x, ∀ u ∈ K, room (H y) (G x) (G y) 0 ((C x).dir u) ∧
      Through (G x) (zone (H y) (G x) (G y)) 0 ((C x).dir u) p := by
    apply hc.eventually_all
    intro u hu
    have v := h.pin.valid
    have t := (v.cd_dir (v.outer hu)).continuousAt.tendsto.comp
      (tendsto_snd (f := 𝓝 x))
    exact ((tendsto_fst.prodMk_nhds t).eventually (h.landing (h.strip hu)).2).and
      (h.passage (h.strip hu) tendsto_fst tendsto_const_nhds t tendsto_const_nhds)
  filter_upwards [h.loops, h.echo, e] with y l c t
  exact ⟨h.pin, l.per, c.2, t _⟩

omit h [CompleteSpace E] in
lemma slices {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : E → A → B} {a : A} {n : ℕ}
    (d : ContDiffAt ℝ n (Function.uncurry F) (x, a)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n (F y) a := by
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (d.eventually (by simp))] with y hy
  exact hy.comp a (f := fun u => (y, u)) (contDiffAt_const.prodMk contDiffAt_id)

lemma fix [ChangeAPI] :
    ∀ᶠ y in 𝓝 x, (C y).Pinned p (G y) ∧
      seat (H y) (G x) (G y) ((C x).dir 0) = (C y).dir 0 ∧
      (C x).chart.exponent = (C y).chart.exponent := by
  let R y := seat (H y) (G x) (G y) ∘ (C x).dir
  have eq u : R x u = (C x).dir u :=
    (h.seat₀ _).trans (normed_eq ((C x).unit _))
  let F y := (C y).coords ∘ R y
  have v := h.pin.valid
  have d : ContDiffAt ℝ 1 (Function.uncurry R) (x, 0) :=
    ((h.landing (h.strip v.zero_lt.le)).1.of_le (by decide : (1:ℕ∞ω) ≤ 2)).comp (x, 0)
      (f := fun y => (y.1, (C x).dir y.2))
      (contDiffAt_fst.prodMk ((v.cd_core.of_le (by decide)).comp (f := Prod.snd) (x, 0) contDiffAt_snd))
  have m := contDiffAt_fst.prodMk d
  have inside := h.inside
  rw [← eq] at inside
  have near := m.continuousAt.eventually inside
  rw [nhds_prod_eq] at near
  have df : ContDiffAt ℝ 1 (Function.uncurry F) (x, 0) :=
    ((cellVar h.cells).coords inside.self_of_nhds).contDiffAt.comp (x, 0)
      (f := fun y => (y.1, R y.1 y.2)) m
  have id₀ : F x =ᶠ[𝓝 0] _root_.id := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (ge_mem_nhds v.zero_lt)] with u hu
    rw [show F x u = _ from congrArg (C x).coords (eq u)]
    exact v.coords_dir (v.outer hu)
  have j : (fderiv ℝ (F x) 0).IsInvertible := by
    rw [id₀.fderiv_eq, fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have dj := df.fderiv contDiffAt_const le_rfl (m := 0)
  filter_upwards [h.route, h.loops, near.curry, slices (n := 1) df,
    dj.continuousAt.eventually (ContinuousLinearEquiv.isOpen.eventually_mem j)]
    with y route l i dy jy
  exact route.center l.valid i dy.differentiableAt_one jy

variable [ChangeAPI]

omit [ChangeAPI] in
lemma seat_limit {u} (hu : ‖u‖ ≤ (C x).win.r)
    {Y : ι → E} {f : ι → Bichar.Phase} (ty : Tendsto Y l (𝓝 x))
    (tf : Tendsto f l (𝓝 ((C x).dir u))) :
    Tendsto (fun i => seat (H (Y i)) (G x) (G (Y i)) (f i)) l (𝓝 ((C x).dir u)) := by
  have t := (h.landing (h.strip hu)).1.continuousAt.tendsto.comp (ty.prodMk_nhds tf)
  simp only [h.seat₀, normed_eq ((C x).unit _)] at t
  exact t

lemma send {a : Address} (ha : a.Valid (C x) p (G x) s)
    (hu : a.within (C x) p (G x) s U)
    {Y : ι → E} {A : ι → Address} (ty : Tendsto Y l (𝓝 x))
    (ta : Tendsto A l (𝓝 a))
    (te : Tendsto (fun i => (A i).event (C x) p (G x) s) l (𝓝 (a.event (C x) p (G x) s))) :
    ∃ B, Tendsto B l (𝓝 a) ∧
      ∀ᶠ i in l, let y := Y i
        (B i).Valid (C y) p (G y) s ∧
        (B i).event (C y) p (G y) s = (H y).f ((A i).event (C x) p (G x) s) ∧
        ∀ᶠ j in s.towards, seat (H y) (G x) (G y) ((A i).samples (C x) p (G x) s j) =
          (B i).samples (C y) p (G y) s j := by
  let z i := (A i).event (C x) p (G x) s
  let R i : Journey := ⟨C (Y i), p, G (Y i), (H (Y i)).time (z i),
    (H (Y i)).phase (G x) (A i).x.1 ((A i).direction (C x) p (G x) s)⟩
  let F i j := seat (H (Y i)) (G x) (G (Y i)) ((A i).samples (C x) p (G x) s j)
  obtain ⟨ti, t⟩ := tendsto_iff.mp ta
  have pin := h.pin
  have val := ta.eventually (ha.nearby pin.valid)
  have tail : ∀ᶠ i in l, ∀ j, s.later a.i j →
      Lives (G (Y i)) (R i).t (R i).y (j*p) ∧ (R i).sample j = F i j := by
    have ts := (ha.good.cd_start pin.valid).continuousAt.tendsto.comp t
    have tz := h.passage hu ty tendsto_const_nhds ts t.fst_nhds
    filter_upwards [ty.eventually h.route, tz, val, ti] with i route zone hi eq
    rw [← eq] at zone ⊢
    exact route.tail hi.stays zone
  have fleet := ha.stays.fleet pin (C := fun _ => C x) (G := fun _ => G x)
    (val.mono fun _ v => ⟨pin, v.stays⟩) (pin.valid.tendsBox.of_le (by decide)) ta
  have arr : Journey.Arrives s l R (a.trip (C x) p (G x) s) := by
    have w := (tail.prod_mk (s.eventually_later a.i)).mono fun _ v => v.1 _ v.2
    refine ⟨⟨w.mono fun _ => And.left, ?_⟩, ?_⟩
    · have tf := h.seat_limit pin.valid.zero_lt.le (ty.comp tendsto_fst) fleet.landing.sample
      exact tf.congr' (w.mono fun _ v => v.2.symm)
    · filter_upwards [s.eventually_later a.i] with j hj
      have sample := (fleet.land hj).sample
      have u := (ha.stays.cruise pin).seat hj
      rw [u.eq] at sample ⊢
      have tf := h.seat_limit u.bound.le ty sample
      exact ⟨tail.mono (fun _ t => (t j hj).1), tf.congr' (tail.mono fun _ t => (t j hj).2.symm)⟩
  have tt : Tendsto (fun i => (R i).t) l (𝓝 a.x.1) := by
    have tend := (h.cd hu.finish).continuousAt.tendsto.comp (ty.prodMk_nhds te)
    have u := (tendsto_pi_nhds.mp tend) 0
    simp only [h.id, id_eq, tx_zero] at u
    exact u
  obtain ⟨tb, wb⟩ := arr.refit ha.stays pin ((ty.eventually h.fix).mono fun _ => And.left)
    (h.cells.box₀.reindex ty) tt
  refine ⟨_, tb, ?_⟩
  filter_upwards [wb, tail] with i wi t
  refine ⟨wi.2.2 ha, ?_, ?_⟩
  · rw [Address.event, wi.2.1]; exact tx_sp _
  · filter_upwards [s.eventually_later a.i] with j hj
    unfold samples; rw [wi.2.1, pRay_normed]
    exact (t j hj).2.symm

lemma phases : ∃ d : E → ℝ,
    ∀ {s} {b : Reader} {z}, b.Pass (C x) p (G x) s z → b.within (C x) p (G x) s U →
      ∀ᶠ y in 𝓝 (x, z),
        b.phase (C y.1) p (G y.1) s 0 ((H y.1).f y.2) =
          b.phase (C x) p (G x) s 0 y.2 + d y.1 := by
  obtain ⟨d, w⟩ := choose_often (((h.fix).and (slices (n := 2)
    (F := fun y => seat (H y) (G x) (G y)) (h.landing (h.strip h.pin.valid.zero_lt.le)).1)
    ).mono fun y ⟨⟨py, e, _⟩, dy⟩ => offset h.pin py (Rhythm.self _) dy e)
  refine ⟨d, fun {s b z} hb hu => ?_⟩
  have path := hu _ hb.near.le
  have hz : z ∈ U := by rw [← hb.event]; exact path.finish
  have ty : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuousAt_fst.tendsto
  have tz : Tendsto Prod.snd (𝓝 (x, z)) (𝓝 z) := continuousAt_snd.tendsto
  obtain ⟨ta, wb⟩ := h.reader hb hu tendsto_const_nhds tz
  have tf : Tendsto (fun y => (H y.1).f y.2) (𝓝 (x, z)) (𝓝 z) := by
    simpa only [h.id, id_eq] using (h.cd hz).continuousAt.tendsto
  obtain ⟨B, tB, send⟩ := h.send hb.visible.valid path ty ta
    (by rw [hb.event]; exact tz.congr' (wb.mono fun _ v => v.event.symm))
  filter_upwards [wb, (h.reader hb hu ty tf).2, send, ty.eventually w, hb.invert_near tB]
    with y v v' send wy i
  rw [Reader.phase, ← i v' (send.2.1.trans (congrArg _ v.event))]
  exact wy v.visible.valid send.1 send.2.2

end Theater

theorem gaugeProvider [ChangeAPI] : GaugeAPI where
  repeatAt {E _ _ _ k p q C D G U x} hk ho hp hc hd hv hc0 hd0 he hu :=
    Scene.repeatAt ⟨ho, hp, hc, hv.mono (fun _ v => ⟨v.1, v.2.2⟩), hc0⟩
      ⟨ho, hp, hd, hv.mono (fun _ v => ⟨v.2.1, by
        have e : tx (k*p) (0 : V 3) = k • tx p 0 := by
          simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using tx_smul p (0 : V 3) k
        rw [hk, e]; exact v.2.2.nsmul _⟩), hd0⟩ hk he hu
  gaugePush {p C G H U} ho hp hc hv hz hu hi he hr ha :=
    let h : Theater p C G U 0 H :=
      ⟨⟨ho, (fun _ h => (hp _ h).of_le (by decide)), hc, hv.mono (fun _ v => ⟨v.1, v.2⟩), hz⟩,
        hu _, hi, he, hr _, ha _⟩
    ⟨h.fix.mono (fun _ v => ⟨v.1, v.2.2.symm⟩), h.phases⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.gaugeProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
