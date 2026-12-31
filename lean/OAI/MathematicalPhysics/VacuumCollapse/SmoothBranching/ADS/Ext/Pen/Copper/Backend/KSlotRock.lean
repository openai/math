module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend.KSlotSparkle

/-!
# Attaching the hard phases

We attach hard phases to get our copper waveform classes. Think:
a mask waveform *is* dormant; a hard waveform has its own phase
and a dormant envelope.

More precisely:

* Pick voices, representatives in leaf counts of the labels.
  In no-payment mode there are omitted species, so we can choose
  additive representatives on transactions and still have the
  standard voices on vertices of interest.
* Our actual **rock** (hard factor) is the corresponding copy
  times the twist. This twist, when present, is a label character
  varying with slot data (useful e.g. for testing which degrees
  can contribute).
* A waveform is supported on the aperture, and becomes a wave
  of the right debt on dividing by the rock.
* Show widths; also compatibility with merging. Carries in
  combining voices are handled by payment.
* The seed can now go straight into this class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We work in one context throughout.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open DSL ZoomCalc ChirpPair Context

variable [Zoom] [Context]

abbrev Addr := Address staff
def aperture (I : Addr) : Set Point := {x | On r I x.c x.sp}

variable {p : Port} {I I' I'' : Addr} {i : Lane} {x : Point} {h k : Label}
  {d d' : Deg} {f g : Prof}

theorem ap_face (he : I.wing = p.e) : aperture I ⊆ p.face := by
  intro x hx
  show x.snap.face p.e x.sp
  rw [← he]
  exact On.face hx

/-! ## Voices -/

def leave (dry : o.noPay) (i : Lane) : Fin 24 :=
  (sound.missing dry (staff.batch i).2).choose

open Classical in
def voice (i : Lane) (h : Label) : Voice :=
  if w : o.noPay ∧ staff.solo i = false then h.miss (leave w.1 i) else h.canon

theorem label_voice (i h) : (voice i h).label = h := by
  unfold voice; split
  · exact Label.label_miss ..
  · exact Label.label_canon ..

theorem voice_zero (i) : voice i 0 = 0 := by
  unfold voice; split
  · exact Label.miss_zero ..
  · exact Label.canon_zero

theorem voice_vertex (hd : d ∈ B.D) (hh : r.Heard i d h) (hv : h.Vertex) :
    voice i h = h.canon := by
  unfold voice; split
  · rename_i w
    obtain ⟨j,e,a,b⟩ := (sound.missing w.1 (staff.batch i).2).choose_spec
    exact hh.miss_vertex hv e (a.zero w.2 down hd) (b.zero w.2 down hd)
  · rfl

theorem voice_solo (hs : staff.solo i = true) (h) : voice i h = h.canon := by
  simp [voice, hs]

theorem voice_solo_add (hs : staff.solo i = true) (hh : r.Heard i d h) (hk : r.Heard i d' k) :
    voice i (h+k) = voice i h + voice i k := by
  obtain ⟨_,rfl⟩ := Rig.Heard.solo hh hs
  obtain ⟨_,rfl⟩ := Rig.Heard.solo hk hs
  simp only [voice_solo hs, ← Label.single_add, Label.canon_single]
  funext j; by_cases e : j = 0 <;> simp [Voice.single, e]

theorem voice_dry_add (dry : o.noPay) (hs : staff.solo i = false) (h k) :
    voice i (h+k) = voice i h + voice i k := by
  simp only [voice, ↓reduceDIte, dry, hs, and_self, Label.miss_add]

/-- Angle debt from this representative. -/
def owing (i : Lane) (h : Label) : ℤ := if staff.solo i then 0 else voice i h 0

def debt : Addr → ℤ
  | .hard _ i h => owing i h
  | .mask _ => 0

/-! ## Twist -/

open Port

section
variable (e : Bool) (i : Lane)

abbrev signet (x : Point) := x.snap.record e i x.sp
abbrev trial (x : Point) := (signet e i x).trial (fog x) i e
abbrev charm (h : Label) (x : Point) := (signet e i x).twist (fog x) i e h

theorem trial_exact (x : Point) : ExactPrice 0 (trial e i x) := by
  have ha : Price 0 ((signet e i x).flare : KC) := by
    have h : (signet e i x).flare ∈ Set.Icc 0 1 := ((spot x.c).badge e i x.sp).flare
    exact (Price.one.of_abs_le (by rw [abs_one, abs_of_nonneg h.1]; exact h.2)).ofK
  obtain ⟨a,hpos,h⟩ := veiled.tiny
  refine (ExactPrice.one.add ((Price.sum ?_).high hpos))
  intro j _
  have ht : Price a ((fog x).trial i e j (signet e i x).take) := h x.c x.θ i e j _
  unfold Glyph.mark
  zprice [ha, ht]

theorem trial_ne (x : Point) : trial e i x ≠ 0 := (trial_exact e i x).ne_zero

theorem charm_ne (h x) : charm e i h x ≠ 0 := by
  refine mul_ne_zero (KC.wave_ne_zero _) ?_
  split
  · exact one_ne_zero
  · exact zpow_ne_zero _ (trial_ne e i x)

theorem power_eq (f : Fog staff) (h) : f.power i h = h.miss (f.miss (staff.batch i).2) 0 := by
  have k := Label.miss_label h.canon (f.miss (staff.batch i).2)
  rw [Label.label_canon] at k
  rw [k]; rfl

theorem charm_add (h k x) : charm e i (h+k) x = charm e i h x * charm e i k x := by
  simp only [charm, Glyph.twist, Fog.char, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib, KC.wave_add, power_eq, Label.miss_add]
  split
  · simp only [mul_one]
  · rw [zpow_add₀ (trial_ne e i x)]
    exact mul_mul_mul_comm ..

theorem charm_zero (x) : charm e i 0 x = 1 := by
  apply mul_left_cancel₀ (charm_ne e i 0 x)
  rw [← charm_add, mul_one, add_zero]

theorem charm_clear (hc : r.veil = 0) (h x) : charm e i h x = 1 := by
  have ht : (fog x).trial = 0 := by unfold fog; rw [hc]; rfl
  have hg : (fog x).γ = 0 := by unfold fog; rw [hc]; rfl
  simp [charm, Glyph.twist, Fog.char, Glyph.trial, Glyph.mark, ht, hg]

def twist : Addr → Point → KC
  | .hard e i h => charm e i h
  | .mask _ => fun _ => 1

theorem twist_ne (I x) : twist I x ≠ 0 := by
  cases I
  · exact charm_ne _ _ _ _
  · exact one_ne_zero

end

/-! ## Width of twist

This goes through the trial factors: the extra-angle wave
and Legendre term, and reading trial ink at the sample if
it actually contributes. All these must work also jointly in
clocks and spectators.
-/

namespace Port
variable (p) (i) (j : Bool)

abbrev trialMark (x : Point) := (p.glyph i x).mark (fog x) i p.e (fog x).trial j
def sampled (z : K × K4) (x : Point) := (z.1,x.θ,x.c.2,z.2)
abbrev slip (x : Point) := sampled (p.glyph i x).take x

theorem trialMark_lifts (b) : Lifts (fun z => p.trialMark i j (b,z)) := by
  have l := (family b).lifts
  have angle : Lifts (fun z => p.angle i (b,z)) :=
    (LiftsOn.id.snd.post (l.psi ..)).add (.const (rotation i b))
  have slip : Lifts (fun z => p.slip i (b,z)) :=
    have t : Lifts (fun z => (p.glyph i (b,z)).take) :=
      LiftsOn.id.snd.post (l.take ..)
    t.fst.pair (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair t.snd))
  simp only [trialMark, Glyph.mark, glyph_angle]
  exact ((((LiftsOn.const _).mul ((LiftsOn.const _).mul
      (LiftsOn.id.snd.post (l.leg ..))).phase).mul
      ((LiftsOn.const _).mul angle).wave).mul
      (LiftsOn.id.snd.post (l.flare ..)).ofK).mul
    (slip.post (veiled.trial.lifts ..))

abbrev broad (x : Cell) := disc (fee 100000) x
abbrev narrow (x : Cell) := disc (fee 100040) x

theorem narrow_broad {z} : narrow z ⊆ broad z := disc_anti (by penfee [])

theorem Face.next {p : Port} (h : p.Face x) {z} (hz : z ∈ broad x.2) : p.Face (x.1,z) :=
  ((family x.1).face_wide (v := x.c.2) (q := x.sp)
    ((near hz).snd.mono (by penfee [badged.b])) p.e).mp h

theorem broad_proj {z} :
    Set.MapsTo Prod.snd (broad z) (disc (fee 100000) z.2) := fun _ hz => (near hz).snd

theorem gentle {z} {f : Cell → K} (hf : Hol f (broad z))
    (hp : ∀ y ∈ broad z, Price (-fee 100000) (f y)) {a} (ha : Price 0 a) (c : K)
    {χ : K → KC} (h : UniformZ 0 χ) :
    Hol (fun y => χ (a * (f y + c))) (narrow z) := by
  refine (h.hol (a * (f z + c))).comp ((Hol.const a).mul
    ((hf.mono narrow_broad).add (.const c))) ?_
  intro y hy
  rw [mem_disc, ← mul_sub, add_sub_add_right_eq_sub]
  have k := hf.high_sub_disc hp (narrow_broad hy) mem_disc_self (mem_disc.mp hy)
  exact (ha.mul k.price).high (by penfee [])

theorem phase_gentle {z} {f : Cell → K} (hf : Hol f (broad z))
    (hp : ∀ y ∈ broad z, Price (-fee 100000) (f y)) (n : ℤ) :
    Hol (fun y => KC.phase (n * f y)) (narrow z) := by
  simpa only [add_zero] using gentle hf hp (.intCast n) 0 UniformZ.phase

theorem leg_price (x) : Price (-fee 100000) (p.glyph i x).leg :=
  (((spot x.c).badged.B.price).mul
    ((p.wing_rich _).leg_price _ (p.laws i x).v0_price)).mono (by penfee [badged.b])

theorem psi_price (x) : Price (-fee 100000) (p.badge i x).psi :=
  (((spot x.c).badged.ψ.price).mul (p.laws i x).v0_price).mono (by penfee [])

theorem slip_motion (hx : p.Face x) (hne : (p.glyph i x).flare ≠ 0) :
    Set.MapsTo (fun z => p.slip i (x.1,z)) (broad x.2)
      (disc o.u (p.slip i x).1 ×ˢ disc (fee 200) (p.slip i x).2) := by
  have hl := (p.laws i x).lit hne
  intro z hz
  let s := fun y : Point => y.snap.sample p.e i y.sp
  have hs : Near (fee 44999) (s x) (s (x.1,z)) :=
    ((family x.1).move (q := x.sp) hx.lit (broad_proj hz) i).sample
  have k := (near hz).mono (show fee 44999 ≤ _ by penfee [])
  have m := k.snd.fst.pair hs.snd
  have v := (p.varies x.1).motion hl (m.mono (by penfee [badged.b])) (mem_disc.mp m).price
  have k' := k.mono (show fee 200 ≤ _ by penfee [])
  exact ⟨hs.fst.mono (by penfee [p.base_le, p.u_le]),
    k'.fst.pair (k'.snd.fst.pair (near (v.pos.high (by penfee [badged.b]))))⟩

theorem trialMark_at (hx : p.Face x) (hne : (p.glyph i x).flare ≠ 0) :
    Hol (fun z => p.trialMark i j (x.1,z)) (narrow x.2) := by
  have h := (family x.1).hol (q := x.sp) hx.lit
  have ht : Hol (fun z => (p.glyph i (x.1,z)).take) (broad x.2) :=
    (h.take i).comp Hol.id.snd broad_proj
  have slip : Hol (fun z => p.slip i (x.1,z)) (broad x.2) :=
    ht.fst.pair (Hol.id.fst.pair (Hol.id.snd.fst.pair ht.snd))
  have leg : Hol (fun z => (p.glyph i (x.1,z)).leg) (broad x.2) :=
    (h.leg i).comp Hol.id.snd broad_proj
  have psi : Hol (fun z => (p.badge i (x.1,z)).psi) (broad x.2) :=
    (h.psi i).comp Hol.id.snd broad_proj
  have flare : Hol (fun z => (p.glyph i (x.1,z)).flare) (broad x.2) :=
    (h.flare i).comp Hol.id.snd broad_proj
  have ink := (veiled.trial.hol i p.e j x.1 _ _).comp slip (p.slip_motion i hx hne)
  simp only [trialMark, Glyph.mark, glyph_angle]
  exact ((((Hol.const _).mul (phase_gentle leg (fun _ _ => p.leg_price i _) _)).mul
    (gentle psi (fun _ _ => p.psi_price i _) (Price.intCast _).neg
      (rotation i x.1) UniformZ.wave)).mul
      ((flare.mono narrow_broad).linear (Algebra.linearMap K KC))).mul (ink.mono narrow_broad)

theorem trialMark_hol (hx : p.Face x) :
    Hol (fun z => p.trialMark i j (x.1,z)) (narrow x.2) := by
  by_cases q : ∃ z ∈ narrow x.2, (p.glyph i (x.1,z)).flare ≠ 0
  · obtain ⟨z,hz,hne⟩ := q
    unfold narrow
    rw [← disc_eq hz]
    exact p.trialMark_at (x := (x.1,z)) i j (hx.next (narrow_broad hz)) hne
  push Not at q
  exact (Hol.const 0).congr fun z hz => by
    rw [trialMark, Glyph.mark, q z hz, KC.ofK_zero, mul_zero, zero_mul]

theorem charm_family (h b) :
    ∃ c : KC, ∃ n : ℤ, (fun z => charm p.e i h (b,z)) =
      (fun z => c * trial p.e i (b,z) ^ n) := by
  let ref := r.veil (b,0) 0
  refine ⟨ref.char i h, if staff.solo i then 0 else ref.power i h, ?_⟩
  funext z
  have c : (fog (b,z)).char i h = ref.char i h := by
    unfold Fog.char
    rw [show (fog (b,z)).γ = ref.γ from veiled.γ ..]
  have n : (fog (b,z)).power i h = ref.power i h := by
    unfold Fog.power
    rw [show (fog (b,z)).miss = ref.miss from veiled.miss ..]
  rw [charm, Glyph.twist, c, n]
  split
  · rw [zpow_zero]
  · rfl

theorem charm_lifts (h b) : Lifts (fun z => charm p.e i h (b,z)) := by
  have t : Lifts (fun z => trial p.e i (b,z)) :=
    (LiftsOn.const 1).add (LiftsOn.sum fun j _ => p.trialMark_lifts i j b)
  obtain ⟨c,n,e⟩ := p.charm_family i h b
  rw [e]
  refine (LiftsOn.const c).mul ?_
  cases n with
  | ofNat k => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact t.pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (t.pow (k+1)).inv fun _ _ => pow_ne_zero _ (trial_ne _ _ _)

theorem charm_hol (h) (hx : p.Face x) :
    Hol (fun z => charm p.e i h (x.1,z)) (narrow x.2) := by
  have t : Hol (fun z => trial p.e i (x.1,z)) (narrow x.2) :=
    (Hol.const 1).add (Hol.sum fun j _ => p.trialMark_hol i j hx)
  obtain ⟨c,n,e⟩ := p.charm_family i h x.1
  rw [e]
  refine (Hol.const c).mul ?_
  cases n with
  | ofNat k => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact t.pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (t.pow (k+1)).inv fun _ _ => (trial_exact _ _ _).pow _

end Port

/-! ## Rock -/

def rock : Addr → Point → KC
  | .hard e i h => fun x => x.snap.copy e i (voice i h) x.sp * charm e i h x
  | .mask _ => fun _ => 1

theorem rock_ne (I x) : rock I x ≠ 0 := by
  cases I
  · exact mul_ne_zero (KC.phase_ne_zero _) (charm_ne _ _ _ _)
  · exact one_ne_zero

theorem rock_zero (e i x) : rock (.hard e i 0) x = 1 := by
  simp only [rock, charm_zero, voice_zero]
  simp [Snap.copy, Snap.phase]

theorem rock_lifts (he : I.wing = p.e) (b) : Lifts (fun z => rock I (b,z)) := by
  cases I with
  | hard e i h =>
    change e = p.e at he
    subst e
    exact (LiftsOn.id.snd.post ((family b).lifts.copy ..)).mul (p.charm_lifts i h b)
  | mask => exact .const 1

abbrev canon (I : Addr) (x : Point) := rep r I x.c x.sp

theorem canon_lifts (I b) : Lifts (fun z => canon I (b,z)) := by
  cases I
  · exact LiftsOn.id.snd.post ((family b).lifts.rep ..)
  · exact .const 1

theorem rock_of_vertex (hv : ¬I.Virtual) (hl : License r d I) (hd : d ∈ B.D) (x) :
    rock I x = canon I x * twist I x := by
  cases I
  · rw [rock, voice_vertex hd hl.2 (not_not.mp hv)]
    rfl
  · exact (one_mul 1).symm

theorem rock_hol (he : I.wing = p.e) (hx : p.Face x) :
    Hol (fun z => rock I (x.1,z)) (disc (fee 400010) x.2) := by
  cases I with
  | mask => exact .const 1
  | hard e i h =>
    change e = p.e at he
    subst e
    have hc := (family x.1).copy_hol (q := x.sp) hx.lit hx.info.window i (voice i h)
    exact (hc.comp Hol.id.snd (fun _ hy => (near hy).snd.mono (by penfee []))).mul <|
      (p.charm_hol i h hx).mono (disc_anti (by penfee []))

namespace Port

theorem copy_add (p : Port) (i) (x : Point) (c c' : Voice) :
    x.snap.copy p.e i c x.sp * x.snap.copy p.e i c' x.sp = x.snap.copy p.e i (c+c') x.sp := by
  rw [Snap.copy, Snap.copy, Snap.copy, ← KC.phase_add]
  exact congrArg _ ((spot x.c).charges p.e i x.sp |>.add c c').symm

theorem copy_pay (hx : p.Face x) (hs : staff.solo i = false)
    {c c' : Voice} (hc : c.label = c'.label) :
    x.snap.copy p.e i c x.sp =
      x.snap.copy p.e i c' x.sp * KC.phase ((c 0 - c' 0 : ℤ) * p.fare i x) := by
  rw [Snap.copy, Snap.copy, ← KC.phase_add]
  refine congrArg KC.phase (sub_eq_iff_eq_add'.mp ?_)
  exact (((spot x.c).charges p.e i x.sp).sub_label hc).trans
    (congrArg (_ * ·) ((hx.payment i).total hs))

theorem fare_bound (hx : p.Face x) (i) : Price (-fee 100000) (p.fare i x) :=
  (price_contract hx.info.posed.w (hx.payment i).mix).mono (by penfee [badged.b])

theorem fare_hol (hx : p.Face x) (hs : staff.solo i = false) (n : ℤ) :
    Hol (fun z => KC.phase (n * p.fare i (x.1,z))) (narrow x.2) := by
  refine phase_gentle ?_ (fun y hy => fare_bound (hx.next hy) i) n
  have hp := ((family x.1).hol (q := x.sp) hx.lit).phases i
  have h : Hol (fun z : Cell => ∑ j, (Point.snap (x.1,z)).phases p.e i z.2.2 j) (broad x.2) :=
    Hol.sum (fun j _ => (hp.comp Hol.id.snd broad_proj).apply j)
  exact h.congr fun _ hy => ((hx.next hy).payment i).total hs

theorem stripped_copy (hx : p.Face x) (i h) :
    Hol (fun z => let y : Point := (x.1,z)
                  y.snap.copy p.e i (voice i h) y.sp / y.snap.rep p.e i h y.sp)
      (narrow x.2) := by
  cases hs : staff.solo i with
  | true =>
    rw [voice_solo hs]
    exact (Hol.const 1).congr fun _ _ => (div_self (KC.phase_ne_zero _)).symm
  | false =>
    refine (fare_hol hx hs (voice i h 0 - h.canon 0)).congr fun y hy => ?_
    symm
    dsimp only
    rw [div_eq_iff (show (Point.snap (x.1,y)).rep _ _ _ _ ≠ 0 from KC.phase_ne_zero _), mul_comm]
    exact (copy_pay (hx.next (narrow_broad hy)) hs
        ((label_voice i h).trans h.label_canon.symm))

theorem stripped_rock (he : I.wing = p.e) (hx : p.Face x) :
    Hol (fun z => rock I (x.1,z) / canon I (x.1,z)) (narrow x.2) := by
  cases I with
  | mask => exact .const (1/1)
  | hard e i h =>
    change e = p.e at he
    subst e
    exact ((stripped_copy hx i h).mul (p.charm_hol i h hx)).congr fun _ _ =>
      div_mul_eq_mul_div ..

/-! ## Carrying -/

def carry (i : Lane) (h k : Label) : ℤ :=
  owing i h + owing i k - owing i (h+k)

def cocycle (I I' I'' : Addr) (x : Point) : KC :=
  rock I x * rock I' x / rock I'' x

theorem cocycle_pay (hx : p.Face x) (hs : staff.solo i = false) (h k) :
    cocycle (.hard p.e i h) (.hard p.e i k) (.hard p.e i (h+k)) x =
      KC.phase (carry i h k * p.fare i x) := by
  refine (div_eq_iff (rock_ne _ _)).mpr ?_
  simp only [rock]
  rw [mul_mul_mul_comm, copy_add, ← charm_add]
  have hc : (voice i h + voice i k).label = (voice i (h+k)).label := by
    simp only [Voice.label_add, label_voice]
  rw [copy_pay hx hs hc]
  simp only [carry, owing, hs, Bool.false_eq_true, ↓reduceIte, Pi.add_apply]
  ac_rfl

theorem fires_cocycle (p : Port) (hh : r.Heard i d h) (hk : r.Heard i d' k) :
    p.Fires 0 (-(carry i h k)) (p.live i)
      (cocycle (.hard p.e i h) (.hard p.e i k) (.hard p.e i (h+k))) := by
  by_cases add : voice i (h+k) = voice i h + voice i k
  · have z : carry i h k = 0 := by
      simp only [carry, owing, add, Pi.add_apply]
      split <;> simp
    rw [z, neg_zero]
    refine (Fires.const 1).congr fun y _ => Eq.symm ((div_eq_one_iff_eq (rock_ne _ _)).mpr ?_)
    simp only [rock]
    rw [mul_mul_mul_comm, copy_add, add, charm_add]
  · have hs : staff.solo i = false := Bool.eq_false_iff.mpr fun e => add (voice_solo_add e hh hk)
    have hp : ¬o.noPay := fun dry => add (voice_dry_add dry hs h k)
    exact ((p.fires_fare i hp _).mono live_pool).congr fun _ hy => (cocycle_pay hy.1 hs h k).symm

theorem fires_merge (he : I.wing = p.e) (hl : License r d I) (hl' : License r d' I')
    (m : Merge I I' I'') :
    p.Fires 0 (-(debt I + debt I' - debt I'')) (aperture I) (cocycle I I' I'') := by
  cases m with
  | mask =>
    simp only [debt, add_zero, sub_self, neg_zero]
    refine (Fires.const 1).congr fun x _ => ?_
    change 1 = rock I x * 1 / rock I x
    rw [mul_one, div_self (rock_ne _ _)]
  | hard e =>
    change e = p.e at he
    subst e
    exact p.fires_cocycle hl.2 hl'.2
  | @cancel e i h k z =>
    change e = p.e at he
    subst e
    have h := p.fires_cocycle hl.2 hl'.2
    have a : owing i 0 = 0 := by simp [owing, voice_zero]
    rw [carry, z, a] at h
    refine h.congr fun x _ => ?_
    rw [cocycle, rock_zero]; rfl

end Port

/-! ## The copper class -/

/-- Envelope: remove the rock. -/
def envelope (I : Addr) (f : Prof) : Prof :=
  printAt fun x => x.see f / rock I x

theorem see_envelope (I f) (x : Point) :
    x.see (envelope I f) = x.see f / rock I x := rfl

theorem recover (I f) (x : Point) :
    x.see (envelope I f) * rock I x = x.see f :=
  div_mul_cancel₀ _ (rock_ne _ _)

theorem Lives.envelope {S} (h : Lives S f) (I) : Lives S (envelope I f) :=
  fun x hx => h x (fun e => hx (by rw [see_envelope, e, zero_div]))

theorem envelope_normal (he : I.wing = p.e) : Hull.IsNormal (envelope I) := by
  have l : Hull.Good (printAt (fun x => (rock I x)⁻¹)) :=
    fun b => (rock_lifts he b).inv fun _ _ => rock_ne _ _
  exact (Hull.normal_mul' l).congr fun _ _ => via_point fun _ => (div_eq_mul_inv ..).symm

theorem lives_stable (S) : Hull.Stable (fun f => Hull.Good f ∧ Lives S f) := by
  have h : Hull.Stable
      (fun f => Hull.Good f ∧ ∀ x : Point, x ∉ S → x.see f = 0) :=
    Hull.stable_good.forall_of_and fun _ =>
      Hull.stable_good.forall_of_and fun _ => Hull.stable_zeroAt ..
  exact h.congr fun _ => and_congr_right fun _ => forall_congr' fun _ => not_imp_comm

namespace Port

structure Coppery (p : Port) (d : Deg) (I : Addr) (f : Prof) : Prop where
  lives : Lives (aperture I) f
  wave : p.Wave d (debt I) (envelope I f)

namespace Coppery

theorem good (h : p.Coppery d I f) (he : I.wing = p.e) : Hull.Good f := by
  have e : envelope I f * printAt (rock I) = f := via_point (recover I f)
  exact e ▸ (Hull.normal_mul' (rock_lifts he)).good h.wave.good

theorem stable (he : I.wing = p.e) (d) : Hull.Stable (p.Coppery d I) := by
  have s := lives_stable (aperture I)
  exact (s.comap (p.wave_stable d (debt I)) ((envelope_normal he).on s)).congr fun _ =>
    ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.good he,h.lives⟩,h.wave⟩⟩

theorem mono {p' : Port} (h : p.Coppery d I f) (hd : d ∈ B.D)
    (ee : p.e = p'.e) (le : p.q ≤ p'.q) : p'.Coppery d I f :=
  ⟨h.lives, h.wave.mono hd ee le⟩

theorem echo (h : p.Coppery d I f) {y} (m : p.Match d x y) (hd : d ∈ B.D)
    (hc : ∀ i, I.lane = some i → ∀ c,
      y.snap.copy I.wing i c y.sp = x.snap.copy I.wing i c x.sp) :
    x.see f = y.see f := by
  rw [← recover I f x, ← recover I f y, m.wave hd h.wave]
  refine congrArg (y.see (envelope I f) * ·) ?_
  cases I
  · simp only [rock, charm_clear _ _ m.veil, mul_one]
    exact (hc _ rfl _).symm
  · rfl

theorem envelope_uniform (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D) (b) :
    UniformZ (fee 100020) ((envelope I f) b) :=
  h.wave.uniform hd (fun x hx => Face.lit (ap_face he (h.lives.envelope I x hx))) b

private theorem uniform_mul (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D)
    (G : Point → KC) {u : ℝ} (hu : fee 100020 ≤ u)
    (hl : ∀ b, Lifts (fun z => G (b,z)))
    (hg : ∀ x, p.Face x → Hol (fun z => G (x.1,z)) (disc u x.2))
    (e : ∀ x : Point, x.see (envelope I f) * G x = x.see g)
    (b) : UniformZ u (g b) := by
  have e' : envelope I f * printAt G = g := via_point e
  rw [← e']
  have w := (h.envelope_uniform he hd b).mono' hu
  refine ⟨w.lifts.mul (hl b), fun z => ?_⟩
  by_cases ha : ∃ y ∈ disc u z, envelope I f b y ≠ 0
  · obtain ⟨y,hy,hne⟩ := ha
    rw [← disc_eq hy]
    exact (w.hol y).mul (hg (b,y) (ap_face he (h.lives.envelope I (b,y) hne)))
  · push Not at ha
    exact (Hol.const 0).congr fun y hy => by
      change 0 = envelope I f b y * _
      rw [ha y hy, zero_mul]

theorem uniform (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D) (b) :
    UniformZ (fee 400010) (f b) :=
  h.uniform_mul he hd (rock I) (by penfee []) (rock_lifts he)
    (fun _ => rock_hol he) (recover I f) b

theorem strip_uniform (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D) (b) :
    UniformZ (fee 100080) ((strip r I f) b) :=
  h.uniform_mul he hd (fun x => rock I x / canon I x) (by penfee [])
    (fun a => (rock_lifts he a).div (canon_lifts I a) (fun _ _ => rep_ne r I _ _))
    (fun _ hx => (stripped_rock he hx).mono (disc_anti (by penfee [])))
    (fun x => by rw [← mul_div_assoc, recover]; rfl) b

/-! ## Multiplication -/

theorem by_fires (h : p.Coppery d I f)
    (k : p.Fires d' 0 (aperture I) (fun x => x.see g)) (hd : d'+d ∈ B.D) :
    p.Coppery (d'+d) I (g*f) := by
  rw [add_comm] at hd ⊢
  rw [mul_comm]
  have w := k.apply h.wave (h.lives.envelope I) hd
  rw [add_zero] at w
  exact ⟨h.lives.mul g, w.congr fun _ => div_mul_eq_mul_div ..⟩

theorem by_coeff (h : p.Coppery d I f)
    (k : p.Fires 0 0 (aperture I) (fun x => x.see g)) (hd : d ∈ B.D) :
    p.Coppery d I (g*f) := by
  simpa only [zero_add] using h.by_fires k (by rwa [zero_add])

theorem mul (h : p.Coppery d I f) (k : p.Coppery d' I' g)
    (hd : d+d' ∈ B.D)
    (he : I.wing = p.e) (hl : License r d I) (hl' : License r d' I')
    (m : Merge I I' I'') :
    p.Coppery (d+d') I'' (f*g) := by
  refine ⟨(h.lives.mul g).mono fun _ hx => (m.follow hx).2, ?_⟩
  have w := (fires_merge he hl hl' m).apply (h.wave.mul k.wave hd)
    ((h.lives.envelope I).mul _) (by rwa [add_zero])
  rw [add_zero, ← sub_eq_add_neg, sub_sub_cancel] at w
  refine w.congr fun x => ?_
  change x.see (envelope I f) * x.see (envelope I' g) * cocycle I I' I'' x = _
  rw [cocycle, ← mul_div_assoc, mul_mul_mul_comm, recover, recover]
  rfl

end Coppery

theorem mask_iff (p : Port) :
    p.Coppery d (.mask p.e) f ↔ Lives p.face f ∧ p.Wave d 0 f := by
  have e : envelope (.mask p.e) f = f := via_point fun _ => div_one _
  exact ⟨fun h => ⟨h.lives, e ▸ h.wave⟩, fun h => ⟨h.1,by rw [e]; exact h.2⟩⟩

/-! ## The seed -/

variable (p) (n : PenNib) (j : Bool → ℕ) (P : Jar)

theorem base_scalar (he : n.wing = p.e) (x : Point) :
    x.snap.baseScalar n.wing n.lane n.label 0 x.sp =
      canon n.address x * p.glow n.lane x := by
  rw [Snap.baseScalar, dotProduct_zero, KC.wave_zero, one_mul, KC.ofK_mul, KC.ofK_mul]
  refine congrArg₂ (· * ·) rfl ?_
  rw [he]; rfl

theorem nib_vertex : n.label.Vertex := by
  refine ⟨_,_,?_,rfl⟩
  cases n.neg <;> decide

theorem nib_debt (hl : License r d n.address) (hd : d ∈ B.D) :
    debt n.address = spinDebt n := by
  change owing n.lane n.label = _
  rw [owing, voice_vertex hd hl.2 (nib_vertex n), Nib.label, Label.canon_single]
  by_cases hi : n.i = 0 <;> cases hs : staff.solo n.lane <;>
    simp [spinDebt, Nib.solo, Voice.single, hs, hi, @eq_comm _ 0 n.i]

theorem coppery_seed (he : n.wing = p.e) (hp : Permit P) (hj : n.Takes j)
    (hd : n.degree r.stamp j ∈ B.D) :
    p.Coppery (n.degree r.stamp j) n.address (seed r n j P) := by
  have hl : License r (n.degree r.stamp j) n.address := License.nib hj
  have v : ¬n.address.Virtual := fun h => h (nib_vertex n)
  have read (x : Point) :
      x.see (seed r n j P) = p.ignite n j P x * rock n.address x := by
    let s := signet n.wing n.lane x
    have a : s = p.glyph n.lane x := by unfold s; rw [he]
    rw [rock_of_vertex v hl hd]
    change (s.dial (fog x) n r.drum * s.extra (fog x) n (P x.c x.θ) j) *
      x.snap.baseScalar n.wing n.lane n.label 0 x.sp =
      _ * (_ * s.twist (fog x) n.lane n.wing n.label)
    rw [p.base_scalar n he, a, ← modulate_twist, ignite]
    ac_rfl
  constructor
  · intro x hx
    rw [read] at hx
    change x.snap.live n.wing n.lane x.sp
    rw [he]
    exact p.ignite_live n j (left_ne_zero_of_mul hx)
  · rw [nib_debt n hl hd]
    exact (p.wave_ignite n j he hp hd).congr fun x =>
      ((div_eq_iff (rock_ne _ _)).mpr (read x)).symm

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend
