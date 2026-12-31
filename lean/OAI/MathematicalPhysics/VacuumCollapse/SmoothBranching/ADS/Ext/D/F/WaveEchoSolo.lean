module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoPedestal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Single-leaf estimates

Kinematics for a primary D or E leaf and its harmonics. Coordinates and
acronyms as in ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

namespace Chance

theorem meet_scale (c : Chance) (z : Place) (t : K) (X : KV 4) :
    c.meet z (t • X) (t • X) = t * (t * c.meet z X X) := by
  unfold meet sharp
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  rfl

theorem Aimed.of_scale {c : Chance} {z : Place} {X : KV 4} {q} {t : K} {d}
    (ht : ExactPrice q t) (h : Price (0.3 * c.db) (X - c.head z d)) :
    c.Aimed z (t • X) d q :=
  ⟨_, ht, by rw [← smul_sub]; exact ht.price.smul h⟩

end Chance

omit [Request] [Design] [Forecast] in
theorem Rivets.harmonic {q : ℝ} {n : ℤ} {t : K} (hn : n ≠ 0) (ht : ExactPrice q t) :
    ExactPrice q (n * t) :=
  zero_add q ▸ ((Shadows.intCast n).exactPrice (Int.cast_ne_zero.mpr hn)).mul ht

namespace Gateway
open scoped XPay

/-- Layout with the foundry and glider inputs, before rig estimates. -/
structure Sturdy (f : Gateway) : Prop where
  valid : f.c.Valid
  won : f.Won
  geometry : Glider.Geometry f
  rock : f.c.Rock

theorem Usable.sturdy {f : Gateway} (u : f.Usable) : f.Sturdy :=
  ⟨u.valid, u.won, u.geometry, u.rig.rock⟩

abbrev eeKey (f : Gateway) (i : f.Carrier) := RoadRates.price ((f.front i).tempo f.c)

namespace Sturdy
variable {f : Gateway} (s : f.Sturdy) {z : Place} {i : f.Carrier}
include s

theorem pillar [MeridianTheory] (hz : z ∈ f.c.rock) : f.c.Pillar z := s.valid.pillar hz

theorem note_sound (i) : (f.front i).Sound f.c := s.won.orchestra.valid i

theorem note_tempo (i) : ExactPrice (f.eeKey i) ((f.front i).tempo f.c) :=
  RoadRates.exact_price (Front.tempo_ne (s.note_sound i))

variable [ArcTheory]

theorem note_rule (he : f.NoteStage i z) (n : ℤ) {u} (hu : tailXY u = z.2) :
    f.road.momentum (.note i n) z =
      ((n : K) * (f.front i).tempo f.c) • (f.front i).cone f.c u := by
  rw [(s.won.note_solo he).bridge n hu, mul_smul, Front.tempo_cone (s.note_sound i),
    Int.cast_smul_eq_zsmul]

variable [MeridianTheory]

theorem note_sized (i) : (f.front i).Sized f.c := s.won.sized s.valid i

theorem ee_mem (i) : f.eeKey i ∈ f.c.eKeys :=
  ⟨(by xpay f.c.y.pos [] : -f.c.ω - 0.41 * f.c.db ≤
      -f.c.ω - 0.4 * f.c.db - 3 * geo f.c.y).trans
    ((s.note_sized i).tempo_price.le (s.note_tempo i).low),
   ((s.note_tempo i).price.le (s.note_sized i).tempo_low).trans (by xpay f.c.y.pos [])⟩

variable {n : ℤ}

theorem note_aimed (he : f.NoteStage i z) (hn : n ≠ 0) :
    f.c.Aimed z (f.road.momentum (.note i n) z) false (f.eeKey i) := by
  rw [s.note_rule he n (u := mid z) rfl]
  exact .of_scale (Rivets.harmonic hn (s.note_tempo i))
    (((s.note_sized i).heading he).mono (by xpay f.c.y.pos []))

theorem note_dp (he : f.NoteStage i z) (hn : n ≠ 0) (j) :
    Price (f.eeKey i - f.c.flagFee) (f.c.dp j (f.road.momentum (.note i n)) z) := by
  refine Rivets.dp_fee ((s.won.note_solo he).wide n) (fun x hx => ?_) _ _
  have he' : f.NoteStage i x := he.move (High.price hx)
  exact (s.note_aimed he' hn).price (s.pillar he'.1)

theorem railsE (he : f.NoteStage i z) : f.RailsE i (f.eeKey i) z where
  toSolo := s.won.note_solo he
  ray n {_} hu := by rw [Road.tempo_note]; exact s.note_rule he n hu
  note {n} hn := by
    have t := Rivets.harmonic hn (s.note_tempo i)
    have r := (s.note_sound i).ray (u := mid z) he
    have e := s.note_rule he n (u := mid z) rfl
    constructor
    · exact Chance.base_of (s.pillar he.1) (s.note_aimed he hn) fun j =>
        (s.note_dp he hn j).mono (sub_le_sub_left (by simp; xpay f.c.y.pos []) _)
    · change Price _ (f.c.meet z _ _)
      rw [e, Chance.meet_scale, mul_assoc (n : K) _ (f.c.meet ..)]
      exact (t.price.mul ((Price.intCast n).mul r.defect)).mono
        (by xpay f.c.y.pos [And.intro (s.ee_mem i).1 (s.ee_mem i).2])
    · rw [e, Pi.smul_apply, (s.note_sound i).cone_pitch he]
      exact t.mul (s.note_sound i).pitch
    · rw [e, Matrix.mulVec_smul]
      exact t.mul r.transverse

end Sturdy

/-! ## Individual D ray -/

abbrev dTime (f : Gateway) (l : f.Leaf) := (f.arrow l).chirp.tempo f.c

/-- Normalize the momentum by the time frequency. -/
def pulse (f : Gateway) (l : f.Leaf) : Chance.Covector :=
  fun x => (f.dTime l)⁻¹ • f.dAtom l x

namespace Sturdy
variable {f : Gateway} (s : f.Sturdy) {z : Place} {l : f.Leaf}
include s

theorem time_fee (l) : ExactPrice (-f.c.Hfreq) (f.dTime l) := by
  have e : ExactPrice (-f.c.Hfreq) f.c.brass := ExactPrice.mon _
  simpa only [div_mul_cancel₀ _ e.low.ne_zero, zero_add] using
    (s.won.rays l).tempo.mul e

theorem atom_eq (l z) : f.dAtom l z = f.dTime l • f.pulse l z :=
  (smul_inv_smul₀ (s.time_fee l).low.ne_zero _).symm

theorem pilot (hd : f.BeamStage l z) : (f.arrow l).Pilot f.c (mid z) :=
  ((s.won.rays l).here le_rfl hd).pilot _ rfl

theorem d_rock (hd : f.BeamStage l z) : z ∈ f.c.rock :=
  ((s.won.rays l).here le_rfl hd).depth.mono (by xpay f.c.y.pos [])

theorem near_beam (hd : f.BeamStage l z) : ∀ᶠ x in nhdsZ z, f.BeamStage l x := by
  have e : NearZ z (Set.univ ×ˢ f.dCell z) := .prod .univ Won.near_dCell
  filter_upwards [mem_nhdsZ.mpr e] with _ hx using s.won.tube_move le_rfl hx.2 hd

variable [ArcTheory]

theorem pulse_ray (hd : f.BeamStage l z) {u} (hu : tailXY u = z.2) :
    f.pulse l z = (f.arrow l).p f.c u := by
  rw [pulse, s.won.dAtom_bridge hd hu]; rfl

theorem pulse_null (hd : f.BeamStage l z) :
    f.c.meet z (f.pulse l z) (f.pulse l z) = 0 := by
  rw [s.pulse_ray hd (u := mid z) rfl]
  exact (s.pilot hd).null

theorem pulse_head (hd : f.BeamStage l z) :
    Price (0.13 * f.c.ω) (f.pulse l z - f.c.head z true) := by
  rw [s.pulse_ray hd (u := mid z) rfl]
  exact (s.pilot hd).heading

theorem pulse_hol (hd : f.BeamStage l z) : HolAt (f.pulse l) z :=
  (HolAt.const _).smul ((s.won.dAtom_hol hd).atZ (.prod .univ Won.near_dCell))

theorem pulse_wide (hd : f.BeamStage l z) :
    Hol (f.pulse l) (Set.univ ×ˢ f.dCell z) :=
  (Hol.const _).smul (s.won.dAtom_hol hd)

theorem pulse_line (hd : f.BeamStage l z) (i : Fin 4) :
    ∀ᶠ t in nhdsZ (0 : K), f.pulse l (z + t • f.c.velocity i) =
      (f.arrow l).p f.c (mid z + t • Pi.single i 1) := by
  filter_upwards [(limZ_line z (f.c.velocity i)).tendsto.eventually (s.near_beam hd)]
    with _ ht using s.pulse_ray ht rfl

theorem pulse_dp (hd : f.BeamStage l z) (i) :
    Price (-0.02 * f.c.ω) (f.c.dp i (f.pulse l) z) := by
  rw [Chance.dp, difZ_congr_line (s.pulse_line hd i)]
  apply (s.pilot hd).hess
  intro j; rw [Pi.single_apply]; split <;> zprice []

theorem pulse_symm (hd : f.BeamStage l z) (i j) :
    f.c.dp i (f.pulse l) z j = f.c.dp j (f.pulse l) z i := by
  have h := Chirp.phase_at (u := mid z)
    ((s.won.d_space hd).atZ Won.near_dCell) f.c 0
  let F := (f.arrow l).chirp.phase f.c 0
  have e i j : f.c.dp i (f.pulse l) z j =
      (f.dTime l)⁻¹ • difZ (fun u => difZ F u (Pi.single j 1)) (mid z) (Pi.single i 1) := by
    rw [Chance.dp, ← (s.pulse_hol hd).difZ_apply,
      ← (h.holAt_difZ_const _).difZ_const_smul]
    refine difZ_congr_line ((s.pulse_line hd i).mono fun t ht => ?_)
    rw [ht]; rfl
  rw [e, e, h.difZ_comm]

theorem beam_rule (hd : f.BeamStage l z) (n : ℤ) :
    f.road.momentum (.beam l n) z = ((n : K) * f.dTime l) • f.pulse l z := by
  rw [s.won.d_atom hd, mul_smul, ← s.atom_eq, Int.cast_smul_eq_zsmul]

theorem beam_dp (hd : f.BeamStage l z) (n : ℤ) (i) :
    Price (-f.c.Hfreq + (-0.02 * f.c.ω)) (f.c.dp i (f.road.momentum (.beam l n)) z) := by
  have e : f.road.momentum (.beam l n) =ᶠ[nhdsZ z]
      (fun x => ((n : K) * f.dTime l) • f.pulse l x) :=
    (s.near_beam hd).mono fun _ hx => s.beam_rule hx n
  have p := (Price.intCast n).mul (s.time_fee l).price
  rw [zero_add] at p
  rw [Chance.dp, difZ_congr e, (s.pulse_hol hd).difZ_const_smul]
  exact p.smul (s.pulse_dp hd i)

theorem atom_dp (hd : f.BeamStage l z) (i) :
    Price (-f.c.Hfreq + (-0.02 * f.c.ω)) (f.c.dp i (f.dAtom l) z) := by
  rw [← momentum_beam]; exact s.beam_dp hd 1 i

variable [MeridianTheory]

theorem railsD (hd : f.BeamStage l z) : f.RailsD l z where
  toSolo := s.won.beam_solo hd
  ray n {_} hu := by rw [s.beam_rule hd, s.pulse_ray hd hu, Road.tempo_beam]
  beam {n} hn := by
    constructor
    · refine Chance.base_of (s.pillar (s.d_rock hd)) ?_ (fun i =>
        (s.beam_dp hd n i).mono (by simp; xpay f.c.y.pos []))
      rw [s.beam_rule hd]
      exact .of_scale (Rivets.harmonic hn (s.time_fee l))
        ((s.pulse_head hd).mono (by xpay f.c.y.pos []))
    · change f.c.meet z _ _ = 0
      rw [s.beam_rule hd, Chance.meet_scale, s.pulse_null hd, mul_zero, mul_zero]
    · exact fun i => (s.beam_dp hd n i).mono (by xpay f.c.y.pos [])

end Sturdy

/-! ## D and E sums separately -/

abbrev dBeat (f : Gateway) (ℓ : f.register.Label) := ℓ.D.dot f.dTime
abbrev ddKey (f : Gateway) (ℓ : f.register.Label) := RoadRates.price (f.dBeat ℓ)

variable {f : Gateway} {z : Place} {ℓ : f.register.Label} {l : f.Leaf} {i : f.Carrier}
  {n : ℤ}

theorem dBeat_energy : f.dBeat ℓ = f.c.brass * f.energy ℓ.D := by
  rw [energy, ← smul_eq_mul, Rivets.sum_smul]
  exact Word.dot_congr _ fun _ _ => (mul_div_cancel₀ _ (mon_pos _).ne').symm

theorem RigStage.d_stage (h : f.RigStage ℓ z) (e : ℓ.D = Finsupp.single l n) (hd : ℓ.D ≠ 0) :
    n ≠ 0 ∧ f.BeamStage l z := by
  have a : n ≠ 0 := by rintro rfl; exact hd (by simpa using e)
  exact ⟨a, h.live.tube (by simpa [e])⟩

theorem near_hood : f.road.hood .glow z ∈ nhdsZ z :=
  mem_nhdsZ.mpr (.prod (.disc ..) Won.near_dCell)

namespace Sturdy
variable (s : f.Sturdy) (h : f.RigStage ℓ z)
include s h

theorem cleared (hd : ℓ.D ≠ 0) :
    Low (0.075 * f.c.ω) (f.energy ℓ.D) ∧
    (ℓ.OneLeaf ∨ Low (0.402 * f.c.ω) (f.interval (mid z) ℓ.D)) :=
  s.won.clear _ _ _ hd h.live.clear (ℓ.size_D.trans (h.length s.won))
    fun _ hl => ⟨h.live.tube hl, fun _ => h.live.coupon hl⟩

theorem dBeat_low (hd : ℓ.D ≠ 0) :
    Low (-f.c.Hfreq + 0.075 * f.c.ω) (f.dBeat ℓ) := by
  rw [dBeat_energy]
  exact (ExactPrice.mon _).low.mul (s.cleared h hd).1

theorem dBeat_fee (hd : ℓ.D ≠ 0) : ExactPrice (f.ddKey ℓ) (f.dBeat ℓ) :=
  RoadRates.exact_price (s.dBeat_low h hd).ne_zero

theorem dd_mem (hd : ℓ.D ≠ 0) : f.ddKey ℓ ∈ f.c.dKeys := by
  have e : Price (-f.c.Hfreq) (f.dBeat ℓ) :=
    Rivets.price_sum _ fun l _ => (s.time_fee l).price
  exact ⟨e.le (s.dBeat_fee h hd).low, (s.dBeat_fee h hd).price.le (s.dBeat_low h hd)⟩

theorem dd_one (hd : ℓ.D ≠ 0) (ho : ℓ.OneLeaf) : f.ddKey ℓ = -f.c.Hfreq := by
  have e : ExactPrice (-f.c.Hfreq) (f.dBeat ℓ) := by
    obtain ⟨l, n, a⟩ := ho
    rw [dBeat, a, Word.single_dot, zsmul_eq_mul]
    exact Rivets.harmonic (h.d_stage a hd).1 (s.time_fee l)
  exact ((s.dBeat_fee h hd).price.le e.low).antisymm (e.price.le (s.dBeat_fee h hd).low)

theorem e_stage (hn : n ≠ 0) (a : ℓ.E = Finsupp.single i n) : f.NoteStage i z :=
  (h.wake s.won).e i (by simpa [a])

theorem move {x} (hx : x ∈ f.road.hood .glow z) : f.RigStage ℓ x :=
  h.move s.won s.valid hx

theorem near : ∀ᶠ x in nhdsZ z, f.RigStage ℓ x := by
  filter_upwards [near_hood] with x hx using s.move h hx

variable [ArcTheory]

theorem dSum_hol : HolAt (f.dSum ℓ.D) z :=
  (Rivets.hol_sum _ fun _ hl => s.won.dAtom_hol (h.live.tube hl)).atZ
    (.prod .univ Won.near_dCell)

theorem eSum_hol : HolAt (f.eSum ℓ.E) z :=
  (Rivets.hol_sum _ fun _ hi => s.won.eAtom_hol ((h.wake s.won).e _ hi)).atZ
    (.prod .univ (.disc ..))

theorem dSum_one (hd : ℓ.D ≠ 0) (a : ℓ.D = Finsupp.single l n) :
    f.dSum ℓ.D z = f.road.momentum (.beam l n) z := by
  rw [dSum, a, Word.single_dot, s.won.d_atom (h.d_stage a hd).2]

theorem eSum_one (hn : n ≠ 0) (a : ℓ.E = Finsupp.single i n) :
    f.eSum ℓ.E z = f.road.momentum (.note i n) z := by
  rw [eSum, a, Word.single_dot, s.won.e_atom (s.e_stage h hn a)]

theorem dSum_aimed (hd : ℓ.D ≠ 0) : f.c.Aimed z (f.dSum ℓ.D z) true (f.ddKey ℓ) := by
  refine ⟨_, s.dBeat_fee h hd, ?_⟩
  rw [dSum, dBeat, Rivets.sum_smul', Rivets.sum_sub]
  have q := s.dd_mem h hd
  refine Rivets.price_sum _ fun l hl => ?_
  rw [s.atom_eq, ← smul_sub]
  exact ((s.time_fee l).price.smul (s.pulse_head (h.live.tube hl))).mono
    (by xpay f.c.y.pos [And.intro q.1 q.2])

theorem dSum_dp (j) : Price (-f.c.Hfreq + (-0.02 * f.c.ω)) (f.c.dp j (f.dSum ℓ.D) z) := by
  have e : f.dSum ℓ.D = fun x => ∑ l ∈ ℓ.D.support, (ℓ.D l : K) • f.dAtom l x := by
    simp only [Int.cast_smul_eq_zsmul]; rfl
  have hol l (hl : l ∈ ℓ.D.support) : HolAt (f.dAtom l) z :=
    (s.won.dAtom_hol (h.live.tube (Finsupp.mem_support_iff.mp hl))).atZ
      (.prod .univ Won.near_dCell)
  rw [Chance.dp, e, HolAt.difZ_sum (fun l hl => (HolAt.const _).smul (hol l hl))]
  refine Price.sum fun l hl => ?_
  rw [(hol l hl).difZ_const_smul]
  exact ((Price.intCast _).smul (s.atom_dp (h.live.tube (Finsupp.mem_support_iff.mp hl)) j)).mono
    (zero_add _).symm.le

variable [MeridianTheory]

theorem dSum_one_null (hd : ℓ.D ≠ 0) (ho : ℓ.OneLeaf) : f.c.square (f.dSum ℓ.D) z = 0 := by
  obtain ⟨_, _, a⟩ := ho
  obtain ⟨hn, hl⟩ := h.d_stage a hd
  rw [Chance.square, s.dSum_one h hd a]
  exact ((s.railsD hl).beam hn).null

theorem eSum_aimed (hn : n ≠ 0) (a : ℓ.E = Finsupp.single i n) :
    f.c.Aimed z (f.eSum ℓ.E z) false (f.eeKey i) := by
  rw [s.eSum_one h hn a]; exact s.note_aimed (s.e_stage h hn a) hn

theorem eSum_dp (j) : Price (-1.001 * f.c.ω) (f.c.dp j (f.eSum ℓ.E) z) := by
  by_cases he : ℓ.E = 0
  · rw [he, eSum_zero, Chance.dp]
    change Price _ (difZ (fun _ => 0) _ _)
    rw [difZ_const]
    exact .zero
  obtain ⟨i, n, hn, hi, a⟩ := h.e_leaf s.won he
  have e : f.eSum ℓ.E =ᶠ[nhdsZ z] f.road.momentum (.note i n) :=
    (s.near h).mono fun _ hx => s.eSum_one hx hn a
  have q := s.ee_mem i
  rw [Chance.dp, difZ_congr e]
  exact (s.note_dp hi hn j).mono (by xpay f.c.y.pos [And.intro q.1 q.2])

theorem eSum_price : Price (-f.c.ω - 0.41 * f.c.db) (f.eSum ℓ.E z) := by
  by_cases he : ℓ.E = 0
  · rw [he, eSum_zero]; exact .zero
  obtain ⟨i, n, hn, -, a⟩ := h.e_leaf s.won he
  exact ((s.eSum_aimed h hn a).price (s.pillar h.rock)).mono (s.ee_mem i).1

theorem eSum_defect (he : ℓ.E ≠ 0) : Price (-1.0011 * f.c.ω) (f.c.square (f.eSum ℓ.E) z) := by
  obtain ⟨_, _, hn, hi, a⟩ := h.e_leaf s.won he
  rw [Chance.square, s.eSum_one h hn a]
  exact ((s.railsE hi).note hn).defect

end Sturdy
end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
