module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Channel.Pointwise

/-!
# Paying for the report

Given a ventilation system and rig, here we **construct**
the two atmosphere stages and pay their costs, establishing
the report rules and checking two additional interfaces:
chronology in Main (`Stage`), and visual gloss in Minus (`Glints`).

For the construction we use the tape calculus (`Pointwise`).

-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
section
variable [Scale] [p : Params]

namespace Channel
open RegularStages

open Vent Basin Read
open FrameRegistration (FieldsAt stepFee lookFeed Tm)
open FrameRegistration.Mask (cut)

abbrev knob := Depot.of FieldsAt
abbrev vel (b : Basin) := Depot.of b.Vel
abbrev site := Depot.of Position
abbrev reed := Depot.of Reed

omit [Scale] in
lemma cap_u (q) : cap q ≤ U :=
  Real.exp_le_exp.mpr ((inv_le_one_of_one_le₀ (Budget.one_le_B q)).trans (Budget.one_le_vp _))

/-! ## Regular sector as a linear gate -/

lemma Tape.regular [Vent] [Law] {X m F D} (h : Tape X knob m F D) (a b) :
    Tape X (vel b) (m + 1) (fun x t => reg a b (F x t)) (fun x d t => reg a b (D x d t)) :=
  h.clm _ _ (Law.ni_reg a b) ((Law.reg_norm a b).trans (cap_u _))

/-! ## Minus and low velocity -/

lemma resize_norm [HarmColShift] : ‖resizeMinus‖ ≤ 1 := by
  have eq : rMinus / HarmonicTransfer.Rc = (cpowN (p.S 1048))⁻¹ := by
    rw [rMinus, div_right_comm, div_self (cpowN_pos _).ne', one_div]
  apply VJet.norm_cscale_le_one
  rw [eq, norm_inv, norm_cpowN]
  exact inv_le_one_of_one_le₀ (Real.one_le_exp (p.S_pos _).le)

lemma resize_ni [HarmColShift] : NearlyInternal resizeMinus :=
  ⟨fun i j => VJet.scale (reprSeq (rMinus / HarmonicTransfer.Rc) i) j,
    fun _ _ _ => VJet.represents_cscale (represents_reprSeq _)⟩

section

variable [Vent] [Law] [Rig] [Rig.Ready]

lemma minus [HarmColShift] : Tape Black (vel fog) 2 black (fun _ => dBlack) := by
  have h := (((Cheap.id Black).fst.tape knob).clm knob resizeMinus
    resize_ni (resize_norm.trans one_le)).sub
      ((Tape.const _ _ _ (Rig.Ready.fog_norm.trans (cap_u _))).mono (by decide))
  exact (h.regular .minus fog).congr (fun _ _ => rfl) (fun _ _ _ => by rw [sub_zero]; rfl)

lemma narrow (b : Basin) :
    Tape Blue (vel b) 1 (fun x t => reg .narrow b (x.1.1.1 t - Rig.narrowBase t))
      (fun _ d t => reg .narrow b (d.1.1.1 t)) := by
  have h := ((Cheap.id Blue).fst.fst.fst.tape knob).sub
    (Tape.const _ _ _ (Rig.Ready.narrow_norm.trans (cap_u _)))
  exact (h.regular .narrow b).congr (fun _ _ => rfl) (fun _ _ _ => by rw [sub_zero]; rfl)

lemma stage_low : Tape Blue (vel low) 1 blue (fun _ => dBlue) :=
  (narrow low).add (((Cheap.id Blue).snd.fst.tape (vel low)).mono (by decide))

lemma earliest :
    Tape Blue (vel low) 1 (fun x t => Rig.seed t + blue x t) (fun _ => dBlue) := by
  have k := Tape.const Blue (vel low) _ (Rig.Ready.seed_norm.trans (cap_u _))
  exact ((k.mono (by decide)).add stage_low).congr (fun _ _ => rfl) (fun _ _ _ => zero_add _)

end

section

/-- Only the pre-one part is read in the report formula. -/
lemma mix_tape : ∃ f : MCad 𝓡, ‖f‖ ≤ 1 ∧ ∀ t : FrameRegistration.Tm, t < 1 → f t = mix t.col := by
  have k := MCad.ofCurve_apply (a := 0) (b := 1) (MixLaw.reg.ni.mono (subset_univ _))
  refine ⟨_, MCad.norm_le fun _ => by rw [k]; exact MixLaw.norm _, fun t ht => ?_⟩
  have z : (0 : Hyper ℝ).Moderate := Hyper.moderate_std (0 : ℝ)
  have o : (1 : Hyper ℝ).Moderate := Hyper.moderate_std (1 : ℝ)
  rw [k, Hyper.clipCol, max_eq_right zero_le_one, min_eq_left zero_le_one]
  split
  · rename_i h
    rw [min_eq_right (max_le zero_le_one
      ((h.col_le o ht.le).trans_eq Hyper.col_one))]
    rcases le_total 0 t.col with l|l
    · rw [max_eq_right l]
    · have hn : 0 ≤ narrowEnd := le_trans (by norm_num) MixLaw.times.1.le
      rw [max_eq_left l, MixLaw.narrow hn, MixLaw.narrow (l.trans hn)]
  · rename_i h
    have he : t ≤ 0 := le_of_not_gt fun l => h (z.between o l.le ht.le)
    rw [ite_eq_left he, Hyper.col_eq_zero h]

/-! ## High velocity -/

lemma unity : Tape Blue real 0 (fun _ _ => 1) (fun _ _ _ => 0) :=
  (Cheap.const (Y := real.cell) (y := 1) (by simpa using one_le)).hold real

lemma rate_air :
    Tape Blue real 0 (fun x t => x.1.2.1.1 t) (fun _ d t => d.1.2.1.1 t) :=
  (Cheap.id Blue).fst.snd.fst.fst.tape real

abbrev k (x : Blue.X) (t : Tm) := lookFeed x.1 t

variable [Vent] [Law]

lemma wide :
    Tape Blue (vel high) 1 (fun x t => reg .wide high (k x t).1.2)
      (fun _ d t => reg .wide high (k d t).1.2) :=
  ((Cheap.id Blue).fst.fst.snd.tape knob).regular .wide high

variable [HarmonicTransfer.FarApart]

omit [Scale] [Vent] [Law] in
lemma bill_u : bill ≤ U ^ 1 := by
  rw [pow_one]
  exact Real.exp_le_exp.mpr (by separate)

lemma bend_gate : Cheap 1 1 bend where
  reg := Law.bend_reg.mono bill_u
  ok _ := trivial
  fee _ := ((Law.stem_norm _).trans bill_u).trans (pow_le_pow_right₀ one_le (by decide))

omit [Vent] [Law] [HarmonicTransfer.FarApart] in
lemma sound_bi : Arrow.Bi reed.cell knob.cell (vel high).cell (fun x => soundboard x) 1 := by
  refine Arrow.bi_clm (A := reed.cell) (B := knob.cell) (C := (vel high).cell)
     soundboard le_rfl ni_soundboard ?_
  exact soundboard.opNorm_le_bound zero_le_one fun _ =>
    (norm_actCLM ..).trans_le (one_mul _).symm.le

lemma tardy :
    Tape Blue (vel high) 3 (fun x t => late (k x t))
      (fun x d t => dLate (k x t) (k d t)) := by
  have h := (Cheap.id Blue).fst.snd.snd
  have seat : Tape Blue site 0 (fun x t => position (k x t))
      (fun _ d t => position (k d t)) :=
    (h.snd.snd.hold real).pair (h.fst.tape (Depot.of AsymptoticVector3))
  have knob' : Tape Blue knob 1 (fun x t => j (k x t)) (fun _ d t => j (k d t)) :=
    (h.snd.fst.tape knob).mono (by decide)
  have lift := (seat.through (B := reed) bend_gate fun _ =>
    ⟨_, _, Law.bend_reg, fun _ => trivial⟩).bil knob' sound_bi
  refine ((wide.mono (by decide)).add lift).congr (fun _ _ => rfl) ?_
  intro x d t
  rw [dLate, add_assoc, move_apply, add_comm (pole _ _)]
  rfl

lemma endgame :
    Tape Blue (vel high) 7
      (fun x t => (1 + rate (k x t)) • late (k x t))
      (fun x d t => (1 + rate (k x t)) • dLate (k x t) (k d t) +
        rate (k d t) • late (k x t)) :=
  (((unity.add rate_air).mono (by decide)).smul tardy).congr (fun _ _ => rfl)
    (fun _ _ _ => by rw [zero_add]; exact add_comm _ _)

variable [Rig] [Rig.Ready]

lemma prewall :
    Tape Blue (vel high) 7 (fun x t => line t (k x t))
      (fun x d t => dLine t (k x t) (k d t)) := by
  obtain ⟨f, hf, e⟩ := mix_tape
  have a := Tape.const Blue real f (hf.trans one_le)
  have b := ((a.mono (by decide)).smul (narrow high)).add
    (((unity.sub a).mono (by decide)).smul wide)
  refine ((b.mono (by decide)).splice endgame 1).congr ?_ ?_
  · intro x t
    unfold line
    split
    · rw [e _ ‹_›]; rfl
    · rfl
  · intro x d t
    unfold dLine
    split
    · rw [e _ ‹_›, sub_zero, zero_smul, zero_smul, zero_add, zero_add]; rfl
    · rfl

lemma highest :
    Tape Blue (vel high) 7
      (fun x t => line t (lookFeed x.1 t) + x.2.2 t)
      (fun x d t => dLine t (lookFeed x.1 t) (lookFeed d.1 t) + d.2.2 t) :=
  prewall.add (((Cheap.id Blue).snd.snd.tape (vel high)).mono (by decide))

end

/-! ## Assembly and final qualification -/

abbrev budget := Budget.fee 929.4
abbrev order : ℕ := 1000000

variable [HarmonicTransfer.FarApart] {X Y : VS}

section
omit [Scale]

lemma big : U ^ 7 ≤ budget := by
  unfold U Budget.fee
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by separate)

omit [HarmonicTransfer.FarApart] in
lemma tiny : budget⁻¹ < 1 := inv_lt_one_of_one_lt₀
  (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (Budget.one_le_vp _)))

lemma quiet : U ^ 7 * budget⁻¹ ≤ calm := by
  unfold U budget Budget.fee
  rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by separate)

lemma sound_price (b : Basin) : b.pot order ≤ U :=
  Real.exp_le_exp.mpr (by cases b <;> separate)

end

def limit (f : X ⇝ Y) (P : X.X → Prop) : X ⇝ Y :=
  { f with Ok := fun x => ‖x‖ ≤ U ∧ P x }

omit [HarmonicTransfer.FarApart] in
lemma Cheap.admitted {n} {f : X ⇝ Y} (h : Cheap 1 n f) {x} (hx : ‖x‖ ≤ U) : f.Ok x :=
  h.ok (hx.trans_eq (pow_one _).symm)

lemma Cheap.finish {f : X ⇝ Y} (h : Cheap 1 7 f) (P : X.X → Prop)
    (safe : ∀ {x y}, ‖x‖ ≤ U → ‖y - x‖ ≤ budget⁻¹ → P x → P y) :
    (limit f P).Reg budget :=
  (h.reg.mono big).withGate _ (fun hx => h.admitted hx.1) fun hx hy =>
    ⟨um_stay hx.1 (hy.trans (tiny.le.trans one_le)), safe hx.1 hy hx.2⟩

lemma Tape.stable {A F D} (h : Tape X A 7 F D) {x y}
    (hx : ‖x‖ ≤ U) (hy : ‖y - x‖ ≤ budget⁻¹) (t) :
    ‖F x t‖ ≤ calm → ‖F y t‖ ≤ calm := by
  obtain ⟨f, hf, e, _⟩ := h
  have e' := hf.reg.lip (hf.admitted hx) (hy.trans
    (inv_anti₀ (zero_lt_one.trans_le (pow_le 7)) big))
  have hfee : ‖f.out y - f.out x‖ ≤ calm :=
    e'.trans ((mul_le_mul_of_nonneg_left hy (pow_nn 7)).trans quiet)
  rw [← e, ← e]
  intro k
  have : IsUltrametricDist A.X := ModelVectorSpace.ultraDist
  apply um_stay k
  rw [← MCad.sub_apply]
  exact (MCad.norm_apply_le ..).trans hfee

omit [HarmonicTransfer.FarApart] in
lemma length_stable {x y : Blue.X} (hy : ‖y - x‖ ≤ budget⁻¹)
    (hx : ‖x.1.2.2.2.2 - 1‖ < 1) : ‖y.1.2.2.2.2 - 1‖ < 1 := by
  rw [← sub_add_sub_cancel _ x.1.2.2.2.2]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ hx)
  have le (z : Blue.X) : ‖z.1.2.2.2.2‖ ≤ ‖z‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans
      ((norm_snd_le _).trans (norm_fst_le _))))
  exact ((le (y-x)).trans hy).trans_lt tiny

lemma Tape.sound {b F D} (h : Tape X (vel b) 6 F D) :
    ∃ f : X ⇝ CapsuleExposure.Bell, Cheap 1 7 f ∧ (∀ x, Sound b (F x) (f.out x)) ∧
      ∀ x d, Sound b (D x d) (f.push x d) := by
  have ok (z : b.Wind) {w} (e : ∀ t, z t = w t) : Sound b w (b.sound order z) :=
    ⟨z, e, rfl⟩
  have lin : Arrow.Lin (vel b).line CapsuleExposure.Bell (b.sound order) (U ^ 1) :=
    Arrow.lin_clm _ (pow_le _) (b.ni_sound _)
      ((b.norm_sound _).trans ((sound_price b).trans_eq (pow_one _).symm))
  obtain ⟨_, hf, e, d⟩ := h
  exact ⟨_, hf.then_apply (.linear lin), fun x => ok _ (e x), fun x v => ok _ (d x v)⟩

variable [Vent] [Law]

lemma sound_fee (d : Blue.X) {w}
    (h : Sound low (fun t => cut 0.13 0.18 t (dBlue d t)) w) (t) (hd : d.2.1 = 0) :
    ‖SmTime.trace w t‖ ≤ stepFee 22 * ‖d.1.1.1 t‖ := by
  rw [h.trace]
  dsimp only [dBlue, cut]
  rw [hd, MCad.zero_apply, add_zero]
  split
  · refine ((low.thin order).le_of_opNorm_le (low.norm_thin _) _).trans
      ((mul_le_mul_of_nonneg_left ((reg ..).le_of_opNorm_le (Law.reg_norm ..) _)
        (Real.exp_pos _).le).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold cap
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by separate)
  · rw [map_zero, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

variable [Rig] [Rig.Ready] [HarmColShift]

theorem broadcast :
    ∃ _ : StageMaps, Report ∧ StageMaps.minus.Reg budget ∧ StageMaps.main.Reg budget := by
  obtain ⟨_, fog, out, push⟩ := ((minus.cut 0.02 0.055).mono (by decide)).sound
  have fogBoth := fog.pair ((Cheap.id Black).snd.mono (by decide))
  obtain ⟨_, sky, sky₁, sky₂⟩ := ((stage_low.cut 0.13 0.18).mono (by decide)).sound
  obtain ⟨_, low, low₁, low₂⟩ := earliest.cut 0.18 Rig.stop
  obtain ⟨_, high, high₁, high₂⟩ := highest.cut Rig.stop Age.last
  obtain ⟨_, rate, rate₁, rate₂⟩ := rate_air.cut 1 Age.last
  have nu := (Cheap.id Blue).fst.snd.fst.snd.mono (by decide : 0 ≤ 7)
  have both := (sky.pair nu).pair
    (((low.mono (by decide)).pair high).pair (nu.snd.pair (rate.mono (by decide))))
  have m := fogBoth.finish
    (fun x => ∀ t ∈ Ico 0.02 0.055, ‖black x t‖ ≤ calm)
    (fun hx hy h t ht => (minus.mono (by decide)).stable hx hy t (h t ht))
  have r := both.finish
    (fun x => ‖x.1.2.2.2.2 - 1‖ < 1 ∧ ∀ t ∈ Ico 0.13 0.18, ‖blue x t‖ ≤ calm)
    (fun hx hy h => ⟨length_stable hy h.1, fun t ht =>
      (stage_low.mono (by decide)).stable hx hy t (h.2 t ht)⟩)
  refine let o : StageMaps := ⟨_, _⟩; ⟨o, ?_, m, r⟩
  exact {
    minus_ok _ := Iff.rfl
    main_ok _ := Iff.rfl
    fog_out := out
    fog_push := push
    visible _ := rfl
    push_visible _ _ := rfl
    post x := ⟨sky₁ x, rfl, low₁ x, high₁ x, rfl, rate₁ x⟩
    push x d := ⟨sky₂ x d, rfl, low₂ x d, high₂ x d, rfl, rate₂ x d⟩
    sky_fee x d := sound_fee d (sky₂ x d)
  }

end Channel

/-! ## Through a prefix -/

section

open StageMaps Read
open FrameRegistration (lookFeed)

lemma sound_eq {b f g x y} (h : Sound b f x) (k : Sound b g y)
    (e : ∀ t, f t = g t) : x = y := by
  obtain ⟨_, hf, rfl⟩ := h.wind
  obtain ⟨_, hg, rfl⟩ := k.wind
  exact congrArg _ (MCad.ext fun t => by rw [hf, hg, e])

variable [Vent] [Rig] [StageMaps] [Report]

theorem prefix_stage (h : minus.Reg Channel.budget) (k : main.Reg Channel.budget) :
    Stage where
  minusReg := h
  mainReg := k
  issue {x y t} _ _ ht hf hw := by
    have ν : x.1.2.1.2 = y.1.2.1.2 :=
      congrArg (fun f => f.2.1.2) (hf (show 0 ∈ Ico 0 t from ⟨le_rfl, zero_lt_one.trans_le ht.1⟩))
    have e {s} (hs : s ∈ Ico 0 t) : blue x s = blue y s := by
      have hx : x.1.1.1 s = y.1.1.1 s := congrArg (fun f => f.1.1) (hf hs)
      rw [blue, blue, hx, hw]
    have a := Report.post x
    have b := Report.post y
    refine ⟨Prod.ext (sound_eq a.sky b.sky (fun s => ?_))
      (by rw [a.viscosities, b.viscosities, ν]),
      ⟨fun s hs => by rw [a.low, b.low, e hs],
       fun s hs => by rw [a.high, b.high, hf hs, hw],
       by rw [a.viscosity, b.viscosity, ν],
       fun s hs => ?_⟩⟩
    · dsimp only [FrameRegistration.Mask.cut]
      split
      · rename_i hs
        exact e ⟨le_trans (by norm_num) hs.1,
          hs.2.trans (lt_of_lt_of_le (by norm_num) ht.1)⟩
      · rfl
    · have hx : x.1.2.1.1 s = y.1.2.1.1 s := congrArg (fun f => f.2.1.1) (hf hs)
      rw [a.rate, b.rate, hx]

end

/-! ## From the report to Minus gloss -/

open Vent Basin Read StageMaps RegularStages CapsuleExposure Cost
open FrameRegistration.Mask (cut)
open FrameRegistration (stepFee)
open Channel (order)

variable [HarmonicTransfer.FarApart]

lemma rich {z : fog.Wind} (hz : ‖z‖ ≤ u 4.02) :
    ‖fog.sound order z‖ ≤ u 4 ∧ Velvet (fog.sound order z) := by
  have norm (k) : ‖fog.sound k z‖ ≤ fog.pot k * u 4.02 :=
    ((fog.sound k).le_of_opNorm_le (fog.norm_sound _) z).trans
      (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le)
  refine ⟨(norm order).trans ?_, ?_⟩
  · rw [u, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by separate)
  obtain ⟨_, h⟩ := exists_represents z
  refine ⟨_, fog.represents_sound order h, fun k => ?_⟩
  have hv : ‖fog.sound k z‖ < Real.exp (-Expo.visc - 3.95 * Expo.memOrd + k * p.B 510) := by
    refine (norm k).trans_lt ?_
    rw [u, ← Real.exp_add, Real.exp_lt_exp, add_comm, mul_comm _ (k : ℝ)]
    exact add_lt_add_of_lt_of_le (by separate)
      (mul_le_mul_of_nonneg_left (by separate) (Nat.cast_nonneg k))
  exact ((fog.represents_sound k h).norm_lt_exp_iff.mp hv).lt.mono fun _ hi => by
    rw [abs_scalePower] at hi
    exact hi.le

lemma polished [Rig] [Vent] [StageMaps] [Report] [Law] [HarmColShift] : Glints where
  visible {x y} h := by
    rw [← h.run]
    exact Prod.ext (Report.visible x.val) (Report.push_visible x.val x.vel)
  velvet {x y} h := by
    obtain ⟨z, hz, e⟩ := (Report.fog_out x.val).wind
    change Velvet y.val.1
    rw [← h.val, ← e]
    refine (rich ((MCad.norm_le (m := calm) fun t => ?_).trans
      (Real.exp_le_exp.mpr (by separate)))).2
    rw [hz, cut]
    split
    · exact ((Report.minus_ok _).mp h.ok).2 t ‹_›
    · exact (norm_zero).trans_le (Real.exp_pos _).le
  tilt {x y} h c hx := by
    obtain ⟨z, hz, e⟩ := (Report.fog_push x.val x.vel).wind
    have e' : fog.sound order z = y.l.vel := e.trans (congrArg Prod.fst h.vel)
    rw [← e', ← map_smul]
    apply rich
    rw [norm_smul]
    have n : ‖z‖ ≤ cap 217 * ‖x.l.vel‖ := by
      refine MCad.norm_le fun t => ?_
      rw [hz, cut]
      split
      · refine ((reg ..).le_of_opNorm_le (Law.reg_norm ..) _).trans
          (mul_le_mul_of_nonneg_left
            ((resizeMinus.le_of_opNorm_le Channel.resize_norm _).trans ?_) (Real.exp_pos _).le)
        rw [one_mul]; exact MCad.norm_apply_le ..
      · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
    rw [u, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by separate)

end

public theorem issueOperations [HarmColShift] :
    WStep (HarmonicTransfer.FarApart Vent.Law Rig.Ready) (StageMaps Report Stage : Glints) := by
  filter_upwards with p
  intros
  obtain ⟨o, r, h, k⟩ := Channel.broadcast
  exact ⟨o, r, prefix_stage h k, polished⟩

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
