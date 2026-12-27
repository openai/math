module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest.Evaluation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Translation.ResultsFits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.CompSlot

/-!
# The single-test ring for rational leg calculations

Use shift-equivariant maps of the total test space completed in the p-pin.
All degrees are retained here. Restrict to the centralizer of Mist:
divisibility of map values by a regular scalar implies actual divisibility
in this ring.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 Patch Patch.Space Odd.LegTest Marker Common.Hodge
open Function _root_.MeasureTheory MeasureTheory
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Sense R p Unit) (r : TestAb S.P)
variable {d : Pole}

/-- Completed total test space. -/
abbrev sound :=
  (test S.mat (Obj.eval r)).compAt (expPin p () 1)

abbrev sounding := Map (S.sound r) (S.sound r)

/-- Test a window action. -/
abbrev soundTest : TowerEnd S.mat [expPin p () 1] →+* S.sounding r :=
  testTower S.mat (Obj.eval r) (expPin p () 1)

/-- Mist on windows. -/
def soundMist : Mist p →+* TowerEnd S.mat [expPin p () 1] :=
  (S.phaseActs.act ()).comp (Mist.red p S.n)

/-- Centralizer of Mist in the completed test ring. -/
def soundingRing : Subring (S.sounding r) where
  carrier := {a | ∀ e, Commute (S.soundTest r (S.soundMist e)) a}
  zero_mem' _ := Commute.zero_right _
  one_mem' _ := Commute.one_right _
  add_mem' h k e := (h e).add_right (k e)
  neg_mem' h e := (h e).neg_right
  mul_mem' h k e := (h e).mul_right (k e)

variable {S r} in
theorem dvd_sound {a b : S.soundingRing r}
    (ha : Injective a.val) (h : ∀ x, ∃ y, a.val y = b.val x) :
    a ∣ b := by
  let c := a.val.lift ha b.val h
  have eq : b.val = a.val * c := Map.ext fun x => (Map.apply_lift _ _ _ _ x).symm
  refine ⟨⟨c, fun e => ?_⟩, Subtype.ext eq⟩
  apply Map.ext
  intro x
  apply ha
  rw [← Map.mul_apply, ← Map.mul_apply, ← mul_assoc, ← mul_assoc,
    ← (a.property e).eq, mul_assoc, ← eq]
  exact Map.congr_fun (b.property e).eq x

/-- Wind on the completion. -/
def soundPay (f : R.OSat S.dir d) :
    S.soundingRing r :=
  ⟨(testMap (S.gust () f) (Obj.eval r)).compAt _, fun e => Map.ext fun x =>
    ((S.gust_respects_all () f).test (Obj.eval r) () (Mist.red _ _ e) x).symm⟩

/-- Window actions on this sensor. -/
abbrev soundWindows : WindowActions p (TowerEnd S.mat [window p () 1]) :=
  (R.refine p).windowActs S.n S.B ()

abbrev soundRes :
    TowerEnd S.mat [window p () 1] →+* TowerEnd S.mat [expPin p () 1] :=
  TowerEnd.restrict (fun _ => live_expPin_iff.mp)

abbrev soundMarks := S.soundWindows.marker.map S.soundRes

lemma soundMem (k : WindowActions.Key p) :
    S.soundTest r (S.soundRes (S.soundWindows.eval k)) ∈ S.soundingRing r :=
  fun e => Commute.map ((TowerEnd.comm_iff _ _).mp fun _ h h' =>
    ((R.refine p).phase_fits S.n S.B).act_comm () () (Mist.red _ _ e) k _
      h (live_expPin_iff.mp h')) _

def soundFee (p : Nat.Primes) (d : Pole) (h : 0 ≤ d) : Cut (SBase p Unit) :=
  ⟨windFee p () d, _root_.map_nonneg _ h⟩

/-- Meter on a completed test. -/
def meter : Meter p (R.ops S.dir) (S.soundingRing r) where
  shift d h := ⟨(S.sound r).shift (soundFee p d h),
    fun _ => (shift_commute _ _ _).symm⟩
  mist := ((S.soundTest r).comp S.soundMist).codRestrict _ fun e e' =>
    (Commute.all e' e).map ((S.soundTest r).comp S.soundMist)
  commute e a := Subtype.ext (a.property e)
  marks := {
    proj u I := ⟨S.soundTest r (S.soundMarks.proj u I), S.soundMem r (.proj u I)⟩
    repl u x I := ⟨S.soundTest r (S.soundMarks.repl u x I), S.soundMem r (.repl u x I)⟩ }
  pay := S.soundPay r
  central d h x := Subtype.ext (shift_commute _ _ _)
  shift_zero := Subtype.ext (by
    dsimp only
    rw [show soundFee p 0 le_rfl = 0 from Subtype.ext (map_zero _), shift_zero]
    rfl)
  shift_add {d e} h k := Subtype.ext (by
    dsimp only
    rw [show soundFee p _ (add_nonneg h k) = soundFee p d h + soundFee p e k
      from Subtype.ext (map_add _ d e), shift_add]
    rfl)
  pay_id := Subtype.ext (by
    simp only [soundPay]
    rw [(S.gust_laws ()).id, testMap_relax_eq _ _ (map_zero _).symm,
      testMap_id, Map.compAt_id]
    rfl)
  pay_add f g := Subtype.ext (by
    simp only [soundPay]
    rw [(S.gust_laws ()).add, testMap_add, Map.compAt_add]
    rfl)
  pay_comp f g := Subtype.ext (by
    simp only [soundPay]
    rw [(S.gust_laws ()).comp, testMap_relax_eq _ _ (map_add _ _ _).symm,
      testMap_comp, Map.compAt_comp]
    rfl)
  pay_relax {d e} h f := Subtype.ext (by
    simp only [soundPay]
    rw [(S.gust_laws ()).relax, testMap_relax, Map.compAt_comp, Map.compAt_shift,
      show Cut.ofLE ((S.gust_laws ()).mono h) = soundFee p (e-d) (sub_nonneg.mpr h)
        from Subtype.ext (map_sub _ e d).symm]
    rfl)

theorem meterPay_simulates (f : R.OSat S.dir d)
    (hd : 0 ≤ d) (a : TowerEnd S.mat [window p () 1])
    (h : TowerEnd.Simulates a ((R.refine p).fan f S.n S.B ())) :
    ((S.meter r).pay f).val =
      ((S.meter r).shift d hd).val * S.soundTest r (S.soundRes a) := by
  have h' : TowerEnd.Simulates a (S.gust () f) := by rw [gust_apply]; exact h.relax _
  refine Map.ext fun x => lev_ext fun n => ?_
  let l := live_at S.mat (expPin p () 1) n
  change winπ _ _ l ((testMap (S.gust () f) (Obj.eval r)).compAt _ x) =
    winπ _ _ l ((S.sound r).shift (soundFee p d hd)
      (testTower S.mat (Obj.eval r) _ (S.soundRes a) x))
  rw [winπ_map _ l, h'.eq _ (live_expPin_iff.mp l),
    testMap_relax, Map.comp_apply, testMap_ofNat, Map.map_shift, winπ_testTower,
    show Cut.ofLE h'.nonneg = soundFee p d hd from Subtype.ext (sub_zero _)]
  rfl

/-- Meter for uniform (all coefficient levels and tests) payments. -/
abbrev panelIndex := (n : ℕ) × TestAb (S.withN n).P

def panel : Meter p (R.ops S.dir) (∀ i : S.panelIndex, (S.withN i.1).soundingRing i.2) :=
  Meter.pi fun i => (S.withN i.1).meter i.2

theorem panel_proj (u I) :
    S.panel.Reads ((R.ops S.dir).proj u I) (S.panel.marks.proj u I) := by
  obtain ⟨d, hd, f, e⟩ := Realization.exists_ofSat ((R.pMarker p S.dir).proj u I)
  have hf : f.motion = (R.ops S.dir).proj u I :=
    (congrArg Subtype.val e).trans (R.pMarker_val_proj _ _ _ _)
  refine ⟨d, hd.nonneg, f, hf, funext fun i => Subtype.ext ?_⟩
  exact (S.withN i.1).meterPay_simulates i.2 f hd.nonneg _
    (((R.refine p).broadcast i.1 S.B () rfl).simulates_proj u I f hd hf)

theorem panel_repl {u x I} (h : PRepl p u x I) :
    S.panel.Reads ((R.ops S.dir).repl u x I) (S.panel.marks.repl u x I) := by
  obtain ⟨d, hd, f, e⟩ := Realization.exists_ofSat ((R.pMarker p S.dir).repl u x I)
  have hf : f.motion = (R.ops S.dir).repl u x I :=
    (congrArg Subtype.val e).trans (R.pMarker_val_repl _ _ h)
  refine ⟨d, hd.nonneg, f, hf, funext fun i => Subtype.ext ?_⟩
  exact (S.withN i.1).meterPay_simulates i.2 f hd.nonneg _
    (((R.refine p).broadcast i.1 S.B () rfl).simulates_repl h f hd hf)

open Limits

private lemma shift_bijective {T C : Type} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Preorder C] {D : Type*} [Category* D] [Abelian D]
    (F : T ⥤ C ⥤ D) (p : D ⥤ AddCommGrpCat)
    [PreservesFiniteLimits p] [PreservesFiniteColimits p] (a b : Cut T)
    (h : TowerEnd.IsoFee F [a] b.val) :
    Bijective (((test F p).compAt a).shift b) := by
  let Y (n : ℕ) := test (QSlot F [n • a]) p
  have hb n : Bijective ((Y n).shift b) := by
    unfold Y
    rw [← testMap_inc]
    refine ⟨(injective_testMap_iff ..).mpr ?_, (surjective_testMap_iff ..).mpr ?_⟩ <;>
      rintro t _ rfl i <;>
      have : IsIso (((Sat.id (QSlot F [n • a])).relax b.2).app t _ le_rfl) :=
        h _ (live_at F a n) t (le_add_of_nonneg_right b.2) <;>
      infer_instance
  constructor
  · intro x y he
    refine lev_ext fun n => (hb n).1 ?_
    simpa only [Map.map_shift] using congrArg (levπ F p a n) he
  intro x
  let f n := (((Y n).shift b).inverse (hb n)).comp (levπ F p a n)
  refine ⟨levLift f ?_ x, lev_ext fun n => ?_⟩
  · intro m n hm y
    apply (hb m).1
    unfold f
    rw [← Map.map_shift, Map.comp_apply, Map.comp_apply, Map.apply_inverse, Map.apply_inverse]
    exact res_winπ ..
  · rw [Map.map_shift, levπ_lift]
    exact Map.apply_inverse _ (hb n) _

private lemma fee_bound (p : Nat.Primes) (hd : 0 ≤ d) :
    ∃ e, ∃ he : Pole.PFee p e, ∃ n : ℕ,
      soundFee p d hd ≤ soundFee p e he.nonneg + n • expPin p () 1 := by
  let g := ordinary (RefinedPole p) d
  obtain ⟨n, hn⟩ := g.here.exists_le_exponent_nat
  have hg : 0 ≤ g := _root_.map_nonneg _ hd
  refine ⟨g.away, ⟨hg.1, fun w => g.away_vanishes _
    ((Label.inl_mem_baseSet ..).mpr w.property)⟩, n, ?_⟩
  rw [← map_nsmul, nsmul_one]
  change windFee p () d ≤ windFee p () g.away + (expPin p () n).val
  rw [windFee_apply, windFee_apply, coe_expPin, NNReal.coe_natCast, ← Twist.unary_add]
  apply (Twist.unaryHom ()).monotone'
  exact g.decomp.ge.trans (add_le_add le_rfl (RefinedPole.ofDuration.monotone' hn))

private lemma away_bijective (he : Pole.PFee p d) :
    Bijective ((S.sound r).shift (soundFee p d he.nonneg)) := by
  apply shift_bijective
  change TowerEnd.IsoFee _ _ (windFee p () d)
  rw [windFee_apply]
  exact fun _ l => ((R.refine p).windowPort p S.n S.B () rfl).iso he _
    (live_expPin_iff.mp l)

theorem sound_reg : Injective ((S.sound r).shift (expPin p () 1)) :=
  injective_shift_compAt (injective_test_shift _ _ _ (S.scalar.reg ()))

private lemma meter_shift (hd : 0 ≤ d) {e} (he : Pole.PFee p e) {n : ℕ}
    (hle : soundFee p d hd ≤ soundFee p e he.nonneg + n • expPin p () 1) :
    (S.meter r).shift d hd ∣ (S.meter r).mist (Mist.z p) ^ n := by
  have hb := S.away_bijective r he
  refine dvd_sound (injective_shift_mono hle
    (injective_shift_add hb.1 (injective_shift_nsmul (S.sound_reg r) n))) fun x => ?_
  have hdur : ((S.meter r).mist (Mist.z p)).val.HasDuration (expPin p () 1) := by
    change Map.HasDuration (S.soundTest r (S.phaseActs.act ()
      (Mist.red _ _ (Mist.z p)))) _
    rw [Mist.red_z]
    exact (S.scalar.eval r).dur ()
  obtain ⟨g, _, _, heq⟩ := hdur.pow n
  obtain ⟨y, hy⟩ := hb.2 (g x)
  refine ⟨(S.sound r).shift (Cut.diff hle) y, ?_⟩
  change (S.sound r).shift (soundFee p d hd) _ = _
  rw [← shift_add_apply, Cut.add_diff, add_comm, shift_add_apply, hy,
    Subring.coe_pow, heq, Map.mul_apply]

/-- The panel pays correctly throughout, with uniform bounds. -/
theorem panel_correct : S.panel.Correct where
  shift d h := by
    obtain ⟨e, he, n, hle⟩ := fee_bound p h
    refine ⟨n, Meter.pi_dvd fun i => ?_⟩
    rw [Pi.pow_apply]
    exact (S.withN i.1).meter_shift i.2 h he hle
  proj := S.panel_proj
  repl _ _ h := S.panel_repl (.one h)
  tay u x d h := S.panel_repl (.tay u d h)

end BSD.P4.Sense

end
end

/-!
## Integral jump step for scalar tests

Evaluate the jump at precision `n` in the slot with depth `n` times
the duration of `P = φ^j Z`. The expression `a` in question,
multiplied by geometric sum `K`, vanishes there. In the completed
test this means divisibility by `P^n`; regularity and
`K(P-p) = P^n` give divisibility of `a` by `P-p`.
-/

noncomputable section

namespace BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 Patch Patch.Space Odd.LegTest Marker Common.Hodge
open Function _root_.MeasureTheory MeasureTheory
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Sense R p Unit) (r : TestAb S.P)
variable {d : Pole}

open scoped NNRat

namespace Step

variable (j : ℤ)
local notation "M" => S.meter r
local notation "W" => S.soundMist

def depth (p : Nat.Primes) (j : ℤ) : Cut (Duration p) :=
  Duration.valuationCut (SimpleFunc.const _ (pFlatPow p (p^j)))

abbrev pin (p : Nat.Primes) (j : ℤ) : Cut (SBase p Unit) :=
  durationPin () (depth p j)

abbrev stepCut : Cut (SBase p Unit) := durationPin () (S.n • depth p j)

section
omit [R.World]
lemma stepCut_eq : S.n • pin p j = stepCut S j := (map_nsmul _ _ _).symm

lemma bound (p) (j) : ∃ n : ℕ, pin p j ≤ n • expPin p () 1 := by
  simpa only [← map_nsmul, nsmul_one] using
    (exists_durationPin_le_expPin_nat (S := Seam) () (depth p j))

lemma flat_ne (p : Nat.Primes) (r : ℚ≥0) : (pFlatPow p r).val ≠ 0 := by
  intro h
  have := v_pFlatPow p r
  rw [h] at this
  simp at this

lemma ae_step :
    (S.n • depth p j).val =ᵐ[volume] fun q =>
      S.n * Phase.wave p j q.time * Phase.period p := by
  have he : (depth p j).val = Duration.exponent p (p^j) := by
    rw [depth, Duration.valuationCut_const]
    congr 1
    apply WithTop.coe_injective
    rw [Duration.coe_exponentOf (flat_ne _ _), v_pFlatPow]
    push_cast
    rfl
  change (S.n • (depth p j).val) =ᵐ[volume] _
  rw [he, ← map_nsmul]
  filter_upwards [Duration.exponent_ae p (S.n • (p:ℝ)^j)] with q hq
  rw [hq, nsmul_eq_mul, Phase.wave, Phase.delta]
  ring

end

abbrev price := (M).mist (wave j (pFlat p))

lemma duration : (price S r j).val.HasDuration (pin p j) := by
  apply testTower_duration _ (S.scalar.reg ()) (bound p j)
  change LevelDuration (W (Odd.LegTest.fixed ((AInf.phi ^ j) (AInf.z p)))) _
  rw [AInf.phi_zpow_z]
  exact S.phaseActs.duration () (SimpleFunc.const _ _) (Filter.Eventually.of_forall fun _ h =>
    flat_ne p _ (congrArg Subtype.val h))

def factor : Mist p := Odd.LegTest.fixed (jumpFactor S.n j (pFlat p))

abbrev geom := (M).mist (factor S j)

lemma killed : (p : S.soundingRing r)^S.n = 0 := by
  rw [← map_natCast (M).mist, ← map_pow]
  apply Subtype.ext
  change S.soundTest r (S.phaseActs.act () (Mist.red p S.n (p^S.n))) = 0
  rw [(Mist.red_eq_zero ..).mpr dvd_rfl, map_zero, map_zero]

local notation "P" => price S r j
local notation "K" => geom S r j
local notation "c" => stepCut S j

lemma geom_mul : K * (P - p) = P^S.n := by
  have h := congrArg ((M).mist.comp Odd.LegTest.fixed) (jumpFactor_mul S.n j (pFlat p))
  rw [map_mul, map_sub, map_sub, map_pow, map_pow, map_natCast, killed, sub_zero] at h
  exact h

lemma deep : (P^S.n).val.HasDuration c := by
  rw [Subring.coe_pow, ← stepCut_eq]
  exact (duration S r j).pow _

lemma inj : Injective (P^S.n).val := by
  obtain ⟨g, hg, _, he⟩ := deep S r j
  rw [he, ← stepCut_eq]
  obtain ⟨n, hle⟩ := bound p j
  exact (injective_shift_nsmul (injective_shift_mono hle
    (injective_shift_nsmul (S.sound_reg r) n)) _).comp hg.1

lemma live : QSlot.Live S.mat [expPin p () 1] [c] :=
  live_expPin _ _ _ (QSlot.killed _ List.mem_cons_self)

lemma dvd (a : S.soundingRing r) (b : TowerEnd S.mat [expPin p () 1])
    (eq : S.soundTest r b = (a*K).val)
    (hb : TowerEnd.slot _ (live S j) b = 0) :
    P - p ∣ a := by
  have h : P^S.n ∣ K*a := by
    apply dvd_sound (inj S r j)
    intro x
    change _ ∈ Set.range (P^S.n).val
    rw [(deep S r j).image, show K*a = a*K from (M).commute _ _, ← eq]
    apply ((isSlot_winπ S.mat (Obj.eval r) (live S j)).ker_singleton _).mp
    rw [soundTest, winπ_testTower, hb]
    exact Map.congr_fun (testNat_zero (Obj.eval r)) _
  obtain ⟨y, hy⟩ := h
  refine ⟨y, ?_⟩
  have he : K*a = K*((P - p)*y) := by rw [hy, ← mul_assoc, geom_mul]
  have he' := congrArg ((P-p) * ·) he
  rw [← mul_assoc, ← mul_assoc (P-p),
      show (P-p)*K = K*(P-p) from ((M).commute _ _).eq.symm, geom_mul] at he'
  exact Subtype.ext (Map.ext fun x => inj S r j
    (Map.congr_fun (congrArg Subtype.val he') x))

/-- Cancel the geometric sum on a phase chunk. -/
lemma dvd_event (a : S.soundingRing r) (b : TowerEnd S.mat [expPin p () 1])
    (eq : S.soundTest r b = a.val)
    (s : Set (Phase p))
    (hb : TowerEnd.slot _ (live S j) (b * (W (factor S j) * W (event s))) = 0) :
    P - p ∣ a * (M).mist (event s) := by
  refine dvd S r j _ _ ?_ hb
  rw [show W (factor S j) * W (event s) = W (event s) * W (factor S j)
        from (Commute.all ..).map W,
      ← mul_assoc, map_mul, map_mul, eq]
  rfl

lemma event_eq {s : Set (Phase p)} (hs : MeasurableSet s) :
    W (event s) = S.phaseActs.event () s := by
  rw [← S.phaseActs.act_indicator () hs]
  change (S.phaseActs.act ()) _ = _
  congr 1
  ext q
  by_cases h : q ∈ s <;> simp [Mist.red_apply, event, SimpleFunc.restrict_apply _ hs, h]

omit [R.World] in
lemma leap {I J B : NonemptyInterval ℝ} (h : I + B ≤ J) (w : J.length ≤ B.fst) :
    ∀ᵐ q : Phase p, Real.exp (freqVal q j) ∈ B →
      Leap S.n ((S.n • depth p j).val q / Phase.period p) I J B.fst (Phase.wave p j q.time) := by
  filter_upwards [ae_step S j] with q hq hB
  rw [exp_freqVal, div_eq_mul_inv, ← Real.exp_neg] at hB
  refine ⟨?_, w, hB.1, le_trans ?_ h⟩
  · rw [hq, mul_div_cancel_right₀ _ (Phase.period_pos p).ne']
  exact ⟨add_le_add le_rfl hB.1, add_le_add le_rfl hB.2⟩

lemma jumps : (M).Jumps := by
  intro u I J B x j s z hi hj h w hx hs hlabel
  have jump := (((R.refine p).phase_fits S.n S.B).stamp () _ (live S j)
    (S.n • depth p j) (QSlot.killed _ List.mem_cons_self)).jump
    (j := j) (r := B.fst) hx
    (Filter.Eventually.of_forall fun q hq => (hlabel q hq).2) (sharp_pFlat _) hi hj
    (by
      filter_upwards [leap S j h w] with q hq hq'
      exact hq (hlabel q hq').1)
  let O := S.soundMarks
  constructor
  · apply dvd_event S r j _
      (O.tay u x B.fst * (O.repl u 1 J - W (wave j z)) * O.proj u I) _ s
    · rw [event_eq S hs]
      simp only [map_mul, map_sub]
      exact jump.fwd
    · rw [map_mul, map_mul, map_sub]
      rfl
  · apply dvd_event S r j _
      (O.tay u.flip x B.fst * (W (wave j z) * O.repl u 1 J - 1) * O.proj u I) _ s
    · rw [event_eq S hs]
      simp only [map_mul, map_sub, map_one]
      exact jump.bwd
    · rw [map_mul, map_mul, map_sub, map_mul, map_one (S.soundTest r)]
      rfl

end Step

@[expose] public def SoundPays (f g : R.OSat S.dir d) (e β ξ : Mist p) (N : ℕ) : Prop :=
  ∀ r : TestAb S.P,
    let w := (S.scalar.eval r).w ()
    ∀ x, ∃ y, w.act (Mist.red _ _ ξ) y =
      (p.val^N) • (
        w.act (Mist.red _ _ e) ((testMap (S.gust () f) (Obj.eval r)).compAt (S.unet.c ()) x)
        - w.act (Mist.red _ _ β) ((testMap (S.gust () g) (Obj.eval r)).compAt (S.unet.c ()) x))

lemma pays_at {f g : R.OSat S.dir d} {e β ξ : Mist p} {N : ℕ}
    (h : ∀ r, let m := S.meter r
              m.mist ξ ∣ p^N * (m.mist e * m.pay f - m.mist β * m.pay g)) :
    S.SoundPays f g e β ξ N := by
  intro r w x
  obtain ⟨y, hy⟩ := h r
  refine ⟨y.val x, ?_⟩
  rw [← Nat.cast_pow, ← nsmul_eq_mul] at hy
  have hv := congrArg Subtype.val hy
  exact Map.congr_fun hv.symm x

/-- Scalar leg calculation, uniform in the precision. -/
public theorem panel_pays {a b : ℝ} (h : a ≤ b) {f : R.OSat S.dir d} {z}
    (hf : (R.ops S.dir).Plays (PGood p) f.motion (band h) z)
    (g : R.OSat S.dir d)
    {e β : Mist p}
    (hz : ∀ q j, freqVal q j ∈ Set.Ico a b →
      (AInf.leg j (β q) : Cp p) = (AInf.leg j (e q) : Cp p) * q.readRep z)
    (hg : (β = 0 ∧ z = 0) ∨ (0 ≤ d ∧ g.motion = 1)) :
    ∃ N : ℕ, ∀ n : ℕ, (S.withN n).SoundPays f g e β (Leg.xi p (Leg.band a b)) N := by
  have jump : S.panel.Jumps := by
    unfold panel
    apply Meter.pi_jumps
    intro i
    exact Step.jumps (S.withN i.1) i.2
  obtain ⟨N, hN⟩ := S.panel.pays S.panel_correct jump (R.estimates.laws _)
    h hf g e β hz hg
  refine ⟨N, fun n => pays_at (S.withN n) fun r => ?_⟩
  have hv := map_dvd (Pi.evalRingHom _ (⟨n, r⟩ : S.panelIndex)) hN
  rw [map_mul, map_pow, map_natCast] at hv
  exact hv

end BSD.P4.Sense

end
end OAI.NumberTheory.BirchSwinnertonDyer
