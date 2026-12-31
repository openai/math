module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Install
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel.ActiveHeat
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Spool

/-!
# A short-band reading populates the sensor
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open ArithmeticGeometry.Langlands
open EN Lab SensorSample _root_.NumberField Real

open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters Digit _root_.Filter

variable {F : GField} {A : Letter} {w : FinPlace F} {I : Band}
  {y : A → 𝓞 F} {n : ℕ} {t : ℝ}
local notation "p" => w.p.val

lemma tune (σ : w.Split) (T : ℝ) :
    ∀ᶠ n in atTop, ∃ d : Dig p n →+ DepthRing p T, ∀ x,
      d (listenAt σ n x) = depthMk p T (integerMap (cpEmb σ) x) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast w.p.property.one_lt
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 1).eventually
    (ge_mem_nhds (exp_pos (-T)))] with n hn
  let f := ((depthMk p T).comp (integerMap (cpEmb σ))).toAddMonoidHom
  have key : (listenAt σ n).ker ≤ f.ker := by
    intro x hx
    apply (depthMk_eq_zero p).mpr
    change ‖algebraMap ℚ_[p] (Cp p) (emb σ x)‖ ≤ _
    rw [norm_algebraMap, norm_one, mul_one]
    exact le_trans (show ‖pin σ x‖ ≤ _ from (tick_zero ..).mp hx) hn
  exact ⟨(listenAt σ n).liftOfSurjective (listen_onto σ n) ⟨f,key⟩, fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply ..⟩

lemma listen_one (σ : w.Split) (n) :
    listenAt σ n 1 = Period.digit 1 (precision p n) (ratCol 1 ()) := by
  change Period.digit _ _ (tone p (pin σ 1)) = _
  rw [map_one]
  congr 1
  ext ⟨⟩
  simp [tone,ratCol]

public lemma Seed.localized [Digit.PeriodAPI] [EchoKit] {W : WorldF F} (z : Seed W) [z.Good] :
    z.Localized where
  exists_shows {A y I} h := by
    obtain ⟨x,hx,rx⟩ := Seed.Good.bit (d := z) h
    refine ⟨x, ?_, hx⟩
    intro v b hv t ht
    obtain ⟨n,r,d,hd⟩ := ((Fold.eventually v.p I t).and (tune hv.split (h.reading.b*t))).exists
    have : PPower v.p (Dig v.p n) :=
      inferInstanceAs (PPower v.p (Period.Rel 1 (precision v.p n)))
    have emits := (rx v hv.split t ht).heat_snd (Dig v.p n) d (mark hv.split n y)
      (fun a => hd (y a)) ht.le le_rfl
    have e : Fold.shell v.p n I t = catalyst h.reading.a h.reading.b t d := by
      apply path_single 1 ⟨1, by simp⟩
      · intro k
        use 1
        rintro ⟨⟩
        rw [← listen_one hv.split, hd]
        simp
      · change I.lo = -log (exp _); simp
      · change I.hi = -log (exp _); simp
      · exact exp_pos _
      · exact ht.le
      · exact h.short.trans (log_le_log (by norm_num) (by exact_mod_cast v.p.property.two_le))
    rw [← e] at emits
    exact (tens_inj.mp (emits.symm.trans (z.hears hv ht.le r))).1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
