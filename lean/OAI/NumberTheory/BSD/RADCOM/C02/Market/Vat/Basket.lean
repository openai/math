module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Label
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Allowance
public import OAI.NumberTheory.RankCircuits.Aero.Ground
public import OAI.NumberTheory.RankCircuits.Aero.Latch

/-!
# Final archimedean laws

* Ticket matches RC ticket in absence of shows, giving cluster cert.
* Cheap held sensor (adapt RC Aero.Latch).
* Arch charge envelope.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open NumberField
open scoped Pointwise

variable {K α β : Type} [Field K] [NumberField K]
variable {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}
variable (T : TPM.Table B u)

namespace Retail

variable [Finite α] {x : XCfg D.S K α} {σ : Arch K}

lemma legacy_bill (h : x.tokens = 0) (σ : Arch K) (M : Mesh) (n : ℕ) :
    bill T M n (.arch σ) x = ticket (T.means.warm σ) σ M n x.base := by
  apply congrArg (T.mean (.arch σ)).avg
  funext s
  change limUnder s.f.toFilter (fun i => high M n i.2 x) =
    resolve (Aero.play σ M n x.base) s.rep
  simp only [high_arch, Jar.legacy_peak _ x h]
  rfl

omit [Finite α] [NumberField K] in
private lemma base_sum {I : Type} (s : Finset I) (g : I → XCfg D.S K α) :
    (∑ i ∈ s, g i).base = ∑ i ∈ s, (g i).base := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h,ih]

variable [Nonempty α] [TPM.Buckets]

lemma cert {I : Type} [Fintype I] {b : I → Band} {z : I → α → 𝓞 K} {f : α → β} {d : ℝ}
    (hd : 0 < d) (c : Cert b z f σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      retail T (.arch σ) (cluster D.S b z s + record (D.S.core d) f) ≤
      Warm.ceiling c s + ε := by
  filter_upwards [Warm.ticket_cert c (T.means.warm σ) standard hd hε,
    eventually_ge_atTop 0] with s h hs
  have hx : (cluster D.S b z s).Valid := valid_id.record.add (by simpa using fun _ => hs)
  apply le_of_tendsto (lim_arch T hx.record σ)
  filter_upwards [vat_pos] with n hn
  rw [legacy_bill T (by simp [cluster,mask,tokens_sum])]
  simpa [cluster,Config.cluster,base_sum,mask,Config.mask] using h n hn

lemma arch_held (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (D.S.core z.plus) z.read) {b : ℝ} (hb : 1 ≤ b)
    (hb' : ∀ a, b + Real.log (max 1 ‖σ (z.read a)‖) ≤ z.size * z.band.a) :
    retail T (.arch σ) (x + sensor z) ≤ retail T (.arch σ) x + 100 * Real.exp (-b) / z.band.a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_assoc]
  apply (drip T _ (hx.add (good_sensor.mpr hz))).le ((drip T _ hx).add (.const _ _))
  intro n hn s
  have g := eventually_all.mpr (fun o : Pick n =>
    Warm.load_held s.rep σ hb hb' (Warm.radius_nn standard z o) hε)
  filter_upwards [eventually_map.mp g] with i hi
  simp only [observe,high_arch]
  let j := archJar i.2.price standard n σ
  have hj : j.Good := archJar_good _ _ _ _ hn
  apply hj.peak_le hx.sep.add
  rw [map_add, Jar.menu_sensor]
  rintro _ ⟨_,hu,_,⟨o,rfl⟩,rfl⟩
  refine (cost_mono ((((hi o).repeatBy n).sub
    (Warm.packet_load i.2.state σ standard hz hn o)).use (Jar.box_hand hu h)).le).trans ?_
  rw [cost_coin,mul_add _ (Jar.peak _ _),EReal.coe_add]
  exact add_le_add (hj.le_peak hx.sep hu) le_rfl

lemma charge (σ : Arch K) (q : XCfg.Script K) (hx : x.Valid) {f} (hf : x.Holds 0 f)
    {r : ℝ} (hr : 1 ≤ r) :
    retail T (.arch σ) (x + play q f 0 1) ≤
      (1-1/r)*retail T (.arch σ) x +
      (retail T (.arch σ) (x + play q f 0 r) + Allowance.cap σ q)/r + q.q.charge := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hr' := zero_le_one.trans hr
  let err t := |Allowance.left σ q t| + |Allowance.drift σ q t| + ε
  have e : Tendsto err atTop (𝓝 ε) := by
    simpa only [abs_zero,zero_add] using
      ((Allowance.left_lim σ q).abs.add (Allowance.drift_lim σ q).abs).add_const ε
  have d : Drip T (.arch σ) (fun _ _ i => err i.1) ε :=
    .given _ fun _ _ s => e.comp (sample_temp T s)
  apply (drip T _ (hx.add (by simp))).le (((((drip T _ hx).const_mul _).add
    (((drip T _ (hx.add (by simpa using hr'))).add (.const _ _)).div _)).add (.const _ _)).add d)
  exact fun _ hn s => Allowance.high_charge q _ T.cofinal hn hx hf hr s hε

end Retail

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
