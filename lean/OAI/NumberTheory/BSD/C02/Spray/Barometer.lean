module
public import OAI.NumberTheory.BSD.C02.Spray.Judging

/-!
Pay the pair at two ink prices: separation-dependent sharp and separation-independent.
The latter price permits comparisons and estimates in separation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Filter Topology Format
open scoped Classical SprayWeather

variable {I : Type 1} {K : Type} [Field K] {c : Canvas I K}
variable {D : Catalog Arena2} {A : Row I}

lemma shear_prize [ShearAPI] {p : Ink c D} (hp : Judge p)
    {j k b : ℝ} (hj : 0 < j) (hle : j ≤ k) (hb : 0 ≤ b)
    (r : Rack D) {y : Mist c.U K r.slot A} (hy : y.Compare c.toAtmos b) :
    p.prize r j (Mist.origin c.U K 1 A) y ≤
      p.prize r k (Mist.origin c.U K 1 A) y + ↑(Cost.real c.U (8*b^2/j)) := by
  let M i := (y i).fmt.slot
  let f i := (y i).fmt.score
  let F : I → Format Arena2 := fun _ => 1
  let t (i : I) (m : M i) (_ : F i) (a : A i) (v : r) := (y i).val m v a
  let S (j : ℝ) := Tile.swing (R := r) M A f F t (fun _ => j)
  let o := Mist.origin c.U K 1 A
  have s (j : ℝ) : p.val (S j) = p.val (Stream.pairTile r j o y) := by
    apply hp.read_eq
    filter_upwards [hy.1] with i h
    let e : ((M i × Unit) × A i) ≃ ((A i × Unit) × M i) := {
      toFun z := ((z.2,()),z.1.1)
      invFun z := ((z.2,()),z.1.1)
      left_inv _ := rfl
      right_inv _ := rfl
    }
    apply Match.of_equiv e
    · intro v z w
      refine and_comm.trans (and_congr ((rel_center h ..).trans (and_iff_left trivial).symm)
        ((offset_rel ..).trans ?_))
      exact imp_congr sub_eq_zero (Equiv.prodPUnit (A i)).symm.injective.eq_iff
    · intro z
      change 0 + f i z.1.1 = f i z.1.1 + 0 + 0
      simp
    · exact fun _ => funext fun _ => contract_o ..
  rw [show 8*b^2/j = 2*(2*b)^2/j by ring]
  apply cost_le_limit
    (f := fun d => 2*d^2/j) (l := 𝓝[>] (2*b))
    ((show Continuous (fun d => 2*d^2/j) by fun_prop).continuousAt.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with d hd
  have wd := wires_compare hy hd
  have h : p.val (S j) ≤ p.val (S k) +
      ↑(Row.subtract c.U j A - Row.subtract c.U k A + Cost.real c.U (2*d^2/j)) := by
    apply (ShearAPI.shorten hp.toSound M A f F t _ _ (fun _ => d) ?_).trans_eq
    · refine congrArg (_ + ·) (congrArg _ ?_)
      unfold Row.subtract
      rw [← Cost.mk_const, ← map_sub, ← map_add]
      refine congrArg _ (funext fun _ => ?_)
      dsimp; rw [sub_mul]
    · filter_upwards [wd] with i wi
      exact ⟨hj, hle, le_trans (by positivity) (show 2*b < d from hd).le, wi.2.spectator Prod.snd⟩
  unfold Ink.prize
  erw [← s, ← s]
  apply (add_le_add h le_rfl).trans_eq
  rw [add_assoc,add_assoc,← WithBot.coe_add,← WithBot.coe_add]
  exact congrArg (_ + ·) (congrArg _ (by abel))

lemma pair_near (r : Rack D) (j : ℝ) (x : Mist c.U K 1 A) (y : Mist c.U K r.slot A) :
    (Stream.pairTile r j x y).Near c.U := by
  refine ⟨1 + ‖wall j‖, ?_⟩
  filter_upwards [x.near 1 one_pos,y.near 1 one_pos] with i hx hy
  simp only [Stream.pairTile,Spray.field,Spray.offset,Spray.map,supp_mul,supp_map]
  rintro v (⟨a,ha,rfl⟩|hv)
  · exact (norm_add_le ..).trans (add_le_add (hx a ha) le_rfl)
  · exact (hy v hv).trans (le_add_of_nonneg_right (norm_nonneg _))

def wave (p : Ink c D) (r : Rack D) (j : ℝ) (x : Pool c 1 A) (y : Pool c r.slot A) : EReal :=
  Cost.stB (loot p r j x y)

structure Gauge (lo : Ink c D) (hi : ℝ → Ink c D) : Prop extends Calipers lo hi where
  low : Judge lo
  high {j : ℝ} : 0 < j → Judge (hi j)

namespace Gauge
variable {lo : Ink c D} {hi : ℝ → Ink c D} (g : Gauge lo hi) {j k : ℝ}
include g

lemma sharp (hj : 0 < j) : (hi j).Sharp j :=
  (g.shorten j hj).sharp

lemma loot_high (hj : 0 < j) (r : Rack D) (x : Pool c 1 A) (y : Pool c r.slot A) :
    loot lo r j x y ≤ loot (hi j) r j x y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  rw [loot_put g.low,loot_put (g.high hj), Ink.prize, Ink.prize,g.toCalipers.fee j hj]
  exact add_le_add ((g.shorten j hj).le _) le_rfl

lemma loot_gap (hj : 0 < j) (r : Rack D) (x : Pool c 1 A) {y : Pool c r.slot A}
    {d : ℝ} (hd : 0 ≤ d) (hy : Carried y d) :
    loot (hi j) r j x y ≤ loot lo r j x y +
      ↑(Cost.real c.U (32*Fintype.card r.Pos*d^2/j)) := by
  obtain ⟨z,rfl,hz⟩ := hy
  obtain ⟨x,rfl⟩ := put_surj x
  rw [loot_put (g.high hj),loot_put g.low,Ink.prize,Ink.prize,
    g.toCalipers.fee j hj,add_right_comm]
  exact add_le_add ((g.shorten j hj).bound _ (pair_near ..) hd (hz.pair ..)) le_rfl

lemma wave_low (hj : 0 < j) (r : Rack D) (x : Pool c 1 A) (y : Pool c r.slot A) :
    wave lo r j x y ≤ wave (hi j) r j x y :=
  Cost.stB_mono (g.loot_high hj ..)

lemma wave_one (hj : 0 < j) (x y : Pool c 1 A) :
    wave lo 1 j x y = wave (hi j) 1 j x y :=
  congrArg _ (loot_common g.low (g.high hj) ..)

lemma wave_anti (hj : 0 < j) (hle : j ≤ k)
    (r : Rack D) (x : Pool c 1 A) (y : Pool c r.slot A) :
    wave lo r k x y ≤ wave lo r j x y :=
  Cost.stB_mono (loot_anti g.low hj hle ..)

lemma wave_regular (r : Rack D) (x : Pool c 1 A) {y : Pool c r.slot A}
    (hy : Mild y) (hj : 0 < j) {a : ℝ} (ha : wave (hi j) r j x y < a) :
    ∀ᶠ k in atTop, wave (hi k) r k x y < a := by
  obtain ⟨d,hd,hy⟩ := hy
  refine strict_regular (low := fun k => wave lo r k x y)
    (hi := fun k => wave (hi k) r k x y)
    (fun _ hk => g.wave_low hk ..)
    (fun _ _ hj hle => g.wave_anti hj hle ..)
    (32*Fintype.card r.Pos*d^2) ?_ hj ha
  exact fun k hk => (Cost.stB_mono (g.loot_gap hk r x hd hy)).trans_eq (st_real ..)

lemma wave_split (hj : 0 < j) (r : Rack D) (x : Pool c 1 A) (y : Pool c r.slot A)
    (hx : wave (hi (j/2)) 1 (j/2) x (floor c 1 A) ≠ ⊤)
    (hy : wave lo r (j/2) (floor c 1 A) y ≠ ⊤) :
    wave lo r j x y ≤
      wave (hi (j/2)) 1 (j/2) x (floor c 1 A) + wave lo r (j/2) (floor c 1 A) y := by
  rw [← g.wave_one (half_pos hj)] at hx ⊢
  have h := loot_split g.low (j/2) (j/2) r x y
  rw [add_halves] at h
  exact (Cost.stB_mono h).trans_eq (st_add (.inl hx) (.inr hy))

lemma wave_cross (hj : 0 < j) (x y : Pool c 1 A)
    (hx : wave (hi (j/2)) 1 (j/2) x (floor c 1 A) ≠ ⊤)
    (hy : wave (hi (j/2)) 1 (j/2) (floor c 1 A) y ≠ ⊤) :
    wave (hi j) 1 j x y ≠ ⊤ := by
  rw [← g.wave_one hj]
  rw [← g.wave_one (half_pos hj)] at hy
  exact ((g.wave_split hj 1 x y hx hy).trans_lt
    (EReal.add_lt_top hx hy)).ne

lemma gap_compare (hj : 0 < j) (r : Rack D)
    {b : ℝ} (hb : 0 ≤ b) {y : Mist c.U K r.slot A} (hy : y.Compare c.toAtmos b)
    (x : Pool c 1 A) :
    wave (hi j) r j x (put c y) ≤ wave lo r j x (put c y) +
      (512 * Fintype.card r.Pos * b^2 / j : ℝ) := by
  rw [show 512 * Fintype.card r.Pos * b^2 / j =
    32 * Fintype.card r.Pos * (4*b)^2 / j by ring]
  unfold wave
  rw [← st_real]
  apply Cost.stB_mono
  apply cost_le_limit (f := fun d => 32 * Fintype.card r.Pos * d^2 / j)
    (l := 𝓝[>] (4*b)) (Continuous.continuousAt (by fun_prop) |>.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 4*b < d at hd
  exact g.loot_gap hj _ _ (by linarith) (carried_compare hy (by linarith))

lemma wave_shear [ShearAPI] (hj : 0 < j) (hle : j ≤ k) (r : Rack D)
    {b : ℝ} (hb : 0 ≤ b) {y : Mist c.U K r.slot A} (hy : y.Compare c.toAtmos b) :
    wave lo r j (floor c 1 A) (put c y) ≤
      wave lo r k (floor c 1 A) (put c y) + (8*b^2/j : ℝ) := by
  unfold wave floor
  rw [← st_real,loot_put g.low,loot_put g.low]
  exact Cost.stB_mono (shear_prize g.low hj hle hb r hy)

end Gauge

/-- Squeeze using monotonicity and three price estimates. -/
lemma tracks_value {f g : ℝ → EReal} {d K J : ℝ}
    (le : ∀ j, 0 < j → f j ≤ g j)
    (anti : ∀ j k, 0 < j → j ≤ k → f k ≤ f j)
    (shear : ∀ j k, 0 < j → j ≤ k → f j ≤ f k + (K/j : ℝ))
    (gap : ∀ j, 0 < j → g j ≤ f j + (J/j : ℝ))
    (lim : Tendsto g atTop (𝓝 d)) :
    (∀ j, 0 < j → d ≤ f j ∧ f j ≤ (d + K/j : ℝ)) ∧
    ∃ c : ℝ, ∀ᶠ j in atTop, |(g j).toReal - d| ≤ c / j := by
  have plus {a : EReal} {b : ℝ} {x y : ℝ → EReal}
      (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
      Tendsto (fun j => x j + y j) atTop (𝓝 (a+b)) :=
    Tendsto.comp (EReal.continuousAt_add (p := (a, ↑b)) (by simp) (by simp))
      (hx.prodMk_nhds hy)
  have bounds (j) (hj : 0 < j) : d ≤ f j ∧ f j ≤ (d + K/j : ℝ) := by
    constructor
    · have zero : Tendsto (fun k => J/k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have up : Tendsto (fun k => f j + (J/k : ℝ)) atTop (𝓝 (f j)) := by
        simpa using plus (tendsto_const_nhds (x := f j)) (EReal.tendsto_coe.mpr zero)
      refine le_of_tendsto_of_tendsto lim up ((eventually_ge_atTop j).mono fun k hk => ?_)
      exact (gap k (hj.trans_le hk)).trans (add_le_add (anti j k hj hk) le_rfl)
    · rw [EReal.coe_add]
      apply ge_of_tendsto (plus lim tendsto_const_nhds)
      filter_upwards [eventually_ge_atTop j] with k hk
      exact (shear j k hj hk).trans (add_le_add (le k (hj.trans_le hk)) le_rfl)
  refine ⟨bounds,K+J,?_⟩
  filter_upwards [eventually_gt_atTop 0] with j hj
  have lo := (bounds j hj).1.trans (le j hj)
  have hi : g j ≤ (d + (K+J)/j : ℝ) := by
    rw [add_div,← add_assoc,EReal.coe_add]
    exact (gap j hj).trans (add_le_add (bounds j hj).2 le_rfl)
  have e := EReal.coe_toReal (hi.trans_lt (EReal.coe_lt_top _)).ne
    (((EReal.bot_lt_coe _).trans_le lo).ne')
  rw [← e, EReal.coe_le_coe_iff] at lo hi
  rwa [abs_of_nonneg (sub_nonneg.mpr lo), sub_le_iff_le_add']

end SprayRoom
end OAI.NumberTheory.BSD.C02
