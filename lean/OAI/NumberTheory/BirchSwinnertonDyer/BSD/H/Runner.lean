module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeviceDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Table.Device.Device

/-!
# Running a testing table

We apply pressure exchange between two worlds, in the context of a common
matrix test (one table at different dilations). Matrix observations with zero
row scores merely record the label in pricing, so the net costs here coincide
with differences of scored and unscored prices — as in the spread comparison,
which we recover. See `Target.compare`.

We must shorten one of the table displacements to match our choice of scales.
This works thanks to the monotonicity in scale of the priced matrix, with
row scores fixed. (Part of CAP.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Approx _root_.Filter Filter
open scoped NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {s : Finset (FPlace F)} {Λ : Type}

namespace Table

variable (M : Table F Λ)

/-- Table run with one dilation `d` for the column leg and an independent
multiplier `m` on row scores. At equal multipliers, this is an ordinary
arithmetic test. -/
def run (s : Finset (FPlace F)) (d : ℝ≥0) (m : ℝ) : World s Λ :=
  fun v i =>
    Factor.mapCoeff (CPlus.embed v.val)
      ((M.data i.2).atTest M.side id 0 d (fun j => m * (M.data i.2).m j))

def boundedBy (B : ℝ) := ∀ t j, |(M.data t).m j| ≤ B

def config : Config F Λ := {(⟨_,id,.tab M⟩,⟨0,1⟩)}

lemma paid : M.config.Fixed M.charge := Config.Fixed.table ..

lemma test (s : Finset (FPlace F)) (d : ℝ≥0) :
    World.test s M.config d = M.run s d d := by
  funext v i
  have z : Space.dilate d (0 : Point) = 0 := by
    change Space.dilate d (Space.ofBase _ 0) = _
    rw [Space.dilate_ofBase,smul_zero]
    rfl
  simp only [World.test,config,Config.play, Config.dilate, Multiset.map_singleton,
    Config.reel_apply,Config.loc,Config.factor_singleton,Obs.dilate,Pose.dilate,z,mul_one]
  rfl

variable [Finite Λ] {B : ℝ}

lemma run_bound (hb : M.boundedBy B) (v : s) (d : ℝ≥0) (m : ℝ) (i : DeskIx)
    (ω : Coin v.val i.2) (C : Factor Point (CPlus v.val.p) Λ) :
    let f := (supply F).loc v.val i.2 ω
    let p := (C * Factor.record 0 id).price f
    let q := (C * M.run s d m v i).price f
    p + ↑(-(|m| * B)) ≤ q ∧ q ≤ p + ↑(|m| * B) := by
  have k (j) : |m * (M.data i.2).m j| ≤ |m| * B := by
    rw [abs_mul]; gcongr; exact hb ..
  exact (M.data i.2).price_atTest (Reader.loc _ _ _) M.pos C id 0 d
    (fun j => (abs_le.mp (k j)).1) (fun j => (abs_le.mp (k j)).2)

lemma stable (hb : M.boundedBy B) (d : ℝ≥0) (m : ℝ) : (M.run s d m).Stable := by
  intro u hu C g
  exact (g.transfer tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun i ω => M.run_bound hb ⟨_,hu⟩ d m i ω (C i))).1

lemma net_anti [Nonempty Λ] (hb : M.boundedBy B) {L : World s Λ} (hl : L.Stable)
    (m : ℝ) (u : Submean F) (hu : u.place ∈ s) :
    Antitone (fun d => L.net (M.run s d m) u hu) := by
  intro d d' h
  apply sub_le_sub_right
  have g (d) := (hl u hu).cross (M.stable hb d m u hu)
  refine (g d').mono (g d) (.of_forall fun i ω => ?_)
  exact (M.data i.2).price_atTest_anti (Reader.loc _ _ _) M.pos _ _ _ _ h

lemma exchange [Nonempty Λ] (hb : M.boundedBy B) {L S : World s Λ} {p : ℝ}
    {a : Base} {c d : ℝ≥0} (h : World.Cert a c L S p)
    (hc : 0 < (c:ℝ)) (hd : d ≤ 1)
    (u : Submean F) (hu : u.place ∈ s) :
    total s * (L.net (M.run s c c) u hu / c) ≤
      (∑ v : s, wf v.val * S.net (M.run s d 1) (.full v.val) v.property) + (p+M.charge) := by
  have g (d) : (World.test s M.config d).Stable := by rw [test]; exact M.stable hb _ _
  have e := h.exchange hc M.paid (g _) (g _) u hu
  rw [test,test, NNReal.coe_one] at e
  rw [total_eq]
  exact e.trans (add_le_add (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (M.net_anti hb h.short _ _ _ hd) (wf_pos v.val).le) le_rfl)

end Table

namespace Approx

open Row
open BSD.P2.Count (Scale)
open scoped NumberField

namespace Target

variable [Finite Λ] {m : Menu Tick} {X : m.rig (𝓞 F)}

/-- The table prices the raw experiment, including at zero time: agreement up to
cash independent of target time `t`. -/
def Plays (T : Target X) (σ : Scale) (k : Shot) (b : Wagon s X.shape)
    (j : ℝ) (M : Table F Λ) (d : ℝ≥0) (L : World s Λ) : Prop :=
  let r := (d:ℝ)*horizon j
  ∀ (v : s) (i : DeskIx) (ω : Coin v.val i.2), ∃ p : ℝ, ∀ t : ℝ,
    let f := (supply F).loc v.val i.2 ω
    (T.experiment σ b (r*j) r t v ⟨k,i.2⟩).price f =
      (L v i * M.run s d t v i).price f + p

namespace Plays

variable {T : Target X} {σ : Scale} {k : Shot} {b : Wagon s X.shape}
  {j : ℝ} {M : Table F Λ} {d : ℝ≥0} {L : World s Λ}

private lemma at_sample (h : T.Plays σ k b j M d L)
    (hb : M.boundedBy (U σ k * T.B))
    (v : s) (i : DeskIx) (ω : Coin v.val i.2) {t : ℝ} (ht : 0 < t) :
    let f := (supply F).loc v.val i.2 ω
    let P := L v i * Factor.record 0 id
    let Q t := L v i * M.run s d t v i
    P.Bdd f →
      (T.read σ b j (d*horizon j) t).val v ⟨⟨k,i.2⟩,ω⟩ =
        (j/U σ k/t) * ((Q t).cost f - P.cost f) := by
  intro f P Q fin
  obtain ⟨p,h⟩ := h v i ω
  let r := d*horizon j
  let z (w) := (Q w).cost f - P.cost f
  have g (w : ℝ) : |z w| ≤ |w| * (U σ k * T.B) ∧
      (T.experiment σ b (r*j) r w v ⟨k,i.2⟩).cost f = (Q w).cost f + p := by
    have bounds := M.run_bound hb v d w i ω (L v i)
    have both := fin.transfer bounds.1 bounds.2
    refine ⟨abs_le.mpr both.2, Factor.cost_of_eq ?_⟩
    exact (h w).trans ((congrArg (· + (p:EReal)) both.1.price_eq).trans (EReal.coe_add _ _).symm)
  let draw : Draw v.val := ⟨⟨k,i.2⟩,ω⟩
  have zero : (Q 0).cost f = P.cost f := sub_eq_zero.mp (by simpa using (g 0).1 : z 0 = 0)
  have spread : T.spread σ b (r*j) r t v draw = z t := by
    refine (congrArg₂ (· - ·) (g t).2 (g 0).2).trans ?_
    rw [zero,add_sub_add_right_eq_sub]
  have B : |z t / U σ k / t| ≤ T.B := by
    rw [abs_div,abs_div,abs_of_pos (U_pos ..),div_le_iff₀ (abs_pos.mpr ht.ne'),
      div_le_iff₀ (U_pos ..)]
    exact (g t).1.trans_eq (by ring)
  change j * min T.B (max (-T.B) (T.spread σ b (r*j) r t v draw / U σ k / t)) = _ * z t
  rw [spread,max_eq_right (abs_le.mp B).1,min_eq_right (abs_le.mp B).2]
  ring

lemma expected [Nonempty Λ] (h : T.Plays σ k b j M d L)
    (hb : M.boundedBy (U σ k * T.B)) (hl : L.Stable)
    {t : ℝ} (ht : 0 < t) (u : Submean F) (hu : u.place ∈ s) :
    (T.read σ b j (d*horizon j) t).expected k ⟨_,hu⟩ u.mean =
      (j/U σ k/t) * L.net (M.run s d t) u hu := by
  let R := T.read σ b j (d*horizon j) t
  let v : s := ⟨_,hu⟩
  have proj : Tendsto Prod.snd u.lens.ul uTemp := uZoom.tendsto_prodU _
  have a := (hl u hu).wire
  have e := (hl u hu).cross (M.stable hb d t u hu)
  refine tendsto_nhds_unique ((R.expected_limit k v u.mean).comp proj)
    (((e.limit.sub a.limit).const_mul (j/U σ k/t)).congr' ?_)
  filter_upwards [a.bdd] with i hi
  rw [Lens.avg,Lens.avg, Ensemble.avg,Ensemble.avg, ← map_sub, ← smul_eq_mul, ← map_smul]
  exact congrArg (u.mean i.2) (funext fun ω => (h.at_sample hb v i ω ht (hi ω)).symm)

end Plays

theorem compare [Nonempty Λ] (T : Target X) {σ : Scale} {k : Shot} {b : Wagon s X.shape}
    {j : ℝ} (hj : 0 < j) {c d : ℝ≥0} (hc : 0 < (c:ℝ)) (hd : d ≤ 1)
    {L S : World s Λ} {p : ℝ} {a : Base} (cert : World.Cert a c L S p)
    {M : Table F Λ} (hb : M.boundedBy (U σ k * T.B))
    (l : T.Plays σ k b j M c L) (r : T.Plays σ k b j M d S)
    {q : ℝ} (bound : j / U σ k * (p+M.charge) ≤ q) :
    (T.read σ b j (c*horizon j) c).Compare (T.read σ b j (d*horizon j) 1) k q := by
  intro v w
  have g : (T.read σ b j (c*horizon j) c).expected k v w.mean =
      j / U σ k / c * L.net _ w.sub v.property :=
    l.expected hb cert.long hc w.sub v.property
  have h (v : s) : (T.read σ b j (d*horizon j) 1).full k v =
      j / U σ k / 1 * S.net _ (.full v.val) v.property :=
    r.expected hb cert.short one_pos (.full v.val) v.property
  have est := mul_le_mul_of_nonneg_left (M.exchange hb cert hc hd w.sub v.property)
    (div_nonneg hj.le (U_pos σ k).le)
  rw [mul_add] at est
  rw [g, div_mul_eq_mul_div, mul_div_assoc, mul_left_comm (total s)]
  simp_rw [h, div_one, mul_left_comm (wf _) (j / _), ← Finset.mul_sum]
  exact est.trans (add_le_add le_rfl bound)

end Target
end Approx
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
