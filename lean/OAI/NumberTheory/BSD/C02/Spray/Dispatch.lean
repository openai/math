module
public import OAI.NumberTheory.BSD.C02.Spray.Kit
public import OAI.NumberTheory.BSD.C02.Spray.Ledger
public import OAI.NumberTheory.BSD.C02.Spray.Barometer
public import OAI.NumberTheory.BSD.C02.Pair.API

/-!
The local row construction supplies the bilateral pressure interface.
Then, using the consequences on the abstract interface side, we can certify
the valuation estimates for comparison tensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Filter Topology
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] {c : Canvas I K}
variable {D : Catalog Arena2} {lo : Ink c D} {hi : ℝ → Ink c D}
variable {A A' : Row I}

local notation "Bare" => Rack (Catalog.bare Arena2)

variable {w w' : Bare}

def plain (w : Bare) : w ≃ Unit where
  toFun _ := ()
  invFun _ := Classical.ofNonempty
  left_inv _ := w.get_injective (funext fun i => Empty.elim (w.kind i))
  right_inv _ := rfl

def rinse (w : Bare) : Pool c w.slot A → Pool c 1 A :=
  pass (plain w)

lemma rinse_mono (w : Bare) : Monotone (rinse (A := A) (c := c) w) := by
  intro x y
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  exact fun h => Reach.remap h _

lemma rinse_one (x : Pool c 1 A) : rinse 1 x = x := by
  obtain ⟨x,rfl⟩ := put_surj x
  rfl

lemma rinse_origin (c : Canvas I K) (w : Bare) (A : Row I) :
    rinse w (floor c _ A) = floor c 1 A :=
  put_each fun _ => Spray.remap_origin ..

lemma rinse_push (m : Mat c.toAtmos A' A) (x : Pool c w.slot A) :
    rinse w (push m x) = push m (rinse w x) := by
  obtain ⟨x,rfl⟩ := put_surj x
  rfl

lemma rinse_sup (x y : Pool c w.slot A) :
    rinse w (x ⊔ y) = rinse w x ⊔ rinse w y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  unfold rinse
  rw [← put_merge _ _ _ 0,pass_put,pass_put,pass_put,← put_merge _ _ _ 0]
  exact put_each fun _ => .equiv (Equiv.refl _) (fun _ _ _ => .rfl)
    (fun _ => rfl) (by rintro (_|_) _ _ <;> rfl)

lemma rinse_split (x : Pool c w.slot A) (x' : Pool c w.slot A') :
    rinse w (split x x') = split (rinse w x) (rinse w x') := by
  rw [split,rinse_sup, rinse_push, rinse_push,split]

lemma rinse_pass (e : w ≃ w') (x : Pool c w.slot A) :
    rinse w' (pass e x) = rinse w x := by
  obtain ⟨x,rfl⟩ := put_surj x
  have h : plain w = e.trans (plain w') := Equiv.ext fun _ => rfl
  unfold rinse
  rw [h]
  rfl

lemma rinse_tensor (x : Pool c w.slot A) (x' : Pool c w'.slot A') :
    rinse (w*w') (tensor x x') = box (rinse w x) (rinse w' x') := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨x',rfl⟩ := put_surj x'
  have h : plain (w*w') =
      ((plain w).prodCongr (plain w')).trans (Equiv.punitProd _) := Equiv.ext fun _ => rfl
  unfold rinse
  rw [h]
  rfl

@[implicit_reducible] def both (hi : ℝ → Ink c D) :
    Bilateral (panel c (Catalog.bare Arena2)) (panel c D) where
  q {w r _} j x y := wave (hi j) r j (rinse w x) y
  Mild := Mild
  leftMild _ := True

lemma q_one (hi : ℝ → Ink c D) (j : ℝ) (r : Rack D)
    (x : Pool c 1 A) (y : Pool c r.slot A) :
    (both hi).q (w := 1) (r := r) j x y = wave (hi j) r j x y :=
  congrArg (fun z => wave (hi j) r j z y) (rinse_one x)

variable [CharZero K] [c.toAtmos.Air]

lemma wave_shift {p : Ink c D} (hp : Judge p) (j : ℝ) (r : Rack D)
    (x : Pool c 1 A) (y : Pool c r.slot A) (s : ℝ) :
    wave p r j x (lift y s) = wave p r j x y + s := by
  rw [wave,loot_shift_right hp,st_real,wave]

namespace Gauge
variable (g : Gauge lo hi)
include g

theorem right : (both hi).Right where
  mild_one := Mild.one
  mild_o _ _ := Mild.origin ..
  mild_post _ _ h := Mild.push h _
  mild_via _ _ h := Mild.pass h _
  mild_ten h h' := Mild.tensor h h'
  mild_sum h h' := (Mild.push h _).sup (Mild.push h' _)
  mono hj _ _ _ h := Cost.stB_mono (loot_mono (g.high hj) _ _ le_rfl h)
  bot hj _ _ := (congrArg Cost.stB (loot_bot_right (g.high hj) ..)).trans Cost.stB_bot
  shift hj _ _ _ := wave_shift (g.high hj) ..
  via hj e _ _ := congrArg Cost.stB (loot_via (g.high hj) _ e ..)
  grade {j A B w r} hj m x x' y z h := by
    change _ ≤ pay (hi j) r j (rinse w (split x x')) z
    rw [rinse_split]
    exact pay_grade (g.high hj) (g.sharp hj) r m (rinse w x) (rinse w x') h
  post {j A B w r} hj e m x y := by
    change _ = pay (hi j) r j (rinse w (push m.transpose x)) y
    rw [rinse_push]
    exact pay_post (g.high hj) hj r e m (rinse w x) y

theorem left : (both hi).op.Right where
  mild_one _ := trivial
  mild_o _ _ := trivial
  mild_post _ _ _ := trivial
  mild_via _ _ _ := trivial
  mild_ten _ _ := trivial
  mild_sum _ _ := trivial
  mono hj _ _ _ h := Cost.stB_mono (loot_mono (g.high hj) _ _ (rinse_mono _ h) le_rfl)
  bot {j A r} hj y _ :=
    (congrArg Cost.stB (loot_bot_left (g.high hj) j r y)).trans Cost.stB_bot
  shift {j A r w} hj y x s := by
    have e : rinse w (lift x s) = lift (rinse w x) s := rinse_push _ _
    change Cost.stB (loot (hi j) r j (rinse w (lift x s)) y) = _
    rw [e, loot_shift_left (g.high hj)]
    exact st_real ..
  via {j A r w w'} _ e y x :=
    congrArg (fun z => wave (hi j) r j z y) (rinse_pass e.perm x)
  grade {j A B r w} hj m y y' x z h := by
    let fst := Mat.inl c.toAtmos A B
    have le : push fst (rinse w x) ≤ rinse w z :=
      (rinse_push fst x).symm.trans_le (rinse_mono _ h)
    change _ + pay (hi j) r j (rinse w (push (Mat.snd _ A B) z)) y' ≤ _
    rw [rinse_push]
    exact pay_grade' (g.high hj) (g.sharp hj) r m y y' le
  post {j A B r w} hj e m y x := by
    change pay (hi j) r j (rinse w (push m x)) y = _
    rw [rinse_push]
    exact pay_pre (g.high hj) hj r e m (rinse w x) y

theorem sound_both : (both hi).Sound where
  right := g.right
  left := g.left
  origin {j} hj w r A := by
    change Cost.stB (loot (hi j) r j (rinse w (floor c _ A)) (floor c _ A)) = 0
    rw [rinse_origin,loot_norm (g.high hj) hj,st_zero]
  ten {j w r A w' r' B} hj x x' y y' h h' := by
    change Cost.stB (loot (hi j) (r*r') j (rinse (w*w') (tensor x x')) (tensor y y')) = _
    rw [rinse_tensor,loot_tensor (g.high hj)]
    exact st_add h h'
  sum {j w r A B} hj m x x' y y' := by
    change pay (hi j) r j (rinse w (split x x')) (split y y') = _
    rw [rinse_split]
    exact pay_sum (g.high hj) (g.sharp hj) r m _ _ y y'
  regular {w r A x y} _ hy := g.wave_regular r (rinse w x) hy
  anti {j k A} hj hle x y := by
    rw [q_one,q_one,← g.wave_one hj,← g.wave_one (hj.trans_le hle)]
    exact g.wave_anti hj hle ..
  cross {A} x y hx hy j hj := by
    rw [q_one]
    apply g.wave_cross hj
    · erw [← q_one]
      exact hx _ (half_pos hj)
    · erw [← q_one]
      exact hy _ (half_pos hj)

end Gauge

lemma compare_lower (r : Rack D) {y : Mist c.U K r.slot A}
    {b : ℝ} (hy : y.Compare c.toAtmos b) :
    lift (floor c r.slot A) (-b) ≤ put c y := by
  rw [lift,floor,← push_token _ tendsto_const_nhds]
  refine (put_center (b := 0) ?_ hy.1 ?_).trans_eq ?_
  · exact .of_forall fun _ => Format.supp_atom ..
  · intro t ht
    filter_upwards [hy.2.2 (t+b) (by linarith)] with i ⟨m,h,e⟩
    refine ⟨m,h, fun j k => ?_⟩
    change (_ : WithBot ℝ) ≤ ↑(t + (y i).fmt.score k - (0 + -b))
    rw [show t + _ - (0 + -b) = t + b + (y i).fmt.score k - 0 by abel]
    exact e j k
  · exact put_each fun _ => .equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl)
      (fun _ => (add_zero _).symm) (fun _ _ _ => rfl)

lemma compare_upper (r : Rack D) {y : Mist c.U K r.slot A}
    {b : ℝ} (hy : y.Compare c.toAtmos b) :
    put c y ≤ lift (floor c _ A) b := by
  rw [lift,floor,← push_token _ tendsto_const_nhds]
  exact put_center hy.1 (.of_forall fun _ => Format.supp_atom ..) hy.2.1

namespace Gauge
variable (g : Gauge lo hi)
include g

variable [ShearAPI] [PairAPI]

theorem value (r : Rack D) {y : Mist c.U K r.slot A}
    {b : ℝ} (hb : 0 ≤ b) (hy : y.Compare c.toAtmos b) :
    (both hi).Gen (r := r) (put c y) ∧
      ∀ j : ℝ, 0 < j →
        let v := (both hi).v (r := r) (put c y)
        v ≤ wave lo r j (floor c 1 A) (put c y) ∧
        wave lo r j (floor c 1 A) (put c y) ≤ (v + 8*b^2/j : ℝ) := by
  let := g.sound_both
  have e := (both hi).effects
  have ml := Mild.compare hy
  have l := compare_lower r hy
  have u := compare_upper r hy
  have safe : (both hi).Safe (r := r) (put c y) :=
    e.safe_of_between ml l u
  have tr := e.good_trend (e.safe_good safe)
  have t : Tendsto (fun j => wave (hi j) r j (floor c 1 A) (put c y)) atTop
      (𝓝 ((both hi).v (r := r) (put c y) : EReal)) := by
    apply (EReal.tendsto_coe.mpr tr.tendsto_charge).congr'
    exact (eventually_gt_atTop 0).mono fun j hj => (tr.coe_charge hj).trans (q_one ..)
  obtain ⟨a,k,hk⟩ := tracks_value (f := fun j => wave lo r j (floor c 1 A) (put c y))
    (fun _ hj => g.wave_low hj ..)
    (fun _ _ hj hle => g.wave_anti hj hle ..)
    (fun _ _ hj hle => g.wave_shear hj hle r hb hy)
    (fun _ hj => g.gap_compare hj r hb hy _) t
  refine ⟨(e.derive_gen ml l u ((both hi).v (r := r) (put c y)) ⟨k,?_⟩).1,a⟩
  filter_upwards [hk] with j hj
  rw [Bilateral.charge,q_one]
  exact hj

theorem setup : Nonempty (Sprayer lo hi) :=
  ⟨{ L := take c _
     R := take c _
     B := both hi
     sound := g.sound_both
     low := fun {r _} => wave lo r
     low_emit := fun _ r _ x y =>
       congrArg Cost.stB (loot_put g.low r _ x y)
     q_emit := fun hj r _ x y =>
       (q_one ..).trans (congrArg Cost.stB (loot_put (g.high hj) r _ x y))
     q_ordinary := fun hj _ x y =>
       (q_one ..).trans (congrArg Cost.stB
         ((loot_put (g.high hj) 1 _ x y).trans (prize_one (g.high hj) ..)))
     low_le := fun hj _ _ _ _ => (g.wave_low hj ..).trans_eq (q_one ..).symm
     low_ordinary := fun hj _ _ _ => (g.wave_one hj ..).trans (q_one ..).symm
     low_origin := fun hj _ x r =>
       (congrArg Cost.stB (loot_floor g.low _ r x)).trans
         ((g.wave_one hj ..).trans (q_one ..).symm)
     low_mono := fun _ _ _ _ _ _ h => Cost.stB_mono (loot_mono g.low _ _ le_rfl h)
     low_shift := fun _ _ _ _ _ _ => wave_shift g.low ..
     low_split := by
       intro j hj r A x y
       erw [q_one]
       exact g.wave_split hj r x y
     gen_compare := by
       intro r A b y h
       exact (g.value r (y := y) (abs_nonneg b) ⟨h.1,
         fun t ht => h.2.1 t ((le_abs_self b).trans_lt ht),
         fun t ht => h.2.2 t ((le_abs_self b).trans_lt ht)⟩).1
     low_compare := fun hj r _ _ hb _ hy => (g.value r hb hy).2 _ hj
     q_gap_compare := fun hj r _ _ hb _ hy x =>
       (q_one ..).trans_le (g.gap_compare hj r hb hy x)
     normalize := by
       intro j hj A x hx
       obtain ⟨s,h⟩ := loot_normalize (g.high hj) 1 j x hx
       use s
       erw [Bilateral.Q, q_one, wave,h,st_zero]
       simp
   }⟩

end Gauge
end SprayRoom
end OAI.NumberTheory.BSD.C02
