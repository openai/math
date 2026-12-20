module

public import OAI.NumberTheory.BSD.C02.Fixed.Concord
public import OAI.NumberTheory.BSD.C02.Contact.Spec
public import OAI.NumberTheory.BSD.C02.Fixed.Plate
public import OAI.NumberTheory.BSD.C02.Fixed.Clip
public import OAI.NumberTheory.BSD.C02.Fence.Defs
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.BSD.C02.PriceSpace.More
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Fixed tensors: displacement from contact

Distance at an involutive row change: the dyadic depth estimate controls
the ordinary volume of switches of powers under the domination hypothesis.
At contact we get a lower bound on the final distance whenever the ordinary
switch volume gain at power m is eventually ≥ c √m.

Combined with the basic metric laws in the local space this lets us use
the `Contact` argument:

* `Store.Plate.contactAt`: supplies its hypotheses in this model.
* `Fixed.gate_bounds`, `swap_bound`: applying its output, getting tail
  and displacement estimates, including the d₁ alternative for the
  clipped point (see `Clip`).
* `Fixed.stock`: the schedule and choice of store/catalog.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil.AR

/-! ## More compatibility of fixed points -/

namespace CT

open scoped Classical in
lemma reps_as_prod {A D : Slot} (x : CT A D) (K : Slot) :
    let y : CT (K*A) D := ((origin K 1).prod x).reix (.refl _) (Equiv.punitProd _)
    x.reps K ≤ y ∧ y ≤ x.reps K := by
  intro y
  refine equiv_of_match (Equiv.prodCongr (Equiv.prodPUnit K).symm (Equiv.refl _)) ?_
    (fun j => (zero_add (x.score j.2)).symm)
  rintro ⟨⟨i,j⟩,d⟩ ⟨k,l⟩
  change (1 : Matrix (K × (1 : Slot)) (K × (1 : Slot)) ℚ) (i, ()) (k, ()) * x.coef (j,d) l =
    (1 : Matrix K K ℚ) i k * x.coef (j,d) l
  simp [Matrix.one_apply]

end CT

variable {I : Type 1} {F : Type} [Field F] [CharZero F]
variable {cv : Canvas I F} [cv.toAtmos.Air] {D : Catalog Arena2}
variable (c : Coda cv D) {A B : Slot}

namespace Coda
variable (R : Rack D)

lemma pt_via (x : CT A R.slot) {T : Rack D} (f : R.Iso T) :
    c.pt T (x.reix (Equiv.refl A) f.perm) = c.W.via f (c.pt R x) :=
  (c.pt_reix ..).trans (c.W.perm_refl _)

lemma pt_perm (x : CT A R.slot) (e : A ≃ B) :
    c.pt R (x.reix e (Equiv.refl _)) = c.W.perm (fun _ => e) (c.pt R x) := by
  simpa only [Rack.Iso.refl_perm, WAlgebra.via_refl] using c.pt_reix R R x e (.refl R)

lemma pt_reps (x : CT A R.slot) (K : Slot) :
    c.pt R (x.reps K) = c.W.via (.leftUnit R) (c.W.ten (0 : c.W 1 K.row) (c.pt R x)) := by
  rw [← c.pt_origin 1 K, ← pt_prod, ← pt_via]
  obtain ⟨a,b⟩ := x.reps_as_prod K
  exact (c.pt_mono R a).antisymm (c.pt_mono R b)

/-! ## The model -/

private lemma weighted (A B : Slot) (x y : ℝ) :
    Fintype.card (A+B) * (Shoe.ratio A B * x + Shoe.ratio B A * y) =
    Fintype.card A * x + Fintype.card B * y := by
  rw [Slot.card_add, Nat.cast_add]
  unfold Shoe.ratio
  field_simp
  ring

def model (fee : ℝ) : Contact.Model R.slot where
  v x := len (c.pt R x) + fee
  d x y := dist (c.pt R x) (c.pt R y)
  v_mono h := add_le_add (len_mono (c.pt_mono R h)) le_rfl
  v_sum x y := by
    rw [pt_sum, WCore.len_sum, Shoe.prop_ratio, Shoe.prop_ratio, mul_add, weighted,
      Slot.card_add, Nat.cast_add]
    ring
  v_reps x K := by
    rw [pt_reps, WCore.len_via, WCore.len_ten, len_zero, zero_add]
  d_sum x x' y y' := by
    rw [pt_sum, pt_sum, WCore.dist_sq_sum, Shoe.prop_ratio, Shoe.prop_ratio, weighted]
  d_reps x y K := by
    rw [pt_reps, pt_reps, WCore.dist_via, WCore.dist_ten_left]
  d_sq_le x y k hk hx hy := by
    apply pow_le_pow_left₀ dist_nonneg
    refine Fixed.dist_le (WAlgebra.rate_one ..) hk ?_ ?_
    · rw [le_shift_iff, ← pt_shift]
      exact c.pt_mono R hx
    · rw [le_shift_iff, ← pt_shift]
      exact c.pt_mono R hy

/-! ## Opposite diagonals -/

lemma switchCall_perm (x y : CT A R.slot) (e : A ≃ B) :
    c.switchCall R (x.reix e (.refl _)) (y.reix e (.refl _)) = c.switchCall R x y := by
  funext t
  rw [switchCall, ← CT.reix_shift, ← CT.reix_switch, pt_perm, pt_perm, c.W.len_perm, c.W.len_perm]
  rfl

lemma depth_perm (n : ℕ) (x y : CT A R.slot) (e : A ≃ B) :
    c.depth R n (x.reix e (.refl _)) (y.reix e (.refl _)) = c.depth R n x y := by
  induction n generalizing R A B with
  | zero =>
    rw [depth_zero, depth_zero, switchCall_perm, switchCall_perm]
  | succ n ih =>
    rw [depth_succ, depth_succ]
    apply congrArg (· / 4)
    exact congrArg₂ (· + ·)
      (ih (B := B*B) (R*R) (x.prod x) (y.prod y) (Equiv.prodCongr e e))
      (ih (B := B*B) (R*R) (x.prod y) (y.prod x) (Equiv.prodCongr e e))

lemma opposite (n : ℕ) {x y : CT A R.slot} (e : A ≃ A)
    (hx : x.reix e (.refl _) = y) (hy : y.reix e (.refl _) = x) :
    c.depth R (n+1) x y = c.depth (R*R) n (x.prod x) (y.prod y) / 2 := by
  have a :
      c.depth (R*R) n (x.prod (x.reix e (.refl _))) (y.prod (y.reix e (.refl _))) =
      c.depth (R*R) n (x.prod x) (y.prod y) :=
    c.depth_perm (B := A*A) (R*R) n (x.prod x) (y.prod y) (Equiv.prodCongr (.refl _) e)
  rw [hx,hy] at a
  rw [depth_succ, a]
  ring

private lemma cube_first {A E : Slot} (x y : CT A E)
    (f : ∀ {A E : Slot}, CT A E → CT A E → ℝ) (n : ℕ) :
    f (x.cube (n+1)) (y.cube (n+1)) = f ((x.prod x).cube n) ((y.prod y).cube n) := by
  induction n generalizing f with
  | zero => rfl
  | succ _ ih => exact ih (fun u v => f (u.prod u) (v.prod v))

end Coda

open HeckeWeil.T Filter Real

namespace Store.Plate

variable {s : Sep.Schedule} {z : Store s} {co : Coda cv z.cat}
variable {p : Price Site (.cold ℚ)} {off : Rack z.cat → ℝ}
variable (plate : z.Plate p off (fun R {_} x => len (co.pt R x)))

include plate

lemma estimate {R : Rack z.cat} {h : ℝ} (hs : R.Same h)
    (n : ℕ) {x y : CT A R.slot} (e : A ≃ A)
    (hx : x.reix e (.refl _) = y) (hy : y.reix e (.refl _) = x)
    {a : ℝ} (ha : 0 ≤ a)
    (low : a ≤ ((x.cube n).switch (y.cube n)).volume (wvert h) p -
      2^n * (len (co.pt R x) + off R)) :
    a ^ 2 ≤ 2^n * co.depth R n x y := by
  induction n generalizing R A with
  | zero =>
    rw [pow_zero, one_mul]
    refine (pow_le_pow_left₀ ha ?_ 2).trans (co.switchCall_sq_le R x y)
    rw [Coda.switchCall, neg_zero, CT.shift_zero]
    calc
      _ ≤ _ := low
      _ ≤ _ := by
        rw [pow_zero, one_mul]
        exact (sub_le_sub (plate.dom R h hs (x.switch y)) le_rfl).trans_eq
          (add_sub_add_right_eq_sub ..)
  | succ n ih =>
    rw [co.opposite R n e hx hy, pow_succ (2:ℝ) n, mul_assoc, mul_div_cancel₀ _ (by norm_num)]
    refine ih (hs.mul hs) (Equiv.prodCongr e e)
      (congrArg₂ CT.prod hx hx) (congrArg₂ CT.prod hy hy) ?_
    have v := Coda.cube_first x y (fun u v => (u.switch v).volume (wvert h) p) n
    rw [Coda.pt_prod, WCore.len_ten, plate.add]
    refine low.trans_eq (congrArg₂ (· - ·) v ?_)
    ring

private lemma exact_contact [PairAPI] {R : Rack z.cat} {h : ℝ} (hs : R.Same h)
    (x : CT A R.slot) (hit : len (co.pt R x) + off R ≤ x.volume (wvert h) p) :
    Contact.ContactAt (co.model R (off R)) p (wvert h) x where
  vol_le := plate.dom _ _ hs
  contact := hit
  cube_lb f hf a := by
    intro y low
    change a ≤ dist (co.pt R x) (co.pt R y)
    rcases le_total a 0 with ha|ha
    · exact ha.trans dist_nonneg
    have hy : y.reix f (.refl _) = x := by
      rw [show y = x.reix f (.refl _) from rfl, CT.reix_reix,
        show f.trans f = Equiv.refl _ from Equiv.ext hf]
      rfl
    refine le_of_sq_le_sq (ge_of_tendsto (co.tendsto_depth R x y) ?_) dist_nonneg
    have touch := hit.antisymm (plate.dom _ _ hs _)
    filter_upwards [low] with n hn
    have est := plate.estimate hs n f (x:=x) (y:=y) rfl hy
      (mul_nonneg ha (sqrt_nonneg ((2:ℝ)^n))) (by rw [touch]; exact hn)
    have hp : (0:ℝ) < 2^n := by positivity
    rw [mul_pow, sq_sqrt hp.le, mul_comm (a^2)] at est
    exact le_of_mul_le_mul_left est hp

theorem contactAt [PairAPI] (e : s.Leg) :
    Contact.ContactAt (co.model (z.single e) (off (z.single e))) p
      (wvert (z.height e)) (z.P e) :=
  plate.exact_contact (z.same_single e) (z.P e) (plate.touch e)

end Store.Plate

/-! ## From probe control to upper call bounds -/

namespace WOps

open BSD.Sep

variable {a : Atmos I F} [a.Air] (W : WOps a D) [WCore W] {R : Rack D}

/-- Gate action on points (not yet on a further repetition). -/
def gate (g : Gate A) (x : W R (g.k*A).row) : W R (g.k*A).row :=
  W.act (.ofGLQ a (g.k*A) g.glq) x

lemma call_act {A B : Row I} {g : Change a A B} (h : g.Integral) (x y : W R A) :
    call (W.act g x) (W.act g y) = call x y := by
  funext s
  rw [call, gap, ← W.act_shift, ← W.act_inf, W.len_act_integral h, W.len_act_integral h]
  rfl

end WOps

namespace Fixed

open BSD.Sep Contact

@[implicit_reducible] def undo (g : Gate A) : Gate A where
  k := g.k
  small := g.small
  mat := Win.mat (g.k.slots.prod A.slots) g.glq.symm
  bij := by
    rw [funext (Win.mat_mulVec _ g.glq.symm)]
    exact g.glq.symm.bijective

variable {c} {R : Rack D} {fee : ℝ}
variable {b : CT R.slot R.slot} {gates : Fin 6 → Gate R.slot} {C κ H ε : ℝ}
variable (v : Verdict (c.model R fee) b gates C κ H ε)

lemma pt_gate (g : Gate R.slot) (x : CT (g.k*R.slot) R.slot) :
    c.pt R (x.act g.mat g.wide) = c.W.gate g (c.pt R x) := by
  apply c.pt_act
  rw [← g.mat_glq]
  exact fun _ _ _ => rfl

include v

private lemma len_probe (g : Gate R.slot) (hg : g = .swap _ ∨ g ∈ Set.range gates)
    (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 4*H) :
    len (c.pt R (probe b g s)) - len (c.pt R (b.reps g.k)) ≤ tail C ε g s := by
  rw [← add_sub_add_right_eq_sub _ _ fee]
  exact v.upper g hg s hs h

private lemma call_probe (g : Gate R.slot) (hg : g = .swap _ ∨ g ∈ Set.range gates)
    (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 4*H) :
    call (c.pt R (b.reps g.k)) (c.pt R ((b.reps g.k).act g.mat g.wide)) s ≤ tail C ε g s := by
  refine (call_le_of_le ?_ ?_).trans (len_probe v g hg s hs h)
  · exact c.pt_mono R (CT.le_switch_left ..)
  · rw [← c.pt_shift]
    exact c.pt_mono R (CT.le_switch_right ..)

lemma gate_bounds (g : Gate R.slot) (go : g ∈ Set.range gates) (back : undo g ∈ Set.range gates)
    (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 4*H) :
    let d := c.pt R (b.reps g.k)
    call d (c.W.gate g d) s ≤ tail C ε g s ∧
    call (c.W.gate g d) d s ≤ tail C ε g s := by
  let m := Change.ofGLQ cv.toAtmos (g.k * R.slot) g.glq
  dsimp only
  constructor
  · have t := call_probe v g (.inr go) s hs h
    rw [pt_gate] at t
    exact t
  · have t := call_probe v (undo g) (.inr back) s hs h
    have hi : m.Integral := Change.integral_ofGLQ ..
    rw [c.pt_act _ _ (undo g).mat _ m.symm (fun _ _ _ => rfl),
      ← c.W.call_act hi, c.W.act_symm] at t
    exact t

/-! ## Displacement persisting at the swap after clipping -/

omit v

abbrev turn (x : CT (A*A) A) : CT (A*A) A :=
  x.reix (Equiv.prodComm A A) (.refl _)

lemma act_swap (x : CT (A*A) A) :
    x.act (Gate.swap A).mat (Gate.swap A).wide = turn x := by
  refine CT.ext (Card.ext_mk ?_ rfl)
  ext ⟨i,b⟩ j
  change (x.toCard.act _).coef (i,b) j = x.coef (i.swap,b) j
  rw [Card.coef_act]
  exact Gate.swap_mulVec A (fun k => x.coef (k,b) j) i

lemma gate_turn (x : CT (R.slot*R.slot) R.slot) :
    c.W.gate (Gate.swap R.slot) (c.pt R x) = c.pt R (turn x) := by
  rw [← pt_gate, act_swap]

lemma len_turn (x : CT (R.slot*R.slot) R.slot) :
    len (c.pt R (turn x)) = len (c.pt R x) := by
  rw [turn, Coda.pt_perm, c.W.len_perm]

private abbrev crossed (H : ℝ) (x y : CT A B) :=
  x.switch (y.shift (-H))

private lemma cross_steps (hu : 0 ≤ H) (x y : CT A R.slot) :
    c.pt R x ≤ c.pt R (crossed H x y) ∧
    shift (c.pt R y) (-H) ≤ c.pt R (crossed H x y) ∧
    c.pt R (crossed H x y) ≤ shift (c.pt R (crossed H y x)) H := by
  rw [← c.pt_shift, le_shift_iff (s := H), ← c.pt_shift]
  refine ⟨c.pt_mono R (CT.le_switch_left ..), c.pt_mono R (CT.le_switch_right ..),
    c.pt_mono R ?_⟩
  unfold crossed
  rw [CT.shift_switch, CT.shift_shift]
  refine CT.switch_le (CT.le_switch_right ..) (le_trans ?_ (CT.le_switch_left ..))
  exact (CT.shift_mono le_rfl (show -H + -H ≤ 0 by linarith only [hu])).trans_eq (CT.shift_zero _)

include v

lemma swap_bound (hu : 0 < H) (hs : tail C ε (Gate.swap R.slot) H ≤ κ / H / 12)
    {Y : Type*} [BT Y] (i j : c.W R (R.slot*R.slot).row → Y)
    (rate : Axis.rate Y = 1)
    (hi : ∀ a b, d1 (i a) (i b) = d1 a b)
    (hj : ∀ a b, d1 (j a) (j b) = d1 a b) :
    let y := b.reps R.slot
    let x := turn y
    let u := snip (c.pt R y) H (c.pt R x)
    d1 (i (c.pt R x)) (j (c.pt R x)) = d1 (c.pt R x) (c.pt R y) →
      κ / H / 2 ≤ dist (i u) (j u) := by
  intro y x u e
  have pe : probe b (Gate.swap R.slot) H = crossed H y x := by
    rw [probe, act_swap]
    rfl
  have ly : len (c.pt R (crossed H y x)) - len (c.pt R y) ≤ tail C ε (Gate.swap R.slot) H := by
    rw [← pe]
    exact len_probe v _ (.inl rfl) H hu.le (by linarith only [hu])
  have t : turn (crossed H y x) = crossed H x y := rfl
  have lx : len (c.pt R (crossed H x y)) - len (c.pt R x) ≤ tail C ε (Gate.swap R.slot) H := by
    rw [← t, len_turn, show x = turn y from rfl, len_turn (x := y)]
    exact ly
  obtain ⟨h₁,k₁,m₁⟩ := cross_steps (c:=c) hu.le x y
  obtain ⟨h₂,k₂,m₂⟩ := cross_steps (c:=c) hu.le y x
  refine snip_lower i j rate hi hj e hu hs
    ((call_le_of_le h₁ k₁).trans lx) ((call_le_of_le h₂ k₂).trans ly)
    h₁ h₂ lx ly m₁ m₂ ?_
  rw [dist_comm, ← t, ← pe]
  exact v.lower

end Fixed
end OAI.NumberTheory.BSD.C02

/-! ## Absolute schedule and packing -/

namespace OAI.NumberTheory.BSD.C02.Fixed

open BSD.Sep Contact Filter Topology Real

variable {A : Slot}

structure Budget (C κ H K η ε : ℝ) : Prop where
  positive : 0 < H
  room : 4 * H ≤ K
  lower : 8 / K ≤ κ / H / 2
  tail_small (A : Slot) : tail C η (Gate.swap A) H ≤ κ / H / 12
  upper (r x : ℝ) : 0 ≤ r → x^2 ≤ 4 * ((C * (η + r))^2 + 2 * H * η) →
    x ≤ K / 2 * (ε + r)

private lemma eventual_budget {C κ : ℝ} (hc : 1 ≤ C) (hk : 0 < κ) :
    ∀ᶠ H : ℝ in atTop, ∃ K : ℝ, 1 ≤ K ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ Budget C κ H K η ε := by
  have hc' : 0 < C*2 := by positivity
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_div_const hc')
  have ht' := ht.const_mul ((C*2)^2)
  rw [mul_zero] at ht'
  filter_upwards [eventually_gt_atTop 0, ht'.eventually
    (ge_mem_nhds (div_pos hk (by norm_num : (0:ℝ)<24)))] with H hH ht
  change (C*2)^2 * ((H/(C*2))^1 * exp (-(H/(C*2)))) ≤ κ/24 at ht
  have large : C*2 * exp (-H/(C*2)) ≤ κ/H/24 := by
    rw [neg_div, div_right_comm, le_div_iff₀ hH]
    refine Eq.trans_le ?_ ht
    field_simp
  obtain ⟨K,hk₁,hk₂,hk₃⟩ :
      ∃ K, 4*H ≤ K ∧ 8*C ≤ K ∧ 16*H/κ ≤ K :=
    ⟨max (4*H) (max (8*C) (16*H/κ)), le_max_left .., le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  refine ⟨K, by cash only [hk₂,hc], fun ε he => ?_⟩
  obtain ⟨η,hη,h⟩ := exists_between
    (show 0 < min 1 (min ε (min (κ/H/24) (ε^2/(2*H)))) by positivity)
  obtain ⟨one,h⟩ := le_min_iff.mp h.le
  obtain ⟨ηε,h⟩ := le_min_iff.mp h
  obtain ⟨small,η₂⟩ := le_min_iff.mp h
  refine ⟨η,hη,one, hH, hk₁, by cash only [hk₃,hH,hk], ?_, ?_⟩
  · intro A
    let r := (Gate.swap A).err
    have hr : 0 ≤ r := sqrt_nonneg _
    have hr' : r ≤ 1 := by
      change √(log (Fintype.card A) / log (Fintype.card A)) ≤ 1
      by_cases h : log (Fintype.card A) = 0
      · simp [h]
      rw [div_self h, sqrt_one]
    have hm : C*(η+r) ≤ C*2 := mul_le_mul_of_nonneg_left
      (by linarith only [one,hr']) (zero_le_one.trans hc)
    have p : 0 < C*(η+r) := by positivity
    have ht := (mul_le_mul hm
      (exp_le_exp.mpr (show -H/(C*(η+r)) ≤ -H/(C*2) by cash only [hH,hm,p]))
      (exp_pos _).le hc'.le).trans large
    exact (add_le_add ht small).trans_eq (by ring)
  · intro r x hr hx
    have a : 2 * H * η ≤ ε^2 := by cash only [η₂,hH]
    calc
      x ≤ 2 * (C * (η + r) + ε) := by
        apply le_of_sq_le_sq _ (by positivity)
        refine hx.trans ?_
        cash only [a, show 0 ≤ C * (η + r) * ε by positivity]
      _ ≤ 4 * C * (ε + r) := by cash only [hc,hr,he,ηε]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by cash only [hk₂]) (by positivity)

/-- The six test gates. -/
def ask (g : Fin 3 → Gate A) (i : Fin 6) : Gate A :=
  Sum.elim g (fun j => undo (g j)) (finSumFinEquiv.symm i)

lemma asked (g : Fin 3 → Gate A) (i : Fin 3) : g i ∈ Set.range (ask g) :=
  ⟨@finSumFinEquiv 3 3 (.inl i), by rw [ask, Equiv.symm_apply_apply]; rfl⟩

lemma asked_undo (g : Fin 3 → Gate A) (i : Fin 3) : undo (g i) ∈ Set.range (ask g) :=
  ⟨@finSumFinEquiv 3 3 (.inr i), by rw [ask, Equiv.symm_apply_apply]; rfl⟩

def Primed (K ε : ℝ) (g : Fin 3 → Gate A)
    (height : ℝ) {L : Slot} (P : CT L A) : Prop :=
  ∃ (C κ H η : ℝ) (b : CT A A), Budget C κ H K η ε ∧
    ∀ (M : Model A) p, ContactAt M p (wvert height) P →
      Verdict M b (ask g) C κ H η

theorem stock [ContactAPI] :
    ∃ (s : Schedule) (z : Store s), ∀ e : s.Leg,
      Primed s.K e.req.ε e.req.gate (z.height e) (z.P e) := by
  obtain ⟨C,κ,hc,hk,h⟩ := ContactAPI.exists_packet
  obtain ⟨H,h, K, hK, k⟩ := (h.and (eventual_budget hc hk)).exists
  have t (ε : ℝ) :
      ∃ N : ℕ, 0 < ε → ∀ A : Slot, N ≤ Fintype.card A → ∀ g : Fin 3 → Gate A,
        ∃ (height : ℝ) (L : Slot) (P : CT L A), Primed K ε g height P := by
    by_cases he : 0 < ε
    · obtain ⟨η,hη,one,w⟩ := k ε he
      obtain ⟨N,f⟩ := h η hη one
      refine ⟨N, fun _ A big g => ?_⟩
      obtain ⟨L,P,b,r,hr,v⟩ := f A big (ask g)
      exact ⟨r,L,P,C,κ,H,η,b,w,fun M p => v M p _ (by rw [norm_wvert, abs_of_pos hr])⟩
    exact ⟨0, fun h => (he h).elim⟩
  choose N f using t
  let s : Schedule := ⟨K,hK,N⟩
  choose height L P good using fun e : s.Leg => f _ e.req.ε_pos e.D e.prop e.req.gate
  exact ⟨s, ⟨height,L,P⟩, good⟩

end OAI.NumberTheory.BSD.C02.Fixed
