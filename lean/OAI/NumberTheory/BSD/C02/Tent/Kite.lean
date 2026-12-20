module
public import OAI.NumberTheory.BSD.C02.Chime.Signals
import OAI.NumberTheory.RankCircuits.Bose.Unit
import OAI.NumberTheory.RankCircuits.Bose.Row

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Bose Bell Filter Transcendence.Tensor Real
open scoped Classical

structure Wing where
  X : Type
  w : X → ℝ
  nonpos (i) : w i ≤ 0
  base : X
  zero : w base = 0
  sum (s : ℝ) (hs : 0 < s) : Summable fun i => exp (w i / s)

attribute [simp] Wing.zero

abbrev Wing.unit : Wing where
  X := Unit
  w _ := 0
  nonpos _ := le_rfl
  base := ()
  zero := rfl
  sum _ _ := Summable.of_finite

abbrev Wing.linear (a : ℝ) (ha : a < 0) : Wing where
  X := ℕ
  w n := a * n
  nonpos _ := mul_nonpos_of_nonpos_of_nonneg ha.le (by positivity)
  base := 0
  zero := by simp
  sum s hs :=
    (summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos ha hs))).congr fun n =>
        by rw [← exp_nat_mul, ← mul_div_assoc, mul_comm (n:ℝ)]

abbrev Wing.prod (I J : Wing) : Wing where
  X := I.X × J.X
  w i := I.w i.1 + J.w i.2
  nonpos _ := add_nonpos (I.nonpos _) (J.nonpos _)
  base := (I.base,J.base)
  zero := by simp
  sum s hs :=
    ((I.sum s hs).mul_of_nonneg (J.sum s hs) (fun _ => (exp_pos _).le)
      (fun _ => (exp_pos _).le)).congr fun _ => by rw [add_div, exp_add]

structure Wing.Cut (I : Wing) where
  s : Finset I.X
  mem : I.base ∈ s

abbrev Wing.Cut.clip {I : Wing} (c : I.Cut) : Wing where
  X := c.s
  w i := I.w i
  nonpos _ := I.nonpos _
  base := ⟨_,c.mem⟩
  zero := I.zero
  sum _ _ := Summable.of_finite

structure Kite (A : Type) where
  l : Wing
  r : Wing
  val : l.X → r.X → A

namespace Kite
variable {p : Nat.Primes} {A α : Type}

abbrev pair (K : Kite A) := K.l.prod K.r

abbrev dev (K : Kite A) (x y : Site) (m : ℝ) : Dev A :=
  (Dev.atom x (m * K.l.w ·) id).joins (Dev.atom y (m * K.r.w ·) id) K.val

structure Box (K : Kite A) where
  l : K.l.Cut
  r : K.r.Cut

abbrev clip (K : Kite A) (B : K.Box) : Kite A where
  l := B.l.clip
  r := B.r.clip
  val i j := K.val i j

namespace Box
variable {K : Kite A} (B : Box K)

private def In (u : K.pair.X) : Prop := u.1 ∈ B.l.s ∧ u.2 ∈ B.r.s

private abbrev alphabet := {u : K.pair.X // B.In u → u = K.pair.base}

private def token (u : K.pair.X) : B.alphabet :=
  if h : B.In u then ⟨_,fun _ => rfl⟩ else ⟨u, fun h' => (h h').elim⟩

private abbrev link (p : Nat.Primes) (z x : Site) (m : ℝ) : Device Site (Cp p) where
  X := B.alphabet × B.alphabet
  loc := .wire z x B.alphabet
  val := wire _ _
  w u := m * K.pair.w u.1 / 2
  isScore := (Layout.isScore_atom z (fun u : B.alphabet => m * K.pair.w u / 2)).pull
    (Layout.local_fst _ _)

private def Small (D : ℝ) : Prop :=
  ∀ s : Finset B.alphabet, (∑ u ∈ s, exp (K.pair.w u / (2*D))) ≤ exp (1/D)

private theorem exists_small {D : ℝ} (hD : 0 < D) (K : Kite A) :
    ∃ B : K.Box, B.Small D := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (K.pair.sum (2*D) (by positivity))
    (exp (1/D) - 1) (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))
  let B : Box K :=
    ⟨⟨insert K.l.base (s.image Prod.fst), Finset.mem_insert_self ..⟩,
     ⟨insert K.r.base (s.image Prod.snd), Finset.mem_insert_self ..⟩⟩
  refine ⟨B, fun t => ?_⟩
  let u := t.image Subtype.val
  let v := insert K.pair.base u
  calc
    _ = ∑ i ∈ u, exp (K.pair.w i / (2*D)) :=
      (Finset.sum_image Subtype.val_injective.injOn).symm
    _ ≤ ∑ i ∈ v, exp (K.pair.w i / (2*D)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert ..) (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.sum_erase_add _ _ (show K.pair.base ∈ v from Finset.mem_insert_self ..),
        Wing.zero, zero_div, exp_zero, ← le_sub_iff_add_le]
      refine (le_abs_self _).trans (hs _ ?_).le
      apply Finset.disjoint_left.mpr
      intro i hi his
      obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hv).resolve_left hne)
      exact hne (j.prop
        ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ his),
         Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ his)⟩)

private theorem link_price {D m : ℝ} (hD : 0 < D) (h : B.Small D) (hm : 0 ≤ m)
    {z x : Site} (hx : rho z x ≤ m*D)
    {t : ℕ+} (P : Rate p t) :
    (B.link p z x m).price P.P ≤ m := by
  let w := fun u : B.alphabet => m * K.pair.w u / 2
  have d : P.W {z,x} ≤ m*D := by
    have d := (P.metric z x).trans_le hx
    unfold ExtendedRiemannHypothesis.Price.d at d
    convert d using 2
    congr
    exact Subsingleton.elim ..
  rcases (P.P.width_nonneg {z,x} (by simp)).eq_or_lt with he|hd
  · exact (P.P.sector_wire_zero z x w he.symm).trans_le (iSup_le fun u =>
      EReal.coe_le_coe_iff.mpr ((div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hm (K.pair.nonpos u)) (by norm_num)).trans hm))
  · refine (P.P.sector_wire_le_iff z x w hd m).mpr fun s => LE.le.trans ?_ ((h s).trans ?_)
    · refine Finset.sum_le_sum fun u _ => exp_le_exp.mpr ?_
      unfold w
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = K.pair.w u * (2 * (m*D)) := by ring
        _ ≤ _ := mul_le_mul_of_nonpos_left
          (mul_le_mul_of_nonneg_left d (by norm_num)) (K.pair.nonpos u)
    · exact exp_le_exp.mpr ((div_le_div_iff₀ hD hd).mpr (by simpa using d))

private def Left (i : K.l.X) (u : B.alphabet) : Prop :=
  if u.val = K.pair.base then i ∈ B.l.s else i = u.val.1

private def Right (j : K.r.X) (u : B.alphabet) : Prop :=
  if u.val = K.pair.base then j ∈ B.r.s else j = u.val.2

private theorem ok_iff (i : K.l.X) (j : K.r.X) (u : B.alphabet) :
    B.Left i u ∧ B.Right j u ↔ u = B.token (i,j) := by
  have hb : B.In K.pair.base := ⟨B.l.mem,B.r.mem⟩
  rw [Subtype.ext_iff, Left, Right, token]
  split
  next e =>
    rw [e]
    split
    next h => exact iff_of_true h rfl
    next h => exact iff_of_false h (fun e' => h ((show K.pair.base = (i,j) from e') ▸ hb))
  next e =>
    split
    next h => exact iff_of_false (by rintro ⟨rfl,rfl⟩; exact e (u.prop h)) e
    next _ => exact (Prod.ext_iff (x := (i,j)) (y := u.val)).symm.trans eq_comm

private def left (i : K.l.X) (u : B.alphabet) : B.l.s :=
  if h : u.val = K.pair.base ∧ i ∈ B.l.s then ⟨i,h.2⟩ else ⟨_,B.l.mem⟩
private def right (j : K.r.X) (u : B.alphabet) : B.r.s :=
  if h : u.val = K.pair.base ∧ j ∈ B.r.s then ⟨j,h.2⟩ else ⟨_,B.r.mem⟩

private theorem resolve (i : K.l.X) (j : K.r.X) :
    let u := B.token (i,j)
    let i' : K.l.X := B.left i u
    let j' : K.r.X := B.right j u
    (u.val = K.pair.base ∧ i' = i ∧ j' = j) ∨
    (u.val = (i,j) ∧ i' = K.l.base ∧ j' = K.r.base) := by
  dsimp only
  unfold token
  split
  next h => exact .inl ⟨rfl, by simp [left,h.1], by simp [right,h.2]⟩
  next h =>
    have : (i,j) ≠ K.pair.base := by
      intro e; apply h; rw [e]; exact ⟨B.l.mem,B.r.mem⟩
    exact .inr ⟨rfl, by simp [left,this], by simp [right,this]⟩

end Box

variable (K : Kite (α → Cp p)) (B : Box K)

structure Integral : Prop where
  norm (i j a) : ‖K.val i j a‖ ≤ 1
  one : K.val K.l.base K.r.base = 1

abbrev held (z x y : Site) (m : ℝ) : Dev (α → Cp p) :=
  (Dev.recorder p id z).times (K.dev x y m)

private abbrev target (z x y : Site) (m : ℝ) : Device Site (α → Cp p) :=
  ((K.clip B).held z x y m).prod
    (((B.link p z x m).prod (B.link p z y m)).map (algebraMap (Cp p) _))

private abbrev Guesses := B.alphabet × B.alphabet × B.alphabet

private theorem unique_sum {t : ℕ+} (P : Rate p t) {D E : Device Site (α → Cp p)}
    (aux : Dev Unit) (choice : D.X → aux.X)
    (f : D.X × aux.X → E.X) (g : D.X × aux.X → Cp p)
    (hf : (D.loc.prod aux.loc).Local E.loc f) (hg : (D.loc.prod aux.loc).Pure g)
    (unique : ∀ i j, g (i,j) ≠ 0 → E.val (f (i,j)) ≠ 0 → j = choice i)
    (coeff : ∀ i, D.val i = g (i, choice i) • E.val (f (i, choice i)))
    (score : ∀ i, ‖g (i, choice i)‖ ≤ 1 ∧ D.w i = E.w (f (i, choice i))) :
    Device.Le P.P D E := by
  apply Device.le_sum aux.few f g hf hg (fun i => {choice i})
  · intro i j h; by_contra! n
    exact h (Finset.mem_singleton.mpr (unique _ _ n.1 n.2))
  · simpa using coeff
  · rintro ⟨i,j⟩ hi hj
    obtain rfl := unique _ _ hi hj
    rw [P.val]
    exact (add_le_of_nonpos_right (log_nonpos (by positivity)
      (rpow_le_one (norm_nonneg _) (score i).1 (by positivity)))).trans (score i).2.le

private abbrev simCoeff (v : (α × K.pair.X) × Guesses K B) : Cp p :=
  K.val v.2.1.val.1 v.2.1.val.2 v.1.1 *
    (if B.Left v.1.2.1 v.2.2.1 then 1 else 0) *
    (if B.Right v.1.2.2 v.2.2.2 then 1 else 0)

private theorem simCoeff_token (a : α) (i : K.l.X) (j : K.r.X) :
    let u := B.token (i,j)
    simCoeff K B ((a,i,j),u,u,u) = K.val u.val.1 u.val.2 a := by
  obtain ⟨h,h'⟩ := (B.ok_iff i j _).mpr rfl
  simp [simCoeff,h,h']

private theorem simulate {t : ℕ+} (P : Rate p t) (hK : K.Integral)
    (z x y : Site) (m : ℝ) :
    Device.Le P.P (K.held z x y m).toDevice (K.target B z x y m) := by
  let aux (s : Site) := Dev.atom s (fun _ : B.alphabet => 0) (fun _ => ())
  refine unique_sum P ((aux z).joins ((aux x).joins (aux y) (fun _ _ => ())) (fun _ _ => ()))
    (fun i => let u := B.token i.2; (u,u,u))
    (fun v => ((v.1.1, B.left v.1.2.1 v.2.2.1, B.right v.1.2.2 v.2.2.2),
      (v.2.1,v.2.2.1), (v.2.1,v.2.2.2))) (simCoeff K B) ?_ ?_ ?_ ?_ ?_
  · intro s v w h
    exact ⟨⟨h.1.1,
          fun e => congrArg₂ B.left (h.1.2.1 e) (h.2.2.1 e),
          fun e => congrArg₂ B.right (h.1.2.2 e) (h.2.2.2 e)⟩,
        ⟨h.2.1,h.2.2.1⟩,⟨h.2.1,h.2.2.2⟩⟩
  · unfold simCoeff
    refine Layout.Pure.mul (Layout.Pure.mul (Layout.At.pure (s := z) ?_)
      (Layout.At.pure (s := x) ?_)) (Layout.At.pure (s := y) ?_)
    · intro v w h; beta_reduce
      rw [h.1.1 rfl, h.2.1 rfl]
    · intro v w h; beta_reduce
      rw [h.1.2.1 rfl, h.2.2.1 rfl]
    · intro v w h; beta_reduce
      rw [h.1.2.2 rfl, h.2.2.2 rfl]
  · rintro ⟨a,i,j⟩ ⟨u,v,w⟩ hc h
    change _ * algebraMap (Cp p) (α → Cp p)
      (wire _ _ (u,v) * wire _ _ (u,w)) ≠ 0 at h
    have hv : u = v := by by_contra e; simp [wire,e] at h
    have hw : u = w := by by_contra e; simp [wire,e] at h
    subst v w
    have hl : B.Left i u := by by_contra e; simp [simCoeff,e] at hc
    have hr : B.Right j u := by by_contra e; simp [simCoeff,e] at hc
    rw [(B.ok_iff i j u).mp ⟨hl,hr⟩]
  · rintro ⟨a,i,j⟩
    let u := B.token (i,j)
    dsimp only
    rw [simCoeff_token]
    let e := (Dev.recorder p id z).val a
    change e * K.val i j = K.val u.val.1 u.val.2 a •
      (e * K.val (B.left i u) (B.right j u) *
        algebraMap (Cp p) _ (wire _ _ (u,u) * wire _ _ (u,u)))
    simp only [wire, ite_true, mul_one, map_one]
    rcases B.resolve i j with ⟨h,hl,hr⟩ | ⟨h,hl,hr⟩
      <;> rw [hl,hr,h]
    · rw [hK.one, Pi.one_apply, one_smul]
    · rw [hK.one, mul_one]
      funext c
      change (if c = a then 1 else 0) * K.val i j c =
        K.val i j a * (if c = a then 1 else 0)
      split <;> simp_all
  · rintro ⟨a,i,j⟩
    let u := B.token (i,j)
    dsimp only
    rw [simCoeff_token]
    refine ⟨hK.norm _ _ _, ?_⟩
    change 0 + (m * K.l.w i + m * K.r.w j) =
      0 + (m * K.l.w (B.left i u) + m * K.r.w (B.right j u)) +
        (m * K.pair.w u / 2 + m * K.pair.w u / 2)
    rcases B.resolve i j with ⟨h,hl,hr⟩ | ⟨h,hl,hr⟩
      <;> rw [hl,hr,h,add_halves]
    · simp
    · simp [mul_add]

private theorem bill_simulate {t : ℕ+} (P : Rate p t) (hK : K.Integral)
    {D m : ℝ} (hD : 0 < D) (h : Box.Small B D) (hm : 0 ≤ m)
    {z x y : Site} (hx : rho z x ≤ m*D) (hy : rho z y ≤ m*D) (r) :
    P.bill r (K.held z x y m) ≤ P.bill r ((K.clip B).held z x y m) + ↑(m+m) := by
  apply le_trans ((simulate K B P hK z x y m).test _)
  rw [target, (Device.scalar_map ..).right, Device.price_prod, EReal.coe_add]
  exact add_le_add le_rfl (add_le_add (B.link_price hD h hm hx P) (B.link_price hD h hm hy P))

private theorem restriction {t : ℕ+} (P : Rate p t) (x y : Site) (m : ℝ) :
    Device.Le P.P ((K.clip B).dev x y m).toDevice (K.dev x y m).toDevice :=
  Device.le_of (fun i => (i.1,i.2))
    (fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e),
      fun e => congrArg Subtype.val (h.2 e)⟩)
    (fun _ => rfl) (fun _ => le_rfl)

@[no_expose] def box {A : Type} (K : Kite A) (t : ℕ+) : K.Box :=
  (Box.exists_small (by positivity : 0 < (t:ℝ)^2) K).choose

private theorem range {d : ℝ} (hd : 0 ≤ d) {r : ℝ} (hr : d = 0 → r = 0) :
    ∀ᶠ (t : ℕ+) in divF, r ≤ d / t * (t:ℝ)^2 := by
  rcases hd.eq_or_lt with h|h
  · simp [hr h.symm, ← h]
  filter_upwards [tendsto_real.eventually (eventually_ge_atTop (r/d))] with t ht
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact (div_le_iff₀' h).mp ht

/-- Clipping preserves the Bell when paired with the central record.
The wings can be located at any fixed sites when the dilation parameter
`d` controlling the scores is positive. When zero they must also be
central. -/
theorem clip_box (hK : K.Integral) {d : ℝ} (hd : 0 ≤ d)
    (z x y : Site) (h0 : d = 0 → x = z ∧ y = z) :
    record p id z * Bell.mk p (fun t => (K.clip (K.box t)).dev x y (d/t)) =
      record p id z * Bell.mk p (fun t => K.dev x y (d/t)) := by
  refine le_antisymm (mul_le_mul_right (le_of_device
    (.of_forall fun _ P => restriction _ _ P x y _)) _) ?_
  rw [record, mul_mk, mul_mk, Bell.mk_le]
  have hx : d = 0 → rho z x = 0 := fun e => by rw [(h0 e).1, rho_self]
  have hy : d = 0 → rho z y = 0 := fun e => by rw [(h0 e).2, rho_self]
  intro ε he
  have ht : ∀ᶠ (t : ℕ+) in divF, d/t < ε/2 :=
    ((tendsto_const_div_atTop_nhds_zero_nat d).comp tendsto_nat).eventually
      (gt_mem_nhds (half_pos he))
  filter_upwards [ht, range hd hx, range hd hy] with t he hx hy P r
  refine (bill_simulate _ (K.box t) P hK (by positivity)
    (Box.exists_small (by positivity) K).choose_spec (by positivity) hx hy r).trans ?_
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))

end Kite
end OAI.NumberTheory.BSD.C02.Tent
end
end

/-!
# Wrapping kites

With a scalar rebate, kites are well suited to implementing recursive
splits of polynomial signals. At each digit we have a split into two
taps, on signals in the polynomial extension. Recover coefficients
by attaching a row, and charge back the standard fee.

Each tap (or row) can go on the same site as a wing of the matrix
used for the remaining digits. The tap at the row itself drops out.
So this really only needs two wings, and scores have the required
decay.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Bose Bell Filter Polynomial

structure Plume (A : Type) extends Kite A where
  rebate : ℝ → ℕ+ → ℝ

namespace Plume
variable {A : Type} [CommRing A]

abbrev unit : Plume A where
  l := .unit
  r := .unit
  val _ _ := 1
  rebate _ _ := 0

structure Gap where
  a : ℝ
  b : ℝ
  pos : 0 < a
  neg : b < 0

abbrev wrap (K : Plume A[X]) (s : A) (g : Gap) : Plume A where
  l := (Wing.linear (-g.a) (neg_neg_of_pos g.pos)).prod K.l
  r := (Wing.linear g.b g.neg).prod K.r
  val i j := ((C s - X)^j.1 * K.val i.2 j.2).coeff i.1
  rebate r t := K.rebate r t - hingeCost r (g.a/t - g.b/t)

/-- Integrality subring on polynomials. -/
def gauss (R : Subring A) : Subring A[X] where
  carrier := {f | ∀ n, f.coeff n ∈ R}
  zero_mem' _ := by simp
  one_mem' _ := by simp [coeff_one]; split <;> simp
  neg_mem' hx n := by simpa using R.neg_mem (hx n)
  add_mem' hx hy n := by simpa using R.add_mem (hx n) (hy n)
  mul_mem' hx hy n := by
    rw [coeff_mul]
    exact R.sum_mem fun _ _ => R.mul_mem (hx _) (hy _)

theorem X_mem (R : Subring A) : X ∈ gauss R := by
  intro n; rw [coeff_X]; split <;> simp

theorem C_mem {R : Subring A} {s : A} (h : s ∈ R) : C s ∈ gauss R := by
  intro n; rw [coeff_C]; split <;> simp [h]

structure Good (R : Subring A) (K : Plume A) : Prop where
  one : K.val K.l.base K.r.base = 1
  mem (i j) : K.val i j ∈ R

theorem good_unit (R : Subring A) : Good R unit :=
  ⟨rfl,fun _ _ => R.one_mem⟩

theorem Good.wrap {R : Subring A} {K : Plume A[X]} (h : Good (gauss R) K)
    {s : A} (hs : s ∈ R) (g : Gap) :
    Good R (K.wrap s g) where
  one := by
    change ((C s - X)^0 * K.val K.l.base K.r.base).coeff 0 = 1
    simp [h.one]
  mem _ _ := (gauss R).mul_mem
    ((gauss R).pow_mem ((gauss R).sub_mem (C_mem hs) (X_mem R)) _) (h.mem _ _) _

variable (p : Nat.Primes) [Algebra (Cp p) A]

private theorem row {t : ℕ+} (P : Rate p t) (u : Shot) (D : Dev A[X]) :
    Device.Same P.P ((Dev.rooting p t u).via D).toDevice
      (Device.row ⟨u.site,u.depth/t⟩ D.toDevice) :=
  Device.same_equiv (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => rfl) (fun _ => add_comm ..)

private theorem drop (u : Shot) (x : Bell p A[X]) :
    root p u (x * tap p X u.site u.depth) = root p u x := by
  induction x using Bell.induction
  apply eq_of_device
  refine .of_forall fun t P => ?_
  exact ((row p P u _).trans (Device.row_tap ..)).trans (row p P u _).symm

theorem bind_simpler (s : A) (u v : Shot) (x : Bell p A[X]) :
    bind p s u v x =
      root p u (tap p (C s - X) v.site v.depth * x) *
        cashes (fun t => -fee t u v) := by
  change root p u
      (tap p X u.site u.depth * tap p (C s - X) v.site v.depth * x) * _ = _
  rw [mul_assoc, mul_comm (tap p X _ _), drop]

abbrev post (K : Plume A) (r : ℝ) (x y : Site) (d : ℝ) (t : ℕ+) : Dev A :=
  (K.dev x y (d/t)).plus (d * K.rebate r t)

def run (K : Plume A) (r : ℝ) (x y : Site) (d : ℝ) : Bell p A :=
  Bell.mk p (K.post r x y d)

theorem run_unit (r : ℝ) (x y : Site) (d : ℝ) :
    run p (unit (A := A)) r x y d = 1 := by
  refine eq_of_device (.of_forall fun t P => ?_)
  refine Device.same_equiv (.prodPUnit _) (fun _ _ _ _ => trivial) (fun _ => rfl) (fun _ => ?_)
  change d/(t:ℝ)*0 + d/t*0 + d*0 = 0
  simp

private theorem fee_scaled (g : Gap) {r d : ℝ} {x y : Site} (hr : rho y x = d*r) (t : ℕ+) :
    fee t ⟨x,d*g.a⟩ ⟨y,d*g.b⟩ = d * hingeCost r (g.a/t - g.b/t) := by
  change hingeCost (rho y x) (_ - _) = _
  rw [hr]
  unfold hingeCost
  by_cases h : d = 0
  · simp [h]
  · dsimp only
    rw [mul_div_assoc, mul_div_assoc d g.b, ← mul_sub, ← mul_neg, mul_div_mul_left _ _ h, mul_assoc]

theorem run_wrap (K : Plume A[X]) (s : A) (g : Gap)
    {r d : ℝ} {x y : Site} (hr : rho y x = d*r) :
    run p (K.wrap s g) r x y d =
      bind p s ⟨x,d*g.a⟩ ⟨y,d*g.b⟩ (run p K r x y d) := by
  rw [bind_simpler, run, run, tap, taps, mul_mk, root, Bell.roots, via_mk, mk_mul_cashes]
  refine eq_of_device (.of_forall fun t _ => Device.same_equiv
    ⟨fun i => (i.1.1,i.2.1,i.1.2,i.2.2),
      fun i => ((i.1,i.2.2.1),i.2.1,i.2.2.2),fun _ => rfl,fun _ => rfl⟩ ?_ (fun _ => rfl) ?_)
  · intro z i j h
    exact ⟨fun e => (by have := congrArg Prod.fst (h.1 e); exact this),
      fun e => (by have := congrArg Prod.fst (h.2 e); exact this),
      fun e => (by have := congrArg Prod.snd (h.1 e); exact this),
      fun e => (by have := congrArg Prod.snd (h.2 e); exact this)⟩
  · rintro ⟨⟨m,i⟩,n,j⟩
    change d/t*(-g.a*m + K.l.w i) + d/t*(g.b*n + K.r.w j) +
        d*(K.rebate r t - hingeCost r (g.a/t - g.b/t)) =
      -(d*g.a/t*m) + (d*g.b/t*n + (d/t*K.l.w i + d/t*K.r.w j + d*K.rebate r t)) +
        -fee t _ _
    rw [fee_scaled g hr]
    ring

variable {p} {α : Type} (K : Plume (α → Cp p))

open scoped Classical in
theorem collapse (h : K.Integral) (z : Site) (r : ℝ) :
    record p id z * run p K r z z 0 = record p id z := by
  rw [record, run, mul_mk]
  refine eq_of_device (.of_forall fun t P => Device.Le.antisymm ?_ ?_)
  · refine Device.le_mul Prod.fst (fun i => K.val i.2.1 i.2.2 i.1)
      (fun _ _ _ h => h.1) ?_ ?_ ?_
    · apply Transcendence.Tensor.Layout.At.pure (s := z)
      intro i j h
      beta_reduce
      rw [h.1 rfl,h.2.1 rfl,h.2.2 rfl]
    · rintro ⟨a,i,j⟩
      funext b
      change (if b = a then 1 else 0) * K.val i j b =
        K.val i j a * (if b = a then 1 else 0)
      split <;> simp_all
    · rintro ⟨a,i,j⟩ -
      rw [P.val]
      convert Real.log_nonpos (by positivity) (Real.rpow_le_one
        (norm_nonneg _) (h.norm i j a) (by positivity : 0 ≤ (t:ℝ)⁻¹)) using 1
      change 0 + (0/_*_ + 0/_*_ + 0*_) + _ = _
      simp
  · refine Device.le_of (fun i => (i,K.l.base,K.r.base))
      (fun _ _ _ h => ⟨h,fun _ => rfl,fun _ => rfl⟩) ?_ ?_
    · intro a; change _ = _ * K.val K.l.base K.r.base; rw [h.one,mul_one]
    · intro a; change 0 ≤ 0 + (0/_*_ + 0/_*_ + 0*_); simp

end Plume
end OAI.NumberTheory.BSD.C02.Tent
