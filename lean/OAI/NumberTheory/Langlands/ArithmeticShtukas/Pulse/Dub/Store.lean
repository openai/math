module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseRemote
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Tiny
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Storage: forward reach
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

section Shot

variable {A : B.R.Bundle}

def HeardAt (X Y : A.Cut) (e : ℝ) (v : FinPlace E) (d : ℝ) :=
  gap ((spec B v).sp 0 d A X) ((spec B v).sp 0 d A Y) ≤
    (pl B v).weight * d * e

variable {X Y Z : A.Cut} {v : FinPlace E} {d e e' : ℝ} [Full B.R] [HaveCanSpec]

lemma HeardAt.mono (h : HeardAt X Y e v d) (le : Y ≤ Z) : HeardAt X Z e v d :=
  (gap_anti_right ((spec B v).sp_mono _ _ _ le) _).trans h

lemma HeardAt.plus (h : HeardAt X Y e v d) (le : gap Y Z ≤ e') (p : 0 < d) :
    HeardAt X Z (e+e') v d := by
  unfold HeardAt
  rw [mul_add]
  apply (gap_triangle _ ((spec B v).sp 0 d A Y) _).trans
  refine add_le_add h (((spec B v).gap_sp_le ..).trans ?_)
  rw [width, sub_zero, max_eq_left p.le]
  exact mul_le_mul_of_nonneg_left le (mul_nonneg (pl B v).weight_pos.le p.le)

lemma Harvest.invoice [B.Regular] [Excess B.R] {C}
    (h : Harvest (HeardAt (E := E) X Y e) C) (p : 0 ≤ C) (hy : A.Rational Y)
    (hz : A.Rational Z) (zx : Z ≤ X) {t : ℝ} (ht : t ≤ 0) :
    (C+t) * gap Z Y ≤ A.put ⊥ Z t + A.cc Y ⊤ 0 + C*e := by
  obtain ⟨s,d,k,b⟩ := h
  apply Bundle.order_invoice _ (spec B) hy p s d _ (fun v m => (k v m).1.le)
    (fun v m => (k v m).2) ht hz zx
  · exact fun _ _ h => Base.Regular.coprime _ (fun e => h (Place.finite.inj e))
  · refine b.trans_eq (Finset.sum_congr rfl fun v _ => ?_)
    exact congrArg (· * d v) (Base.Regular.weight _ _).symm

end Shot

namespace Loop
open _root_.MeasureTheory

variable {Ω : Type} (L : Loop B Ω) (D : Deck B E)
variable [D.Sound]

lemma lift_echo [Full B.R] [HaveCanSpec] {v : FinPlace E} {r : Ω} {j x y b c d ε}
    (p : 0 < d) (touch : Contact v j b x 1 c y 1 d)
    (s : L.Heard ε r x y v d) (m : b.mass E < D.w) (n : c.mass E < D.w) :
    HeardAt (L.stash D b x r) (L.stash D c y r) (b.mass E * ε) v d := by
  have a := Deck.fits_tile m x 1
  have z := Deck.fits_tile n y 1
  refine le_trans (Bundle.sp_echo (spec B v) p.le a.rat ?_ _ _) ?_
  · simpa only [zero_add] using Deck.Static.aperture (D := D) (f := 0) touch
      (by simpa using a.lt.le) (by simpa using z.lt.le) (show d-0 ≤ d by simp)
  · rw [a.rank,b.scale,mul_left_comm _ (b.mass E)]
    exact mul_le_mul_of_nonneg_left s b.mass_pos.le

/-- A roll and a clean high frequency. -/
structure Peak (L : Loop B Ω) where
  r : Ω
  y : ℝ
  rat : L.V.Rational (L.line y r)
  rank : rk (L.line y r) ≤ 1/2

def drop (j : ℝ) (p : Peak L) :=
  L.V.put ⊥ (L.line p.y p.r) (-j * exp p.y) / exp p.y

variable [MeasureSpace Ω]

def high : Filter (Peak L) :=
  comap (fun p => (p.r,p.y)) ((ae volume).bind fun r => map (Prod.mk r) atTop)

lemma high_iff {P : Peak L → Prop} :
    (∀ᶠ p in L.high, P p) ↔ ∀ᵐ r ∂volume, ∀ᶠ y in atTop, ∀ h k, P ⟨r,y,h,k⟩ := by
  simp only [high,eventually_comap,eventually_bind,eventually_map,Prod.mk.injEq]
  constructor
  · exact fun h => h.mono fun r hr => hr.mono fun y hy a b => hy ⟨r,y,a,b⟩ ⟨rfl,rfl⟩
  · refine fun h => h.mono fun r hr => hr.mono fun y hy p hp => ?_
    obtain ⟨rfl,rfl⟩ := hp
    exact hy p.rat p.rank

lemma high_all {P : Ω → ℝ → Prop}
    (h : ∀ᵐ r ∂volume, ∀ᶠ y in atTop, P r y) : ∀ᶠ p in L.high, P p.r p.y :=
  L.high_iff.mpr (h.mono fun _ a => a.mono fun _ b _ _ => b)

lemma high_ae {P : Ω → Prop} (h : ∀ᵐ r ∂volume, P r) : ∀ᶠ p in L.high, P p.r :=
  L.high_all (P := fun r _ => P r) (h.mono fun _ a => Eventually.of_forall fun _ => a)

lemma high_big (z : Ω → ℝ) {a} (ha : 0 < a) :
    ∀ᶠ p in L.high, z p.r ≤ a * exp p.y :=
  L.high_all <| Eventually.of_forall fun r =>
    (tendsto_exp_atTop.const_mul_atTop ha).eventually (eventually_ge_atTop (z r))

/-- Stack of disjoint contact reserves; K marks leftmost. -/
def Stack (ε C : ℝ) (U : Ω → (L.T D).Cut) :=
  ∃ K, ∀ᶠ b in small, ∀ᶠ p in L.high,
    Harvest (fun v : FinPlace E => fun d =>
      K ≤ p.y - logPrime v.p ∧
      HeardAt (L.stash D b p.y p.r) (U p.r) (b.mass E * ε) v d) (C * exp p.y)

/-- Stack with storage bill estimates. -/
structure Carry (ε C R : ℝ) (P : L.Peak → ℝ) (U : Ω → (L.T D).Cut) : Prop where
  stack : L.Stack D ε C U
  rat : ∀ᵐ r ∂volume, (L.T D).Rational (U r)
  height : Mean (fun r => -(L.T D).rd (U r)) (R * L.S)
  rank : ∀ᶠ p in L.high, rk (U p.r) ≤ P p

end Loop

namespace Deck

variable (D : Deck B E) [D.Sound]

lemma cheap_put [Coherent B.R] {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ b in small, ∀ x : ℝ,
      D.X.put ⊥ (D.slot (b.tile x 1)) (-D.w * exp x) ≤ b.mass E * δ * exp x := by
  have s : Tendsto D.smear small (𝓝 0) := by
    have h := Bar.length.rexp.sub_const 1
    unfold smear
    simpa using ((Bar.length.add h).const_mul (2*D.w)).add (Bar.young.const_mul 4)
  have c : ∀ᶠ b in small, ∀ x : ℝ,
      fee (b.tile x (1 : E.G)) ≤ b.mass E * (δ/2) * exp x := by
    refine ⟨1,zero_lt_one,fun l lp _ => ?_⟩
    obtain ⟨M,mp,h⟩ := D.fees.spread l
    have vp : 0 < voices E := voices_pos
    refine ⟨l * δ / (2 * voices E * M), by positivity, fun b len sm x =>
      (h b len x 1).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos x).le)⟩
    rw [Bar.mass,len]
    apply (lt_div_iff₀ (by positivity)).mp at sm
    field_simp
    nlinarith only [sm,b.thick]
  filter_upwards [s.eventually (ge_mem_nhds (half_pos hp)), c,
      Bar.length.eventually (ge_mem_nhds zero_lt_one),
      (Bar.massless E).eventually (gt_mem_nhds D.pos)] with b sm cost sh m
  intro x
  have t := Sound.monoGrade D.fit_zero
    (show D.Fits (0 + b.tile x 1) from by rw [zero_add]; exact Deck.fits_tile m x 1) sh
  rw [zero_add,slot_zero,anchor,Profile.moment_zero,room,Profile.mass_zero,
      sub_zero,zero_sub,← neg_mul,fee_zero D.fees] at t
  linarith only [cost x,t,D.X.cc_nonneg ⊥ (D.slot (b.tile x 1)) (-D.w * exp x),
    mul_le_mul_of_nonneg_left sm
      (mul_nonneg (Bar.mass_pos (E := E) b).le (exp_pos x).le)]

end Deck

namespace Loop
open _root_.MeasureTheory
variable {Ω : Type} [MeasureSpace Ω] {L : Loop B Ω} {D : Deck B E}
variable [D.Sound] [Full B.R] [HaveCanSpec] [B.Regular] [Excess B.R] [DeviationAPI]

lemma Carry.forward {ε C R P U} (k : L.Carry D ε C R P U)
    {δ j u : ℝ} (dp : 0 < δ) (budget : C * ε ≤ δ)
    (jp : 0 ≤ j) (ju : j ≤ u) (reach : D.w + u + (u-j) ≤ C) :
    ∀ᶠ b in small, ∀ᶠ p in L.high,
      (u-j) * gap (L.stash D b p.y p.r) (U p.r) ≤
      b.mass E * (L.drop j p - L.drop u p + 3*δ) := by
  obtain ⟨K,h⟩ := k.stack
  filter_upwards [h,D.cheap_put dp,(Bar.massless E).eventually (gt_mem_nhds D.pos)]
    with b hb cheap m
  have mp : 0 < b.mass E := b.mass_pos
  filter_upwards [hb,L.high_ae k.rat,
    L.high_big (fun r => (L.T D).cc (U r) ⊤ 0) (mul_pos mp dp)]
    with p stack rat small
  have fit := Deck.fits_tile m p.y 1
  have bm := fit.rank.trans (b.scale ..)
  have yp := exp_pos p.y
  have shots : Harvest (HeardAt (E := E) (L.stash D b p.y p.r) (U p.r)
      (b.mass E * ε)) (C * exp p.y) :=
    stack.mp fun _ _ _ a => a.2
  have bound : (-j * exp p.y - -u * exp p.y) * gap (L.stash D b p.y p.r) (U p.r) ≤
      2 * b.mass E * δ * exp p.y +
        D.X.put ⊥ (D.slot (b.tile p.y 1)) (-D.w * exp p.y) * rk (L.line p.y p.r) +
        rk (D.slot (b.tile p.y 1)) *
          (L.V.put ⊥ (L.line p.y p.r) (-j * exp p.y) -
           L.V.put ⊥ (L.line p.y p.r) (-u * exp p.y)) := by
    apply Bundle.product_gap fit.rat (bm.trans_gt mp) p.rat _
      (mul_le_mul_of_nonneg_right (neg_le_neg ju) yp.le)
    intro Z hz le
    have cp : 0 ≤ C := by linarith only [D.pos,jp,ju,reach]
    have ht : -D.w * exp p.y + -u * exp p.y ≤ 0 := by
      rw [← add_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [D.pos,jp,ju]) yp.le
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (gap_nonneg ..))
      ((shots.invoice (by positivity) rat hz le ht).trans ?_)
    · linarith only [mul_le_mul_of_nonneg_right reach yp.le]
    · linarith only [small,mul_le_mul_of_nonneg_right budget (mul_nonneg mp.le yp.le)]
  rw [bm] at bound
  unfold drop
  field_simp
  have fee := mul_le_mul (cheap p.y) (p.rank.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (rk_nonneg _) (by positivity)
  rw [← neg_mul j, ← neg_mul u]
  linarith only [bound,fee]

end Loop

namespace Loop
open _root_.MeasureTheory
variable {Ω : Type} {L : Loop B Ω} [Coherent B.R]

lemma Peak.nn (p : Peak L) (j : ℝ) : 0 ≤ L.drop j p :=
  div_nonneg (Bundle.put_nonneg L.V.rational_bot p.rat bot_le _) (exp_pos _).le

lemma Peak.anti (p : Peak L) {j u} (le : j ≤ u) : L.drop u p ≤ L.drop j p :=
  div_le_div_of_nonneg_right
    (Bundle.put_mono L.V.rational_bot p.rat bot_le
      (mul_le_mul_of_nonneg_right (neg_le_neg le) (exp_pos _).le))
    (exp_pos _).le

omit [Coherent B.R]

lemma drop_le (k : L.Ground) (p : Peak L) :
    L.drop 0 p ≤ -L.V.rd (L.line p.y p.r) / exp p.y := by
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  apply Bundle.put_le L.V.rational_bot p.rat bot_le
  intro Z _ _ _
  linarith only [show L.V.rd Z ≤ 0 from EReal.toReal_nonpos (k.neutral.nonpos _)]

variable [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- Any eventual test passing on cheap peaks gives a certificate with infinitely many passes. -/
lemma repeat_pass (k : L.Dynamic E) (P : Ω → ℝ → ℝ → Prop)
    (test : ∀ᶠ p in L.high, ∀ z, L.drop 0 p ≤ z → P p.r p.y z)
    {y : ℕ → ℝ} (far : Tendsto y atTop atTop) :
    ∃ F, Mean F 3 ∧ ∀ᵐ r ∂volume, ∃ᶠ i in atTop, P r (y i) (F r) := by
  obtain ⟨i,h⟩ := eventually_atTop.mp (far.eventually k.high)
  let f (n : ℕ) (r : Ω) := (exp (y (n+i)))⁻¹ * -L.V.rd (L.line (y (n+i)) r)
  have fee (n : ℕ) : Mean (f n) 2 :=
    ((h (n+i) (by omega)).height.mul
      (inv_nonneg.mpr (exp_pos _).le)).trans (by field_simp; rfl)
  have nn (n : ℕ) : 0 ≤ᵐ[volume] f n :=
    Eventually.of_forall fun _ =>
      mul_nonneg (by positivity) (neg_nonneg.mpr (EReal.toReal_nonpos (k.neutral.nonpos _)))
  obtain ⟨F,m,q⟩ := Mean.fatou fee nn zero_lt_one
  refine ⟨F,m.trans (by norm_num),?_⟩
  filter_upwards [q,L.high_iff.mp test,
    ae_all_iff.mpr fun n : ℕ => ((h (n+i) (by omega)).rat).and ((h (n+i) (by omega)).rank)]
    with r hit model ready
  refine fun miss => hit ?_
  filter_upwards [(tendsto_add_atTop_nat i).eventually miss,
    (tendsto_add_atTop_nat i).eventually (far.eventually model)]
    with n hm ok
  intro low
  apply hm
  refine ok (ready n).1 (ready n).2 _ ((drop_le k.toGround _).trans ?_)
  rwa [div_eq_inv_mul]

end Loop

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Storage: stashing successive low batches
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

namespace Loop
open _root_.MeasureTheory
variable {Ω : Type} [MeasureSpace Ω]
variable {L : Loop B Ω} {D : Deck B E}
variable {ε α C R : ℝ} {U : Ω → (L.T D).Cut} {P : L.Peak → ℝ}

lemma Carry.weaken (k : L.Carry D ε C R P U) (s : 0 < L.S) {R' P'}
    (le : R ≤ R') (f : ∀ᶠ p in L.high, P p ≤ P' p) :
    L.Carry D ε C R' P' U where
  stack := k.stack
  rat := k.rat
  height := k.height.trans (mul_le_mul_of_nonneg_right le s.le)
  rank := (k.rank.and f).mono fun _ h => h.1.trans h.2

variable [D.Sound] [Full B.R] [HaveCanSpec]

/-- Any sufficiently low stash increases coverage by full reverb. -/
lemma Stack.add (h : L.Stack D ε C U)
    {b : Bar} (m : b.mass E < D.w) :
    ∀ᶠ x in atBot, L.Reverb E ε α b x →
      L.Stack D ε (C + α) (fun r => U r ⊔ L.stash D b x r) := by
  obtain ⟨K,z⟩ := h
  filter_upwards [eventually_lt_atBot (K - b.len)] with x far
  intro low
  refine ⟨x,?_⟩
  filter_upwards [z,low.down,(Bar.massless E).eventually (gt_mem_nhds D.pos)]
    with c a s n
  filter_upwards [a,L.high_all (Eventually.of_forall s)] with p l r
  rw [add_mul]
  apply (l.add r _).mp
  · rintro v d dpos (⟨t,h⟩|⟨g,h⟩)
    · exact ⟨by linarith only [t,far,b.span],h.mono le_sup_left⟩
    · refine ⟨?_,(L.lift_echo D dpos g h n m).mono le_sup_right⟩
      simpa [sub_eq_add_neg] using g.left
  · intro v d e k t
    have h := t.1.right
    push_cast at h
    linarith only [h,k.1,c.span,far]

variable [B.Regular] [Excess B.R]

/-- Additional-rank estimate via contacts on widened remote bar. -/
lemma Reverb.gap {x b} (h : L.Reverb E ε α b x)
    (rat : ∀ᵐ r ∂volume, (L.T D).Rational (U r)) (clean : L.Clean x (2*L.S))
    (m : b.widen.mass E < D.w) (ep : 0 < ε) (ap : 0 < α) :
    ∀ᶠ p in L.high,
      Langlands.gap (L.stash D b x p.r) (U p.r) ≤
      Langlands.gap (L.stash D b.widen p.y p.r) (U p.r) + b.mass E * (2 * ε) := by
  have mp : 0 < b.mass E := b.mass_pos
  have n : b.mass E < D.w := by linarith only [m,mp,b.wide_mass E]
  let cost (r : Ω) :=
    (L.T D).put ⊥ (L.stash D b x r) 0 + (L.T D).cc (U r) ⊤ 0
  filter_upwards [L.high_ae rat,L.high_ae clean.rat,L.high_all (Eventually.of_forall h.up),
    L.high_big cost (mul_pos ap (mul_pos mp ep))] with p u rp s bnd
  have shots : Harvest (HeardAt (E := E) (L.stash D b x p.r) (U p.r)
      (b.mass E * ε + Langlands.gap (L.stash D b.widen p.y p.r) (U p.r))) (α * exp p.y) :=
    s.mp fun _ _ p a => (L.lift_echo D p a.1 a.2 n m).plus le_rfl p
  have z : (L.T D).Rational (L.stash D b x p.r) :=
    (Deck.fits_tile n x 1).rat.tensor rp
  have pos := mul_pos ap (exp_pos p.y)
  apply le_of_mul_le_mul_left _ pos
  dsimp only [cost] at bnd
  linarith only [bnd,shots.invoice pos.le u z le_rfl le_rfl]

/-- Either billing at full rank or a discount wrt enlarged stash gap. -/
def Offers (ε : ℝ) (U : Ω → (L.T D).Cut) (g : L.Peak → ℝ) (c : Bar) :=
  ∀ᶠ p in L.high, 1/2 ≤ g p ∨
    6 * gap (L.stash D c p.y p.r) (U p.r) ≤ c.mass E * (g p - 2*ε)

omit [D.Sound] [Full B.R] [HaveCanSpec] [B.Regular] [Excess B.R] in
lemma Offers.mono {g b} (h : Offers ε U g b) {V} (le : U ≤ V) : Offers ε V g b := by
  filter_upwards [h] with p z
  exact z.imp_right fun k => (mul_le_mul_of_nonneg_left (gap_anti_right (le _) _)
    (by norm_num : (0 : ℝ) ≤ 6)).trans k

variable [IsProbabilityMeasure (volume : Measure Ω)]

lemma Carry.add (k : L.Carry D ε C R P U) (d : L.Dynamic E)
    (ep : 0 < ε) (ap : 0 < α)
    {b : Bar} (m : b.widen.mass E < D.w) (low : ∀ᶠ x in atBot, L.Reverb E ε α b x)
    {g} (offer : Offers ε U g b.widen) :
    ∃ V, U ≤ V ∧
    L.Carry D ε (C+α) (R+3*b.mass E) (fun p => P p + b.mass E * g p) V := by
  have mp : 0 < b.mass E := b.mass_pos
  have n : b.mass E < D.w := by linarith only [m,mp,b.wide_mass E]
  have lim : Tendsto (fun x => -D.X.rd (D.slot (b.tile x 1))) atBot (𝓝 0) := by
    simp only [(Deck.fits_tile n _ _).price, Deck.room, b.scale]
    simpa using ((b.moment_left 1).const_mul (D.w - b.mass E)).add (b.fee_left 1 D.fees)
  obtain ⟨x,clean,h,rev,cost⟩ :=
    (d.low.and ((k.stack.add (α := α) n).and (low.and
      (lim.eventually (ge_mem_nhds (mul_pos mp d.pos)))))).exists
  have f := Deck.fits_tile n x 1
  have eq := f.rank.trans (b.scale ..)
  have rat : ∀ᵐ r ∂volume, (L.T D).Rational (L.stash D b x r) :=
    clean.rat.mono fun _ q => f.rat.tensor q
  refine ⟨_,fun _ => le_sup_left, h rev,
    (k.rat.and rat).mono fun _ q => q.1.sup q.2,?_,?_⟩
  · apply ((k.height.add
      ((Mean.const (b.mass E * L.S)).add (clean.height.mul mp.le))).mono _).trans
    · exact (by ring : _ = (R+3*b.mass E)*L.S).le
    · have np (I : (L.T D).Cut) : (L.T D).rd I ≤ 0 :=
        EReal.toReal_nonpos ((NeutralTensor.tensor D.neutral d.neutral).nonpos I)
      filter_upwards [k.rat,rat,clean.rat,clean.rank] with r u z rp rk
      have e := u.rd_super z
      have q : (L.T D).rd (L.stash D b x r) =
          D.X.rd (D.slot (b.tile x 1)) * Ranked.rk (L.line x r) +
          L.V.rd (L.line x r) * b.mass E := by
        rw [stash,f.rat.rd_tensor rp,eq]
      rw [q] at e
      linarith only [e,np (U r ⊓ L.stash D b x r),mul_le_mul cost
        (rk.trans (by norm_num : (1:ℝ)/2 ≤ 1)) (rk_nonneg _) (mul_pos mp d.pos).le]
  · filter_upwards [k.rank,offer,L.high_ae clean.rank,rev.gap k.rat clean m ep ap]
      with p rk price cheap saving
    suffices gap (L.stash D b x p.r) (U p.r) ≤ b.mass E * g p by
      rw [gap_eq,sup_comm] at this
      linarith only [this,rk]
    rcases price with trivial|pay
    · rw [gap]
      apply sub_le_iff_le_add.mpr
      apply le_add_of_le_of_nonneg _ (rk_nonneg _)
      rw [stash,Sb.rk_tensor,eq]
      exact mul_le_mul_of_nonneg_left (cheap.trans trivial) mp.le
    · rw [b.wide_mass] at pay
      linarith only [pay,saving]

variable [Source E]

lemma Carry.batch (k : L.Carry D ε C R P U) (d : L.Dynamic E)
    {M : ℝ} (ep : 0 < ε) (mp : 0 < M)
    {g} (nn : ∀ᶠ p in L.high, 0 ≤ g p) (offer : ∀ᶠ b in small, Offers ε U g b) :
    ∃ V, L.Carry D ε (C+M) (R+3*(M+1)) (fun p => P p + (M+1)*g p) V := by
  obtain ⟨b,h,s,m,pay⟩ := ((reverb d ep).and
    (((Bar.massless E).eventually (gt_mem_nhds zero_lt_one)).and
      ((Bar.wide.eventually ((Bar.massless E).eventually (gt_mem_nhds D.pos))).and
        (Bar.wide.eventually offer)))).exists
  let n := ⌊M / b.mass E⌋₊ + 1
  let α := M / n
  have np : 0 < (n : ℝ) := by unfold n; positivity
  have bp : 0 < b.mass E := b.mass_pos
  have ap : 0 < α := div_pos mp np
  have lt : α < b.mass E := by
    rw [div_lt_iff₀ np, mul_comm, ← div_lt_iff₀ bp]
    simpa [n] using Nat.lt_floor_add_one (M / b.mass E)
  have le : n * b.mass E ≤ M + 1 := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    linarith only [s,(le_div_iff₀ bp).mp (Nat.floor_le (div_pos mp bp).le)]
  have iter (j : ℕ) : ∃ V, U ≤ V ∧ L.Carry D ε (C+j*α) (R+j*(3*b.mass E))
      (fun p => P p + j*(b.mass E*g p)) V := by
    induction j with
    | zero => exact ⟨U,le_rfl,by simpa⟩
    | succ j ih =>
      obtain ⟨V,le,current⟩ := ih
      obtain ⟨V',larger,next⟩ := current.add d ep ap m
        (h.mono fun _ q => q _ lt) (pay.mono le)
      exact ⟨V',le.trans larger,by simpa [add_mul,add_assoc] using next⟩
  obtain ⟨V,_,v⟩ := iter n
  rw [show (n : ℝ) * α = M by unfold α; field_simp] at v
  refine ⟨V,v.weaken d.pos (by linarith only [le]) ?_⟩
  filter_upwards [nn] with p nonneg
  rw [← mul_assoc]
  gcongr

end Loop
end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Storage: final replay
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

open _root_.MeasureTheory

namespace Loop
variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

lemma Carry.start (L : Loop B Ω) (D : Deck B E) (ε : ℝ) :
    L.Carry D ε 0 0 (fun _ => 0) (fun _ => ⊥) where
  stack := ⟨0,Eventually.of_forall fun _ => Eventually.of_forall fun p => by
    rw [zero_mul]; exact Harvest.zero⟩
  rat := Eventually.of_forall fun _ => (L.T D).rational_bot
  height := Mean.upper (Eventually.of_forall fun _ => by rw [Bundle.rd_bot,neg_zero,zero_mul])
  rank := Eventually.of_forall fun _ => (Sb.rk_bot _).le

variable {L : Loop B Ω} {D : Deck B E}
variable [D.Sound] [Full B.R] [HaveCanSpec] [B.Regular] [Excess B.R]
  [DeviationAPI] [Source E]

def quota (L : Loop B Ω) (w δ j : ℝ) (p : Peak L) :=
  w/2 + 2 + 12 * (L.drop 0 p - L.drop j p) + 40*j*δ

lemma pile (d : L.Dynamic E) {ε δ : ℝ} (ep : 0 < ε)
    (budget : 4*D.w*ε ≤ δ) (j : ℕ) (hj : j ≤ D.w) :
    ∃ U, L.Carry D ε (D.w+2+j) (3*(D.w+3)+6*j) (L.quota D.w δ j) U := by
  have fit : ε ≤ δ :=
    (le_mul_of_one_le_left ep.le (by linarith only [D.one])).trans budget
  have dp := ep.trans_le fit
  induction j with
  | zero =>
    obtain ⟨U,h⟩ := (Carry.start L D ε).batch (g := fun _ => 1/2)
      d ep (add_pos D.pos (by norm_num : (0:ℝ)<2))
      (Eventually.of_forall fun _ => by norm_num)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => Or.inl le_rfl)
    simp only [zero_add] at h
    simp only [Nat.cast_zero,mul_zero,add_zero]
    refine ⟨U,h.weaken d.pos (by linarith) (Eventually.of_forall fun p => ?_)⟩
    unfold quota; linarith
  | succ j ih =>
    push_cast at *
    obtain ⟨U,k⟩ := ih (by linarith)
    have b : (D.w+2+j)*ε ≤ δ :=
      (mul_le_mul_of_nonneg_right (by linarith only [D.one,hj]) ep.le).trans budget
    have ju : (j : ℝ) ≤ j+1 := by linarith
    have f := k.forward dp b (Nat.cast_nonneg j) ju (by linarith)
    let g (p : L.Peak) := 6 * (L.drop j p - L.drop (j+1) p) + 20*δ
    have offer : ∀ᶠ c in small, Offers ε U g c := by
      filter_upwards [f] with c t
      refine t.mono fun p r => Or.inr ?_
      unfold g
      linarith only [r,mul_le_mul_of_nonneg_left fit (c.mass_pos (E := E)).le]
    have nn (p : L.Peak) : 0 ≤ g p :=
      add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (p.anti ju))) (by positivity)
    obtain ⟨V,v⟩ := k.batch d ep zero_lt_one (Eventually.of_forall nn) offer
    rw [add_assoc (D.w+2)] at v
    refine ⟨V,v.weaken d.pos (by linarith) (Eventually.of_forall fun p => ?_)⟩
    unfold quota g; linarith

lemma store (d : L.Dynamic E) (large : 1024 ≤ D.w) (n : ℕ) (w : D.w = n) :
    ∃ U, L.Vault D U := by
  have wp := D.pos
  let δ := 1 / D.w
  have dp : 0 < δ := by unfold δ; positivity
  have speed : D.w*δ = 1 := by unfold δ; field_simp
  let ε := δ / (4*D.w)
  have ep : 0 < ε := by unfold ε; positivity
  have budget : 4*D.w*ε ≤ δ := by unfold ε; field_simp; exact le_rfl
  obtain ⟨U,k⟩ := pile d ep budget n w.ge
  rw [← w] at k
  refine ⟨U,d.toGround,k.rat,?_,k.height.trans
    (mul_le_mul_of_nonneg_right (by linarith) d.pos.le),?_⟩
  · let C := D.w/2 + 42
    have peak : ∀ᶠ p in L.high, ∀ z, L.drop 0 p ≤ z → rk (U p.r) ≤ C + 12*z := by
      filter_upwards [k.rank] with p h
      intro z le
      refine h.trans ?_
      unfold quota C
      linarith only [le,speed,p.nn D.w]
    obtain ⟨F,m,t⟩ := repeat_pass d (fun r _ z => rk (U r) ≤ C + 12*z)
      peak tendsto_natCast_atTop_atTop
    refine (((Mean.const C).add (m.mul (by norm_num : (0:ℝ) ≤ 12))).mono ?_).trans
      (by unfold C; linarith)
    filter_upwards [t] with r h
    exact h.exists.choose_spec
  · have b : (D.w+2+D.w)*ε ≤ δ :=
      (mul_le_mul_of_nonneg_right (by linarith) ep.le).trans budget
    change ∀ᶠ b in small, ∀ x : ℕ → ℝ, Tendsto x atTop atTop →
      ∃ F : Ω → ℝ, Mean F (b.mass E * (8 / D.w)) ∧ ∀ᵐ r ∂volume, L.Remote D b x r (U r) (F r)
    filter_upwards [k.forward dp b le_rfl (half_pos wp).le (by linarith)] with c f
    intro x far
    have mp := (c.mass_pos (E := E)).le
    let P (r : Ω) y z := L.V.Rational (L.line y r) ∧
      gap (L.stash D c y r) (U r) ≤ (c.mass E * (2/D.w)) * (z+1)
    have peak : ∀ᶠ p in L.high, ∀ z, L.drop 0 p ≤ z → P p.r p.y z := by
      filter_upwards [f] with p h
      intro z le
      have cheap : 3*δ ≤ 1 := by unfold δ; field_simp; linarith
      have sum : L.drop 0 p - L.drop (D.w/2) p + 3*δ ≤ z+1 := by
        linarith only [le,cheap,p.nn (D.w/2)]
      refine ⟨p.rat,?_⟩
      field_simp
      linarith only [h.trans (mul_le_mul_of_nonneg_left sum mp)]
    obtain ⟨F,m,t⟩ := repeat_pass d P peak far
    exact ⟨_,((m.add (Mean.const 1)).mul (mul_nonneg mp
      (by positivity : 0 ≤ 2/D.w))).trans (by exact (by ring : _ = _).le), t⟩

end Loop

theorem prove_store [Full B.R] [HaveCanSpec] [B.Regular] [Excess B.R]
    [DeviationAPI] [Source E] : StoreAPI B E := by
  intro D sound large n w Ω _ _ L d
  exact Loop.store d large n w

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
