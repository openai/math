module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Tiny

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tune
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Jet
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score

/-!
# Budgets and hops
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open ArithmeticGeometry.Langlands Langlands
open Axis First _root_.NumberField
open scoped Langlands.Ac

open Price Pave Filter Langlands.Search

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

lemma sum_le_d {X} {α : Type*} (s : Finset α) (x : α → Sb (M.gen X)) :
    ∑ i ∈ s, M.d X (x i) ≤ M.d X (s.sup x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty]
    exact ((M.ar 0).d_bot X).ge
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact ((add_le_add le_rfl ih).trans ((M.ar 0).d_super X _ _)).trans
      (add_le_of_nonpos_right ((M.flat 0).d_nonpos ..))

lemma sum_price {X} {α : Type*} {s : Finset α} {x : α → Sb (M.gen X)} {p : ℝ}
    (ind : s.SupIndep x) (hp : ∀ i ∈ s, M.h (x i) ≤ ↑(rk (x i)*p)) :
    M.h (s.sup x) ≤ ↑(rk (s.sup x)*p) := by
  rw [ind.rk_sup rk_bot, Finset.sum_mul, Engine.h, EReal.neg_le, ← EReal.coe_neg, ← Finset.sum_neg_distrib]
  refine le_trans ?_ (sum_le_d s x)
  clear ind
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add]
    refine add_le_add ?_ (ih (fun _ m => hp _ (Finset.mem_insert_of_mem m)))
    rw [EReal.coe_neg,EReal.neg_le]
    exact hp i (Finset.mem_insert_self ..)

lemma priced_gt {X} {s : Score (Sb (M.gen X))} (hs : 0 ≤ s) {p : ℝ} (hp : 0 ≤ p)
    (ok : ∀ t, 0 ≤ t → M.h (s.gt t) ≤ ↑(rk (s.gt t)*p)) :
    M.Priced s p := by
  intro t
  refine paid_le.mpr (paid_bound (s.tendsto_gt_left t)
    ((continuous_rk.tendsto' _ _ rfl |>.comp (s.tendsto_gt_left t)).mul_const p)
    (Eventually.of_forall (fun v => paid_le.mp ?_)))
  rcases le_or_gt 0 v with h|h
  · exact ok v h
  change -M.d X _ ≤ ↑(rk (s.gt v)*p)
  rw [gt_neg hs h, show M.d X ⊤ = 0 from (M.flat 0).d_top _, neg_zero, EReal.coe_nonneg]
  exact mul_nonneg (rk_nonneg _) hp

lemma ν_le (I : Band) : ν I ≤ Real.exp I.hi := by
  rw [ν,div_le_iff₀ I.len_pos]
  have u := Real.add_one_le_exp (I.lo-I.hi)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at u
  unfold FBand.len FBand.moment FBand.upper FBand.lower
  linarith

def mass (P : Mark g) (a : Vec g) := ∑ i, a i * (P i).height
def base (W : Width g) (F : GField) (a d : Vec g) (l h : ℝ) :=
  W.w + (∑ i, entropy (a i) (d i)) + h * max (rate F l) 0

lemma mass_nonneg (P) (ha : Pos a) : 0 ≤ mass P a :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (ha i).le (Apple.height_nonneg _))

lemma base_nonneg {d : Vec g} (hd : Depth a d) (l) (hh : 0 ≤ h) : 0 ≤ base W F a d l h :=
  add_nonneg (add_nonneg W.nonneg (Finset.sum_nonneg
    (fun i _ => entropy_nonneg (hd.pos i).le (hd.le i)))) (mul_nonneg hh (le_max_right ..))

variable {E : GField} {e : E ≤ F} {b : E.G}

section
variable [Issued M] [BoxBranchAPI]

lemma yard_price (ha : Pos a) (hw : 0 < W.w) {B : Block} (good : B.Good (W.w * E.d))
    (p : Fin g → Point F) {v d : Vec g} (hv : 0 ≤ v)
    (hd : Depth a d) (clip : ∀ i, d i = a i ∨ a i ≤ v i*d i) :
    M.Priced ((yard M W a e b).simplex B p v)
      (Real.exp (B.x+B.ℓ) * (base W F a d B.ℓ B.h + mass (markOf p) a)) := by
  obtain ⟨I,h,rfl⟩ := to_blk good.ℓ_pos good.short
  obtain ⟨hh,fi⟩ := blk_good.mp good
  rw [show (blk I h).x + (blk I h).ℓ = I.hi from add_sub_cancel ..]
  have nn := add_nonneg (base_nonneg (W := W) (F := F) hd I.len hh.le)
    (mass_nonneg (markOf p) ha)
  apply priced_gt (Pavement.simplex_inRange ..).1 (mul_nonneg (Real.exp_pos _).le nn)
  intro t ht
  let k := slope h a v
  have hk : 0 ≤ k := slope_nonneg hh ha hv
  rw [yard_gt ha hw hh fi _ hv ht]
  have sub : h*(1-t) ≤ h := mul_le_of_le_one_right hh.le (by linarith)
  apply sum_price
  · exact (Bundle_fiber.mpr fi).indep.mono fun c _ =>
      (pit_cap hk).trans (rect_mono le_rfl sub)
  intro c _
  have s (y) (dy : Depth a y) (pos : 0 < h*(1-t) - k ⬝ᵥ y) (i) : y i ≤ d i := by
    rcases clip i with l|l
    · rw [l]; exact dy.le i
    have z : k i * y i ≤ k ⬝ᵥ y := Finset.single_le_sum
      (f := fun i => k i * y i) (fun j _ => mul_nonneg (hk j) (dy.pos j).le) (Finset.mem_univ i)
    by_contra! gt
    have low : h ≤ k i * d i := by
      unfold k slope
      rw [div_mul_eq_mul_div, le_div_iff₀ (ha i), mul_assoc]
      gcongr
    linarith [mul_le_mul_of_nonneg_left gt.le (hk i)]
  obtain ⟨paid,price⟩ := low_bound (M := M) (c := c) hd (markOver p) (fi.ascend e)
    ((drop_cone hk).mono sub) s
  refine paid_le.mpr ⟨paid,price.trans (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _))⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (ν_pos I).le)
    (mul_le_mul_of_nonneg_right (ν_le I) nn)
  have fluxle : total flux (markOf p) a d ≤ mass (markOf p) a + ∑ i, entropy (a i) (d i) := by
    rw [mass, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold flux omitOrigin
    split
    · exact add_nonneg (mul_nonneg (ha i).le (Apple.height_nonneg _))
        (entropy_nonneg (hd.pos i).le (hd.le i))
    · exact le_rfl
  change _ ≤ base W F a d I.len h + _
  unfold base
  linarith [mul_le_mul_of_nonneg_left (le_max_left (rate F I.len) 0) hh.le]
end

variable {n : ℕ}
def footprint (a : Vec g) (p : Cfg g n) : Vec g := fun i => a i * p.v i.succ

def amount (W : Width g) (E F : GField) (a : Vec g) (p : Cfg g n) :=
  base W F a (footprint a p) p.δ (W.w * E.d * p.y0)

structure Gauge (W : Width g) (E F : GField) (a : Vec g) (p : Cfg g n) (V : Ax g → ℝ) : Prop where
  axes : Pos a
  width : 0 < W.w
  tiny : Bench.Tiny p (W.w * E.d)
  price : Real.exp (2*p.δ) * amount W E F a p < W.w * (1+tolerance n)
  small (i : Fin g) : W.w * E.d * p.y0 ≤ a i * p.v i.succ
  pivot (i : Fin g) : 1 / (N n : ℝ) ≤ a i * V i.succ
  mask (i : Fin g) : 1 / (N n : ℝ) ≤ a i * (1 - p.v i.succ)

lemma mass_update (ha : Pos a) (t : Fin g → Point F) (i) (z : Point F) :
    mass (markOf (Function.update t i z)) a ≤ mass (markOf t) a + a i * z.val.height := by
  unfold mass
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), markOf, Function.update_self, add_comm]
  refine add_le_add ?_ le_rfl
  rw [← Finset.add_sum_erase _ (fun j => a j * (markOf t j).height) (Finset.mem_univ i)]
  refine le_add_of_nonneg_of_le (mul_nonneg (ha i).le (Apple.height_nonneg _)) ?_
  exact (Finset.sum_congr rfl (fun j m => by rw [markOf, Function.update_of_ne (Finset.mem_erase.mp m).1])).le

namespace Gauge

variable {p : Cfg g n} {V : Ax g → ℝ} {X : ℝ}
    (G : Gauge W E F a p V)
include G

lemma slope : 0 ≤ Bench.slope p.v := fun i => inv_nonneg.mpr (G.tiny.meter_pos i.succ).le

lemma depth : Depth a (footprint a p) :=
  ⟨fun i => mul_pos (G.axes i) (G.tiny.meter_pos _), fun i =>
    mul_le_of_le_one_right (G.axes i).le (G.tiny.meter_lt _).le⟩

lemma amount_ge : W.w ≤ amount W E F a p :=
  (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ =>
    entropy_nonneg (G.depth.pos i).le (G.depth.le i)))).trans (le_add_of_nonneg_right
      (mul_nonneg ((G.tiny.marker 0).h_pos.le) (le_max_right ..)))

lemma bounds (X k) :
    let B := Bench.window p (W.w * E.d) X k
    X-p.δ ≤ B.x ∧ B.x+B.ℓ ≤ (X-p.δ)+2*p.δ :=
  ((Set.Ioc_subset_Ioc_iff (lt_add_of_pos_right _ p.δ_pos)).mp (G.tiny.fits X k).1).symm

variable {D : Bench g n (Point F) (Cut M W a F)}

lemma spike [Issued M] [BoxBranchAPI] (link : D.P = yard M W a e b)
    (t : Fin g → Point F) (k) :
    M.Priced (D.spike p (W.w * E.d) X t k)
      (Real.exp (X-p.δ) * (Real.exp (2*p.δ) * (amount W E F a p + mass (markOf t) a))) := by
  let z := Bench.window p (W.w * E.d) X k
  have good : z.Good (W.w * E.d) := G.tiny.marker _
  rw [Bench.spike,link]
  refine (yard_price G.axes G.width good t G.slope G.depth (fun i => .inr ?_)).mono ?_
  · unfold Bench.slope footprint
    have := G.tiny.meter_pos i.succ
    exact le_of_eq (by field_simp)
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (G.bounds X k).2)
    (add_nonneg (W.nonneg.trans G.amount_ge) (mass_nonneg _ G.axes))

lemma budget [Issued M] [BoxBranchAPI] (link : D.P = yard M W a e b)
    (t : Fin g → Point F) (cheap : ∀ i, (t i).val.height = 0) (k) :
    M.Priced (D.spike p (W.w * E.d) X t k)
      (W.w * Real.exp X * (1+tolerance n)) := by
  apply (G.spike link t k).mono
  rw [show mass (markOf t) a = 0 from by simp [mass,markOf,cheap], add_zero]
  rw [mul_comm W.w, mul_assoc]
  exact mul_le_mul_of_nonneg (Real.exp_le_exp.mpr (by linarith [p.δ_pos])) G.price.le
    (Real.exp_pos _).le (mul_nonneg W.nonneg (by linarith [G.tiny.t]))

variable {i : Fin g} {k : ℕ} {f : F ≤ τ.K k}

lemma pick (X) (i : Fin g) (l : Finset (Fin g → Point F)) (C : ℝ) (f : F ≤ τ.K k) :
    ∃ (R : ℝ) (z : Point F), 0 < R ∧ C < Real.exp (X-p.δ) * a i * R ∧
      ∀ t ∈ l, t i ≠ z ∧ Shower (clearAt f) (t i) z R ∧
        Real.exp (2*p.δ) * (amount W E F a p + mass (markOf (Function.update t i z)) a) ≤
          a i * R * (1+tolerance n) := by
  let d := Real.exp (2*p.δ)
  have lt : d < 1+tolerance n :=
    lt_of_mul_lt_mul_left (by
      rw [mul_comm W.w d]
      exact (mul_le_mul_of_nonneg_left G.amount_ge (Real.exp_pos _).le).trans_lt G.price) W.nonneg
  obtain ⟨r,dr,rr⟩ := exists_between ((div_lt_one (by linarith [G.tiny.t])).mpr lt)
  have gap := sub_pos.mpr ((div_lt_iff₀ (by linarith [G.tiny.t])).mp dr)
  have rp := (div_pos (Real.exp_pos _) (by linarith [G.tiny.t])).trans dr
  let s : l → Apple := fun t => t.1 i
  obtain ⟨q,ov,h,pot⟩ := potential (eventually_clear f) (Set.finite_range s)
    (by rintro _ ⟨t,rfl⟩; exact (t.val i).2.mono f)
  let z (m : ℕ) : Point F := ⟨q m,ov _ _⟩
  let R (m : ℕ) := r * (q m).height
  have hi := G.axes i
  have aux : ∀ᶠ m in atTop, ∀ t ∈ l, t i ≠ z m ∧ Shower (clearAt f) (t i) (z m) (R m) ∧
      d * (amount W E F a p + mass (markOf (Function.update t i (z m))) a) ≤
        a i * R m * (1+tolerance n) := by
    rw [eventually_all_finset]
    intro t mem
    obtain ⟨b,hb⟩ := pot _ (Set.mem_range_self (f := s) ⟨t,mem⟩)
    filter_upwards [hb,h.eventually (eventually_gt_atTop (t i).val.height),
      (h.const_mul_atTop (sub_pos.mpr rr)).eventually (eventually_ge_atTop (-b)),
      (h.const_mul_atTop (mul_pos hi gap)).eventually
        (eventually_ge_atTop (d * (amount W E F a p + mass (markOf t) a)))]
      with m sh ne loss cost
    obtain ⟨u,v,w⟩ := sh

    refine ⟨fun e => ?_, ⟨u,v,(le_trans (by unfold R; linarith) w)⟩, ?_⟩
    · rw [e] at ne
      exact lt_irrefl _ ne
    · refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mass_update G.axes t i (z m)))
        (Real.exp_pos _).le).trans ?_
      dsimp only [z,R,d] at cost ⊢
      linarith only [cost]
  have rt := h.const_mul_atTop rp
  obtain ⟨m,ok,pos,big⟩ := (aux.and ((rt.eventually (eventually_gt_atTop 0)).and
    ((rt.const_mul_atTop (mul_pos (Real.exp_pos (X-p.δ)) hi)).eventually (eventually_gt_atTop C)))).exists
  exact ⟨_,_,pos,big,ok⟩

variable [Issued M] [BoxBranchAPI] [ScoutTheory]

lemma pay (link : D.P = yard M W a e b) {R : ℝ} {t : Fin g → Point F} {z : Point F}
    (pos : 0 < R) (sh : Shower (clearAt f) (t i) z R)
    {B : Block} (good : B.Good (W.w * E.d)) (lo : X-p.δ ≤ B.x)
    {v : Vec g} (nn : 0 ≤ v) {x : ℝ} (vx : v i = x⁻¹) (xp : 0 < x)
    (clip : B.h ≤ a i * x)
    {w} (le : w ≤ Real.exp (X-p.δ) * a i * R * x) :
    M.Trades (D.P.simplex B t v)
      (D.P.simplex B (Function.update t i z) v) w := by
  rw [link]
  apply slip_trades (f := f) (R := R) (i := i) G.axes G.width good
    (fun _ n => (Function.update_of_ne n _ _).symm) nn
    (by rw [vx]; positivity) _ (by simpa using sh)
  · rw [vx,div_inv_eq_mul, mul_right_comm _ x]
    have := G.axes i
    refine le.trans ?_
    gcongr
  · rwa [vx,← div_eq_mul_inv,div_le_iff₀ xp]

lemma fuel (link : D.P = yard M W a e b)
    (hv : ∀ i, 0 < V i) {r : ℝ} (hr : 0 < r) :
    D.JetFuel p (W.w * E.d) r V := by
  classical
  intro X i s l C
  obtain ⟨k,f⟩ := τ.cofinal F
  obtain ⟨R,z,pos,big,ok⟩ := G.pick X i (insert s l) C f
  have sp := ok s (Finset.mem_insert_self ..)
  have ai := G.axes i
  have nn := mul_nonneg (mul_nonneg (Real.exp_pos (X-p.δ)).le ai.le) pos.le
  refine ⟨_,big,z,sp.1,fun t m _ => ?_,fun t m j => ?_,?_,?_⟩
  · apply (G.spike link _ _).mono
    rw [mul_assoc _ (a i), mul_assoc (Real.exp _) (a i * R)]
    exact mul_le_mul_of_nonneg_left (ok t (Finset.mem_insert_of_mem m)).2.2
      (Real.exp_pos _).le
  · exact G.pay link pos (ok t (Finset.mem_insert_of_mem m)).2.1
      (G.tiny.marker _) (G.bounds X j).1 G.slope rfl (G.tiny.meter_pos _) (G.small i)
      (mul_le_of_le_one_right (mul_nonneg nn (G.tiny.meter_pos _).le) (by linarith))
  · exact G.pay link pos sp.2.1 (G.tiny.inner X) le_rfl (fun i => inv_nonneg.mpr (hv i.succ).le)
      rfl (hv _) (G.pivot i) (mul_le_mul_of_nonneg_left (sub_le_self _ hr.le) nn)
  · have vi := sub_pos.mpr (G.tiny.meter_lt i.succ)
    unfold Bench.mask
    exact G.pay link pos sp.2.1 (G.tiny.inner X) le_rfl
      (Pi.single_nonneg.mpr (inv_nonneg.mpr vi.le)) (Pi.single_eq_same ..) vi (G.mask i)
      (mul_le_mul_of_nonneg_left (by linarith [G.tiny.t,G.tiny.meter i.succ]) nn)

end Gauge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
