module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Snow.Court
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Saturation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Separation

/-! Cold GHZ opposition and thermal bound. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

namespace Snow
open Fan Mat
open scoped ENNReal

variable {a : Ambient} {K : Type} [Field K]
variable {A B C D : Slot}

variable [Live A]

theorem weight_real {u : Ultrafilter ℕ} {f : ℕ → ℝ} {v}
    (h : Tendsto f u (𝓝 v)) (s : ℝ) (t : ℕ → ℝ) :
    weight u s t (fun i => ↑(t i + f i)) =
      ENNReal.ofReal (Real.exp (v/s)) := by
  refine tendsto_nhds_unique (weight_lim ..) ?_
  simp only [← WithBot.coe_add,fire_coe,show ∀ a b : ℝ, a+b + -a = b by intros; ring]
  exact ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp (h.div_const s))

def lot (A : Slot) [Live A] : Lot ℕ := ⟨A.card, Live.pos⟩

theorem fits : (lot A).Fits A := Lot.fits (c:=1) (by simp [lot])

@[simp] theorem size {m : Hub ℕ K} : (lot A).size m A = 1 := by
  rw [Lot.size_eq (c:=1) (by simp [lot]), Nat.cast_one]

namespace Court
variable (c : Court a K)

def shape (F : Fan) (p : Plane c.m A) : Prop :=
  ∃ (R : Deck Base A) (x : ℕ → K),
    Shows R (x • 1) p ∧
    (∀ i, (rackAt R i).Broadcast (F.edge 0 (a.lam i))) ∧
    (∀ i, (c.m.p i).logVal (x i) = ↑(F.center (a.lam i) (A.dim i)))

theorem origin (A : Slot) : c.shape (wire 0) (Plane.base c.m A) := by
  refine ⟨.leg 0 A, 1, by rw [one_smul]; exact shows_base .., fun i => ?_,by simp⟩
  rw [wire_edge, point,mul_zero,coord_zero]
  exact Rack.broadcast_leg ..

def bill (A : Slot) (F : Fan) :=
  c.m.pay (fun i => F.center (a.lam i) (A.dim i))

def paddle (A : Slot) [Live A] (F : Fan) : Plane c.m A :=
  c.piece (F.sheet a.toPlace A) (c.bill A F • 1)

theorem shape_paddle (A : Slot) [Live A] (F : Fan) :
    c.shape F (c.paddle A F) :=
  ⟨_,c.bill A F,c.shows_piece ..,fun _ => F.broadcast ..,fun _ => c.m.log_issue ..⟩

variable {c} (ha : a.Rated A)
include ha

theorem rate {F G : Fan} {p q : Plane c.m A} (h : c.shape F p) (g : c.shape G q) {s} (hs : 0 < s) :
    Row.rate east (lot A).val s p q =
      ENNReal.ofReal (Real.exp (F.sep G (a.rate A) / (2*s) / s)) := by
  obtain ⟨R,x,u,j,hx⟩ := h
  obtain ⟨S,y,v,k,hy⟩ := g
  rw [u.rate_eq v hs,Market.w,c.ultra,← weight_real (F.quote_limit G ha hs) _ (Row.tariff (lot A).val s)]
  congr 1
  funext i
  rw [tr_smul,tr_one, smul_mm,one_mm,Deck.cost_smul,Deck.cost_smul,
    hx,hy, Deck.cost,tensor_scene,one_apply, (j i).cold _ (shifted (k i) s),
    TF.width_eq _ (c.m.real_dist i) (c.m.large i)]
  rw [Nat.card_eq_fintype_card,← add_assoc,← WithBot.coe_add,← WithBot.coe_add]
  exact congrArg _ (F.cold_quote G (a.pos i) s (A.dim i))

theorem qrate {F G : Fan} {p q : Plane c.m A} (h : c.shape F p) (g : c.shape G q)
    {s} (hs : 0 < s) :
    Q east (lot A) s p q = Real.exp (F.sep G (a.rate A) / (2*s) / s) := by
  rw [Q,rate ha h g hs,ENNReal.toReal_ofReal (Real.exp_pos _).le]

variable (c)

theorem opp (F : Fan) : Opp east (lot A) (c.paddle A F) (c.paddle A F) := by
  have h := c.shape_paddle A F
  refine ⟨⟨fits,fun {_} hs => ?_⟩,⟨fits,fun {_} hs => ?_⟩,fun {_} hs => ?_⟩
  · rw [rate ha h (c.origin A) hs]; simp
  · rw [rate_rev hs,rate ha (c.origin A) h hs]; simp
  · rw [qrate ha h h hs]; simp

omit ha in
private theorem first (v : ℝ) :
    First (fun s => Real.exp (v/(2*s)/s)) 1 0 := by
  have h := ((First.exp (v/2)).tendsto.comp (tendsto_pow_atTop (α:=ℝ) two_ne_zero)).div_atTop tendsto_id
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [Function.comp_apply,id_eq]
  field_simp

theorem value (F : Fan) : V east (lot A) (c.paddle A F) = 0 := by
  apply At.value
  rw [At,size]
  exact (first _).congr (fun _ hs => (qrate ha (c.shape_paddle A F) (c.origin A) hs).symm)

variable (F G : Fan)

omit ha in
private theorem match_cost (A : Slot) [Live A] (s v : ℝ) (i) :
    ↑(Row.tariff (lot A).val s i +
      (F.long G (A i) (a.P i) 0 v - a.lam i/2 * Real.log 2)) ≤
    (deck ((F.sheet a.toPlace A).sum (G.sheet a.toPlace A))).cost
      (Deck.leg (pos east s) A) c.m.p
      (cols (c.bill A F • 1) ((c.m.cash v * c.bill A G) • 1)).tr i := by
  rw [Deck.cost_tr, east_pos, Deck.cost, tensor_scene]
  have hp : (a.P i).Inherits ((c.m.p i).pullCoeff c.τ) (a.σ i) := by
    rw [c.descends]; exact (a.fits i).inherits
  have h := Lift.switch (A i) hp F G s 0 0 v (c.bill A F i) ((c.m.cash v * c.bill A G) i)
    (by rw [zero_add,Nat.card_eq_fintype_card]; exact c.m.log_issue ..)
    (by
      rw [Pi.mul_apply,LogVal.map_mul,Nat.card_eq_fintype_card,WithBot.coe_add]
      exact congrArg₂ _ (c.m.log_issue ..) (c.m.log_issue ..))
  rw [Rack.tensor_scene,point,mul_zero,Nat.card_eq_fintype_card] at h
  rw [← WithBot.add_le_add_iff_right
      (WithBot.coe_ne_bot (a:=a.lam i/2 * Real.log 2)),← WithBot.coe_add,
      add_assoc,sub_add_cancel]
  have col {A : Slot} (x y : Mat A A K) : cols x y i = cat (x i) (y i) := by
    ext _ (_|_) <;> rfl
  rw [col,Mat.smul_apply,Mat.smul_apply,one_apply]
  refine le_trans (WithBot.coe_le_coe.mpr ?_) h
  exact add_le_add le_rfl (F.long_le G _ (a.fits i).sharp ..)

theorem bound (v : ℝ) :
    call a A F G v ≤ V east (lot A) (c.paddle A F ⊔ (c.paddle A G).shift v) := by
  have h := (c.opp ha F).full.sup ((c.opp ha G).left.shift v)
  have l := h.origin_limit.first
  rw [size] at l
  refine (First.exp _).le l (fun s hs => ?_)
  rw [← ENNReal.ofReal_le_ofReal_iff Q_nonneg,
    ofReal_Q hs h.good (Good.origin fits), paddle,paddle,
    ← c.piece_shift, ← mul_smul]
  refine le_trans ?_ (rate_mono hs (c.piece_cols _ _ _ _) le_rfl)
  rw [(c.shows_piece ..).rate_eq (shows_base ..) hs,mm_one,Deck.atPos_leg,zero_add,
    Market.w,c.ultra]
  have k := (call_limit a F G ha v).sub ((a.tendsto.div_const 2).mul_const (Real.log 2))
  rw [zero_div,zero_mul,sub_zero] at k
  rw [← weight_real k _ (Row.tariff (lot A).val s)]
  exact weight_mono hs.le (match_cost c F G A s v)

end Court
end Snow
end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
