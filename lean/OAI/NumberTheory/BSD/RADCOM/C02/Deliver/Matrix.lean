module
public import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Compile
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Theory

/-!
# Matrix expansion

For one contraction slot, we have a replay of its left input as
matrix times caption. Crossing with a right matrix gives a fresh-port
expansion into the caption ledger plus a matrix hit. This holds
with the hit meter charged, before the thermal limit, and with
any fixed denominator multiplier.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose Filter Topology
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Dusk
open Fan Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A}
         {B : frame}

open OAI.NumberTheory.HeckeWeil.G

/-- Left slot input data. -/
structure Slot (F : NF) (A : Finset Nat.Primes) (B : frame) where
  C : frame
  P : Rows ℕ
  air : ℕ → ∀ v : Tape.Local F A, ℝ → ∀ y, Flight Plane (B y → K v)
  spin : Spin C F
  cap : Path F A P
  gate : (C ▣ rackReg P) ⟶ᵍ B
  replay (i v t y) : Replays (air i v t y) ((spin.mat y).map v.val.2)
    (fun j => t * spin.score y j) (cap i v t y) (gate y)

/-- Long horizon, temperature calibration and shortening. -/
structure Span where
  T : ℝ
  J : ℝ
  k : ℝ

structure Span.Good (s : Span) : Prop where
  t : 0 < s.T
  j : 0 < s.J
  k : s.k ∈ Set.Ioc (0:ℝ) 1

def Span.horizon (s : Span) (l : Bool) := cut s.k l * s.T
def Span.H (s : Span) := s.T * s.J
def Span.distance (s : Span) (l : Bool) := s.horizon l * s.J

lemma Span.distance_eq (s : Span) (l : Bool) :
    s.distance l = cut s.k l * s.H :=
  mul_assoc ..

/-- Right matrix with auxiliary alphabet. -/
abbrev Test (F : NF) (B : frame) (α : Type) [Fintype α] [Nonempty α] :=
  Spin (B ▣ rackReg (.const _ α)) F

/-- Proposal for an admissible matrix card. -/
structure Bid where
  pad : ℝ
  d : ℕ+
  budget : ℝ

variable {α : Type} [Fintype α] [Nonempty α]

abbrev Test.air (h : Test F B α) (v : Tape.Local F A) (y : Y) :
    Flight Plane (B y × α → K v) :=
  .singleLeg 0 (h.score y) ((h.mat y).map v.val.2)

namespace Span

/-- Normalized column site. -/
def back (s : Span) (l : Bool) : Plane :=
  0 - s.distance l • zen

/-- Nominal displacement. -/
def d (s : Span) (R : Trial M) : Base :=
  aft M R.i R.n R.ι s.H

def shrink (s : Span) (R : Trial M) (l : Bool) :=
  R.ratio l * cut s.k l

lemma site_back (s : Span) (R : Trial M) (l : Bool) :
    R.site c l (s.back l) =
      c.deck.a.site (aftSite M R.i R.n R.u R.ι s.k s.H l) := by
  rw [R.site_eq, back, zero_sub, smul_neg, map_neg, ← sub_eq_add_neg,
    aftSite_eq, s.distance_eq]
  rfl

end Span

namespace Slot

variable (w : Slot F A B) (s : Span) (R : Trial M) (h : Test F B α) (b : Bid)

/-- Crossed gate with the auxiliary alphabet, routing the matrix hit. -/
def join (t : ℕ+) : w.C ⟨R.n,t⟩ × (α × w.P R.n) ≃ B ⟨R.n,t⟩ × α :=
  ((Equiv.refl _).prodCongr (.prodComm _ _)).trans
    ((Equiv.prodAssoc ..).symm.trans ((w.gate _).prodCongr (.refl _)))

/-- Hit matrix card. Row scores padded, all distances and scaling
nominal before shortening. -/
abbrev card :=
  w.spin.card h R.n (α × w.P R.n) (w.join R) b.d
    (R.nominal * s.T * s.J) (R.nominal * s.T) R.nominal b.pad b.budget

lemma dist_eq {s : Span} (hs : s.Good) :
    ‖s.d R‖ = (w.card s R h b).H := by
  rw [Span.d, Span.H, norm_aft _ _ _ _ (mul_pos hs.t hs.j).le]
  exact (mul_assoc ..).symm

/-- Actual hit less pad. -/
def strike (c : Camp F M A) : Play c (α × w.P R.n) :=
  Play.hit c R.scale s.k (harbor R.u) (s.d R) (w.card s R h b) id +
    Play.bonus c R.scale (-(R.nominal * b.pad))

abbrev caption (c : Camp F M A) :=
  page c w.cap R.i s.k s.T s.H R.n R.u R.ι

variable (c : Camp F M A) (l : Bool) (v : Tape.Local F A)

/-- Negative meter in actual physical units (thermal coin).
Independent of the test and denominator. -/
def debit (t : ℕ+) : ℝ :=
  -(s.shrink R l *
    Charge.lse (R.nominal * s.T * s.J)
      (fun j => R.nominal * s.T * w.spin.score ⟨R.n,t⟩ j))

/-- Local hit device, unpadding scores. -/
abbrev hitDev (t : ℕ+) : Device c.deck.S.Site (α × w.P R.n → K v) :=
  (((w.card s R h b).dev t id (R.site c l (s.back l)) (R.site c l 0)
      (s.shrink R l) (R.ratio l)).map (fun f a => v.val.2 (f a))).bonus
        (R.ratio l * (-(R.nominal * b.pad)))

lemma dusk_cash {S : Scene} {β : Type} (C : Charge.Card F) (v : FinPlace F)
    (x : β → C.X) (m n : S.Site) (s r b : ℝ) :
    C.dusk v x m n s r + cash b =
      mint S (fun t => ((C.dev t x m n s r).map (fun f a => v.2 (f a))).bonus b) +
      coin (fun t => -(s * C.meter t)) := by
  rw [mint_bonus, coin_const, add_right_comm _ (cash _) (coin _), mint_eq, coin_eq, ← pack_add]
  rfl

lemma strike_get :
    Play.get l v (w.strike s R h b c) =
      mint c.deck.S (w.hitDev s R h b c l v) + coin (w.debit s R l) := by
  have e := dusk_cash (w.card s R h b) v.val (fun z : α × w.P R.n => z)
    (R.site c l (s.back l)) (R.site c l 0) (s.shrink R l) (R.ratio l)
    (R.ratio l * (-(R.nominal * b.pad)))
  refine Eq.trans ?_ e
  rw [s.site_back, R.site_zero]
  rfl

abbrev step (t : ℕ+) :=
  w.air (R.room l) v (s.horizon l) ⟨R.n,t⟩

abbrev slid (t : ℕ+) :=
  (w.step s R l v t).move (· - s.distance l • zen)

/-- The actual full contraction flight to be trimmed. -/
abbrev reel (t : ℕ+) : Flight Plane (α → K v) :=
  (w.slid s R l v t).fuse (h.air v ⟨R.n,t⟩)

abbrev captionAir (t : ℕ+) :=
  w.cap (R.room l) v (s.horizon l) ⟨R.n,t⟩

abbrev captionSlid (t : ℕ+) :=
  (w.captionAir s R l v t).move (· - s.distance l • zen)

lemma caption_get :
    Play.get l v (w.caption s R c) = R.drop c l v (w.captionSlid s R l v) := by
  rw [caption, get_page, aftSite_eq, Trial.drop_drops]
  unfold captionSlid
  rw [Flight.drops_sub, s.distance_eq]
  rfl

omit [Fintype α] [Nonempty α] in
private lemma cross {C B P : Type} [Fintype C] [Fintype B] [Fintype P]
    (q : C × P ≃ B) (m : C → F) (n : B → F)
    (d : ℕ) (x : B → K v) (z : P → K v)
    (hp : ∀ i j, x (q (i,j)) = v.val.2 (m i) * z j) :
    (d : K v) * ∑ r, x r * v.val.2 (n r) =
      ∑ j, v.val.2 ((d : F) * ∑ i, m i * n (q (i,j))) * z j := by
  rw [← q.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hp, map_mul, map_sum, map_natCast, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- Reindex hit-column × caption-column as actual contraction columns. -/
private def mux {C X Z D : Type} (e : C × Z ≃ X) :
    (C × D) × Z ≃ X × D where
  toFun p := (e (p.1.1,p.2),p.1.2)
  invFun q := (((e.symm q.1).1,q.2),(e.symm q.1).2)
  left_inv p := by simp
  right_inv q := by simp

private lemma score (x y z : ℝ) :
    s.shrink R l * (R.nominal * s.T * x) +
    R.ratio l * (R.nominal * (y + b.pad)) +
    R.ratio l * (-(R.nominal * b.pad)) +
    R.meterUnit l * z =
    R.meterUnit l * (s.horizon l * x + z + y) := by
  rw [Span.shrink, Span.horizon, Trial.meterUnit_eq]
  ring

lemma reel_raw :
    Expands (R.drop c l v (w.reel s R h l v))
      (mint c.deck.S (w.hitDev s R h b c l v) +
       pre Prod.snd (Play.get l v (w.caption s R c))) := by
  have hd : (b.d.val : K v) ≠ 0 := Nat.cast_ne_zero.mpr b.d.pos.ne'
  rw [Trial.drop_mint, ← mint_scale _ _ hd, caption_get, Trial.drop_mint,
    ← mint_pre, ← mint_prod]
  refine expands_mint _ _ _ fun t => ?_
  let y : Y := ⟨R.n,t⟩
  obtain ⟨e,hval,hw,hloc⟩ := w.replay (R.room l) v (s.horizon l) y
  refine ⟨mux e, ?_, ?_, ?_⟩
  · -- Relation at each physical site, by the replay before placement.
    intro _ _ _ hrel a ea
    constructor
    · intro a' e'
      refine (hloc _ _ _).mpr ⟨?_, hrel.2 a ea a' e'⟩
      rintro rfl
      subst a
      exact hrel.1.1 ea.symm
    · rintro rfl
      exact hrel.1.2 ea.symm
  · rintro ⟨⟨i,j⟩,k⟩
    exact (score s R b l (w.spin.score y i) (h.score y j)
      ((w.captionAir s R l v t).w k)).trans (congrArg
        (fun r => R.meterUnit l * (r + h.score y j)) (hw (i,k)).symm)
  · rintro ⟨⟨i,j⟩,k⟩ a
    exact cross v (w.gate y) (fun u => w.spin.mat y u i)
      (fun r => h.mat y (r,a) j) b.d.val
      ((w.step s R l v t).val (e (i,k))) ((w.captionAir s R l v t).val k)
      (fun u r => hval (i,k) (u,r))

/-- Slot script with caption net y. -/
def script (y : Play c (w.P R.n)) : Play c (α × w.P R.n) :=
  w.strike s R h b c + Play.pull Prod.snd y

/-- Thermal coin subtracting the meter and the cash needed for the
caption's actual value from the net caption play. -/
def offset (r : ℝ) : ℕ+ → ℝ := w.debit s R l + fun _ => -r

private lemma offset_cancel {S : Scene} {p : Nat.Primes} {Z : Type}
    (x z : Ledger S p Z) (r : ℝ) :
    x + (z + cash r) + coin (w.offset s R l r) = x + coin (w.debit s R l) + z := by
  rw [offset, map_add, coin_const, ← add_assoc _ _ (cash r), add_add_add_comm _ (cash r),
    ← map_add, add_neg_cancel, map_zero, add_zero, add_right_comm]

theorem replay_script (y : Play c (w.P R.n)) (r : ℝ)
    (hy : Play.get l v (w.caption s R c) = Play.get l v y + cash r) :
    Expands (R.drop c l v (w.reel s R h l v) + coin (w.offset s R l r))
      (Play.get l v (w.script s R h b c y)) := by
  rw [script, map_add, Play.get_pull, strike_get]
  have he := (w.reel_raw s R h b c l v).plus (w.offset s R l r)
  rw [hy, map_add, pre_cash, offset_cancel] at he
  exact he

end Slot
end OAI.NumberTheory.BSD.RADCOM.CT.Deliver
