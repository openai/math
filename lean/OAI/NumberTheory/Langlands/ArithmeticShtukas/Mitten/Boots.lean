module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Merchant
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bonus


import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin

/-!
# All-height amplitude
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

section Amplitude


open PIT Supply Teller Bakery Pillar Emission Lander

variable {I : Type} {M : Machine I} {p : Lamps M}
  {σ : Type} {O : Orchard σ} {S : Station I} {h : Holders p}
  {R : Wall.Roster} {P : Wall.Shape R}

variable (q : Period S h O)

def Flat : Prop := ∀ A i, (q.booklet.page A i).stall.width = 1

theorem sal_panel (a : O.Fee) (i : I) (A : Tokens) :
    (h i).sal (q.panel a i A) :=
  reseat_sal (g := h.gears i)
    ((q.wallet i A.pay).sticker_sal (holders h) a i) (M.V i A)

private lemma thick_reseat {l : Gear} {X : l.N} {p : l.c.Cut X} {t : ℝ}
    (k : Depths.D t _ ≤ p) (Y : l.N) :
    Depths.D t _ ≤ reseat Y p := by
  unfold reseat
  split
  · subst Y; exact k
  · exact le_top

variable {q}

theorem Flat.panel (f : Flat q) {a : O.Fee} {t : ℝ} (bound : ∀ k, a k ≤ t)
    (i) (A : Tokens) :
    Depths.D t _ ≤ q.panel a i A := by
  refine thick_reseat (l := h.gears i) ?_ _
  nth_rw 1 [← one_mul t, ← f A.pay i]
  exact (q.wallet i A.pay).sticker_thick (holders h) bound i


section
variable {B : Bench} {l : Lamp B} {x : Holder l}
    (k : Sleeve x)

include k

lemma snow_depth (n : ℕ) (X : B.N) :
    ∃ D : x.c.Cut X, D = Depths.D (n * x.width) _ ∧ x.sal D ∧
      x.showCut D = (snow (l.τ.app (l.eval X)) n).range := by
  induction n with
  | zero =>
    refine ⟨⊤,?_, x.shelf.top X, ?_⟩
    · rw [Nat.cast_zero, zero_mul, ← tau_range, tau_zero]; simp
    · rw [k.valid.top, snow]; simp
  | succ n ih =>
    obtain ⟨D,rfl,s,e⟩ := ih
    refine ⟨_, ?_, k.valid.sal_push x.width s, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul, ← tau_range, ← tau_range,
        tau_add (mul_nonneg (Nat.cast_nonneg _) x.pos.le) x.pos.le, Mor.range_seq]
    · rw [k.valid.push _ s, k.alpha, e, snow, Mor.range_seq]
      rfl

end

theorem Flat.thick (f : Flat q)
    (i) (s : Sleeve (h i))
    {a : O.Fee} {n : ℕ} (bound : ∀ k, a k ≤ n * (h i).width)
    (A : Tokens) :
    blanket p (fun _ => n) i A ≤ (q.panel a).screen i A := by
  obtain ⟨D,rfl,k,e⟩ := snow_depth s n (M.V i A)
  apply inf_eq_left.mp
  change (snow _ n).range ⊓ (h i).showCut (q.panel a i A) = (snow _ n).range
  rw [← e, ← s.valid.inf k (sal_panel ..), inf_eq_left.mpr (f.panel bound ..)]


/-- Annual lower and upper coupons contain high enough power-images, literally all terms. -/
def Boots {D : Type} (x : Office M D) : Prop :=
  ∀ a, ∃ n : ℕ, ∀ m ≥ n, ∀ b i A,
    blanket x.lamp (fun _ => m) i A ≤ x.duo.cut a b i A

variable {v : Viewer M} {g : Holders v.lamp} {Q : Wall.Counter P S.F}
  {y : Period.Till S v g Q}

theorem boots (ok : y.Opened) (flat : Flat y.era)
    (sl : ∀ i, Sleeve (g i)) (width : ∀ i, (g i).width = y.era.W) :
    Boots y.deposit.office := by
  intro a
  have paid : y.fee a ∈ y.O.costs := ok.tiler.mem _
  obtain ⟨b,-,hb⟩ := ok.bank.sound.bounded paid
  have pos := ok.bank.imprint.pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((b + y.era.W) / y.era.W)
  refine ⟨n, ?_⟩
  intro m le e i A
  let x := y.deposit.recipe.due a e
  change _ ≤ (y.era.panel x).screen i A
  refine flat.thick i (sl i) (fun k => ?_) A
  rw [width i]
  apply le_trans (b := b + y.era.W) _ (((div_lt_iff₀ pos).mp hn).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) pos.le))
  cases e
  · exact (hb k).trans (le_add_of_nonneg_right pos.le)
  · exact add_le_add (hb k) le_rfl


end Amplitude

/-! ## Absolute alignment of offered and realized cuts -/


open PIT Supply Teller Bakery Wall Emission Lander
open scoped _root_.Topology

section

variable {B : Bench} {p : Lamp B} {h : Holder p} (g : h.Valid)
    {X : B.N} {u v : h.c.Cut X}

include g

lemma show_gap (s : h.sal u) (t : h.sal v) :
    p.factor * gap (h.showCut u) (h.showCut v) = gap u v / h.width := by
  change _ * ((len _).sb _ - (len _).sb (_ ⊓ _)) = _
  rw [mul_sub, ← g.inf s t, g.length s, g.length (h.shelf.inf s t), ← sub_div]
  rfl

lemma show_dist (s : h.sal u) (t : h.sal v) :
    p.factor * dist (h.showCut u) (h.showCut v) = dist u v / h.width := by
  change _ * (gap _ _ + gap _ _) = _
  rw [mul_add, show_gap g s t, show_gap g t s, ← add_div]
  rfl

end


namespace Fleece

open Cabinet

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I} {f : Face}
    {r : Run g.costumer T} {m : T.Records}
    {R : Wall.Roster} {P : Wall.Shape R} {Q : Counter P f}
    (y : Period.Till (m.station U f) (r.month m) (r.holder m) Q)
    (c : Cabinet r y.O)
    (a : Q.Yaw) (b : Bool)

abbrev request : y.O.Fee := y.deposit.recipe.due a b

abbrev offer (i) (w) := c i (request y a b) w

/-- Price sticker in ambient book wire via bill, in the realized viewer. -/
abbrev priceTag (i) (A : Tokens) :=
  ((r.pay i).lamp.eval.map ((r.actor i).bill (m i) A)).pull
    (y.deposit.office.duo.cut a b i A)

/-- Ambient price pledged in advance at wire address. -/
abbrev offerTag (i) (w) :=
  (r.pay i).showCut (offer y c a b i w).clip

variable {y a}

lemma priceTag_shows (gr : r.Ground) (i) (A : Tokens) :
    priceTag y a b i A =
      (r.pay i).showCut (pricePull y.era (request y a b) i A) :=
  ((gr.sleeve i).valid.comap _ (sal_panel y.era (request y a b) i A)).symm

lemma sal_priceTag (i) (A : Tokens) :
    (r.locker i).shelf.sal (pricePull y.era (request y a b) i A) :=
  (r.locker i).shelf.comap _ (sal_panel y.era (request y a b) i A)

lemma sal_offer (e : Earned c y.era) (i) (w) :
    (r.locker i).shelf.sal (offer y c a b i w).clip :=
  e.sal ..


variable {c} [Period.TillKit] {x : Qty}
    (o : y.Opened)
include o

lemma live_request (l : Q.ledger.live x a) :
    y.O.Live (y.era.annual.ink x) (request y a b) := by
  have h : y.O.Live (y.era.annual.ink x) (y.fee a) :=
    (Period.TillKit.active o).posted.live l le_rfl
  cases b
  · exact h
  · exact h.shift o.bank.sound o.bank.imprint.pos.le

theorem offers [PrintingKit]
    (gr : r.Ground) (width : ∀ i, r.d i = y.era.W)
    (e : Earned c y.era)
    {A : I → Tokens} {μ}
    (page : OrdMark (m.station U f) x A μ) (l : Q.ledger.live x a) :
    Tendsto (fun i => (r.pay i).lamp.factor *
      dist (offerTag y c a b i (Addr (m i).tray (A i))) (priceTag y a b i (A i))
      / (m.station U f).unit μ i) U.f (𝓝 0) := by
  have err := e.marker o.bank.toGood (live_request b o l) page
  have small := err.div_const y.era.W
  rw [zero_div] at small
  refine small.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [priceTag_shows b gr i]
  have eq := show_dist (gr.sleeve i).valid
    (sal_offer (a := a) _ b e i (Addr (m i).tray (A i)))
    (sal_priceTag (y := y) (a := a) b i (A i))
  refine Eq.trans ?_ (congrArg (· / _) eq.symm)
  rw [div_right_comm]
  exact congrArg (fun t => _ / t / _) (((gr.width i).trans (width i)).symm)

end Fleece
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

