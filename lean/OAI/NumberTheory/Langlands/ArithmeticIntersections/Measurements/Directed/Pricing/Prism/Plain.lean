module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.MarketBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Quantitative
public import OAI.NumberTheory.Langlands.Tensor.Power
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player.Rules
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Desk.Width

@[expose] public section

noncomputable section

/-!
# Pricing test with ordinary coefficients and a general additional player.

If the latter permits an offer (without slack) whose weighted sum
has call positive, then their joint player can attain the corresponding bid.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open CategoryTheory.Langlands

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

section

variable {X Y U V : C}

lemma left_smul (f : Mor X Y) (g : Mor U V) (q : ℚ) :
    (q • f) ⊗ₐ g = q • (f ⊗ₐ g) := map_rat_smul (tMapRight _ _ g) q f

lemma right_smul (f : Mor X Y) (g : Mor U V) (q : ℚ) :
    f ⊗ₐ (q • g) = q • (f ⊗ₐ g) := map_rat_smul (tMapLeft f _ _) q g

lemma wl_smul (X : C) (g : Mor U V) (q : ℚ) :
    X ◁ₐ (q • g) = q • (X ◁ₐ g) := right_smul _ g q

lemma powers_smul (s : Shape) (f : Mor X Y) (q : s.pos → ℚ) :
    s.map (fun j => q j • f) = (∏ j, q j) • s.map (fun _ => f) := by
  induction s with
  | one => simp [Shape.pos]; rfl
  | leaf => rw [Fintype.prod_unique]; rfl
  | pair s t l r =>
    change s.map _ ⊗ₐ t.map _ = (∏ j : s.pos ⊕ t.pos, q j) • (s.map _ ⊗ₐ t.map _)
    rw [Fintype.prod_sum_type, l (fun i => q (.inl i)), r (fun i => q (.inr i)), left_smul,
        right_smul,mul_smul]

end

variable {L : Type} [Finite L] {t : Timer I}

abbrev weight (q : L → ℚ) (i) (l : words t L i) := ∏ j, q (l j)

abbrev quant (C : Ac.{0}) [Tensor C] [QLinear C] (q : L → ℚ) (l) :=
  q l • aid (tUnit C)

variable {S : Label I}

omit [Zero H] in
lemma parcel_quant (q : L → ℚ)
    (x : Probe H .send S (cable t (.one : Ports C)))
    (y : Probe H .take S (cable t (.one : Ports C))) (i l) :
    (parcel t .one .one (quant C q) x y).run i l =
      weight q i l.2 • (parcel t .one .one (fun _ => aid _) x y).run i l := by
  have e : load t .one .one (quant C q) i l.2 =
      weight q i l.2 • load t (.one : Ports C) .one (fun _ => aid _) i l.2 := by
    simp only [load,powEntries,batch,quant]
    rw [powers_smul _ _ (fun j => q (l.2 j)), Mor.qsmul_seq, Mor.seq_qsmul]
  change Jack.attach (load ..) _ _ = _ • Jack.attach (load ..) _ _
  rw [e]
  simp only [Jack.attach, wl_smul,Mor.qsmul_seq,Mor.seq_qsmul]

open Player

lemma test (d : Contracts w) (q : L → ℚ)
    {P : Player w (words w.t L)} {o : Offer C H (Label.one ×ₗ words w.t L)}
    (p : P.permits o) {f} (s : w.Safe o.src o.tgt f)
    (hf : ∀ᶠ i in w.t.fl, f i = ∑ᶠ l, weight q i l • o.run i ((),l))
    {a} (pos : 0 < w.b.call o.src o.tgt f (a-o.bill)) :
    ∃ b > a, (job w .one .one (quant C q) * P).Attain b := by
  have sim := ((Sim.pad P).trans (Sim.comm ..)).trans ((d.unit L).2.right _)
  obtain ⟨_, ⟨_,r,⟨x,y,px,py,rfl⟩,pr,rfl⟩,eb,e,g,h⟩ := sim p
  let k := (parcel w.t .one .one (quant C q) x y).pair r
  have pk : (job w .one .one (quant C q) * P).permits k :=
    permits.mul (parcel_permits _ px py) pr
  have bal : k.Balance := e.balance.symm.trans (s.balance.trans g.balance)
  have legal := Player.legal _ pk
  have eq : w.b.call o.src o.tgt f = w.b.call k.src k.tgt k.total := by
    apply Link.call_eq (A := o.src) (D := k.src) (E := k.tgt) e g s (legal.safe bal)
    filter_upwards [hf,h] with i fi hi
    rw [fi, Mor.finsum_seq, Offer.total,Mor.seq_finsum]
    let j : _ ≃ (Label.one ×ₗ words w.t L) i := (Equiv.punitProd _).symm
    refine Eq.trans ?_ (finsum_comp_equiv j)
    apply finsum_congr
    intro l
    rw [Mor.qsmul_seq,hi]
    change _ = _ ≫ₐ (parcel w.t .one .one (quant C q) x y).run i ((),l) ⊗ₐ r.run i ((),l)
    rw [parcel_quant,left_smul,Mor.seq_qsmul]
  rw [eq, show o.bill = k.bill from eb] at pos
  have won : k.Win w a := ⟨bal,pos⟩
  obtain ⟨b,lt,win⟩ := won.higher legal
  refine ⟨b,lt,fun ε _ he hu => Click.hit ⟨_,(small_one _).slack he,_,pk,?_⟩⟩
  exact win.mono legal hu.le

omit [Finite L] in
lemma allowedQuant {F : Tensor.Format (H × ℝ) L} (q : L → ℚ) :
    Allowed w.k.good .one .one F 0 (quant C q) :=
  ⟨(fun i => nomatch i), (fun i => nomatch i), .const 0, fun _ => .forward fun i => nomatch i⟩

lemma bound (lists : ListedMarket w) (d : Contracts w)
    {F : Tensor.Format (H × ℝ) L} {D : Desk _ (words w.t L)} (fits : D.Fits F)
    {q : L → ℚ} {a : ℝ}
    (price : (market w).val .one .one F 0 (quant C q) ≤ ↑a)
    {P : Player w (words w.t L)} (ahead : P.Ahead (D.play w))
    {o : Offer C H (Label.one ×ₗ words w.t L)} (p : P.permits o)
    {f} (s : w.Safe o.src o.tgt f)
    (hf : ∀ᶠ i in w.t.fl, f i = ∑ᶠ l, weight q i l • o.run i ((),l)) :
    w.b.call o.src o.tgt f (a - o.bill) = 0 := by
  refine le_antisymm (?_) (w.law.nonneg s _)
  by_contra! pos
  obtain ⟨b,lt,h⟩ := test d q p s hf pos
  exact lt.not_ge ((lists (allowedQuant _) fits).cap price b (ahead _ h))

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Linking ordinary rational tensor prices and ticket prices;
involution gate cost is at least its vertical baseline by composition.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open Curvature
open Tensor (Format)
open Classical

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

abbrev Plain (H : Type) := Tensor.Price (H × ℝ) ℚ

structure PiCompose {H : Type} (p : Plain H) : Prop where
  pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (A : ∀ i, Format (H × ℝ) (α i)) (t : ∀ i, α i → ℚ) :
    p.eval (Format.pi A) (Tensor.tpi t) = ∑ i, p.eval (A i) (t i)
  coeff {α β : Type} [Finite α] [Finite β]
    (A : Format (H × ℝ) α) (B : Format (H × ℝ) β) (M : Matrix β α ℚ) :
    p.CostLE A B M (p.eval (B.prod A) (fun i => M i.1 i.2))

/-- Tensor calculus lemmas seam. -/
def PiComposeAPI :=
  ∀ {H : Type} {p : Plain H}, p.Law .trivial → PiCompose p

structure Projection (w : World I C H) (p : Plain H) : Prop extends PiCompose p where
  law : p.Law .trivial
  lists : ListedMarket w
  deals : Contracts w
  ordinal {L : Type} [Finite L] (F : Format (H × ℝ) L) (q : L → ℚ) :
    p.eval F q = (market w).val .one .one F 0 (quant C q)
  width : p.width .trivial = Desk.width w
  shift {L : Type} [Finite L] (F : Format (H × ℝ) L) (q : L → ℚ) (h : ℝ) :
    p.eval (F.map fun y => (y.1,y.2+h)) q = p.eval F q
  diag {L : Type} [Finite L] [Nonempty L] (W : Finset (H × ℝ)) (h : W.Nonempty) :
    p.eval (.diag W h) (fun _ : L => 1) = ↑(p.width .trivial W * log (Nat.card L))

variable {ι : Type}

abbrev dims (d : ι → Letter) := fun j => (d j).sym

abbrev points (x : ι → H) (h : ℝ) := fun j => (x j,h)

variable {d : ι → Letter}
abbrev coeffs (g : RatGate (dims d)) := fun z => g (Prod.snd z) z.1

variable [Finite ι]

abbrev strand (d : ι → Letter) (x : ι → H) (h : ℝ) : Format (H × ℝ) (∀ j, (d j).sym) :=
  Format.pi fun j => .single (x j,h)

abbrev placard (d : ι → Letter) (x : ι → H) (h : ℝ) :=
  (strand d x 0).prod (strand d x h)

abbrev level (p : Plain H) (x : ι → H) (h : ℝ) (g : RatGate (dims d)) :=
  ratCost p g (points x 0) (points x h)

variable {w : World I C H} [TableLaw w] {p : Plain H} (pr : Projection w p)

omit [Zero H] in
lemma gap (p : Plain H) (x y : H × ℝ) :
    p.gap .trivial x y = p.width .trivial {x,y} := by
  unfold Tensor.Price.gap
  congr 1; ext; simp

namespace Projection
include pr

lemma vertical (x : H) (s t : ℝ) : p.gap .trivial (x,s) (x,t) = |s-t| := by
  rw [gap,pr.width,Desk.width_vert]

lemma upper (x y : H × ℝ) : p.gap .trivial x y ≤ w.g.dist x y := by
  rw [gap,pr.width]; exact Desk.width_le_dist w _ _

private lemma identity (x : ι → H) {h : ℝ} (hh : 0 ≤ h) :
    p.eval (placard d x h) (fun z => if z.2 = z.1 then 1 else 0) =
      ↑(h * entropy (dims d)) := by
  let := Fintype.ofFinite ι
  let F : ∀ j, Format _ (dims d j) := fun j => Format.diag {(x j,0),(x j,h)} (by simp)
  trans p.eval (Format.pi F) (Tensor.tpi fun _ _ => 1)
  · symm
    apply Tensor.Price.eval_pad _ (fun y => (y,y))
    · intro z a b
      simp only [placard,strand,F,Format.prod_eqAt,Format.pi_eqAt,Format.single_eqAt,
        Format.diag_eqAt, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and]
    · intro a; simp [Tensor.tpi]
    · rintro ⟨a,b⟩ hne
      apply ite_eq_right; change b ≠ a
      rintro rfl; exact hne ⟨_,rfl⟩
  rw [pr.pi,entropy,finsum_eq_sum_of_fintype,Finset.mul_sum,WithBot.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pr.diag, ← gap, pr.vertical, zero_sub, abs_neg, abs_of_nonneg hh]

omit pr [Zero H] in
private lemma fmt_shift (d : ι → Letter) (x : ι → H) (h : ℝ) :
    ((placard d x h).map fun y => (y.1,y.2+h)) =
      (strand d x h).prod (strand d x (h+h)) := by
  ext z a b
  simp only [placard,strand,Format.map_eqAt,Format.prod_eqAt, Format.pi_eqAt,Format.single_eqAt]
  constructor
  · exact fun f => ⟨fun j e => (f (x j,0) (by simp [e])).1 j rfl,
      fun j e => (f (x j,h) e.symm).2 j rfl⟩
  · rintro ⟨l,r⟩ y rfl
    exact ⟨fun j e => l j (by simp [e]), fun j e => r j (by rw [e])⟩

lemma baseline (x : ι → H) {h : ℝ} (hh : 0 ≤ h) {g : RatGate (dims d)}
    (ig : involution g) :
    h * entropy (dims d) ≤ level p x h g := by
  have ha := pr.coeff (strand d x h) (strand d x 0) g.transpose
    (strand d x (h+h)) (coeffs g)
  have hs := pr.shift (placard d x h) (coeffs g) h
  rw [fmt_shift] at hs
  have ac : Tensor.act g.transpose (coeffs g) = (fun z => if z.2 = z.1 then 1 else 0) := by
    funext z
    refine Eq.trans ?_ (ig z.2 z.1)
    exact finsum_congr fun _ => mul_comm _ _
  rw [hs, ac, pr.identity x (add_nonneg hh hh)] at ha
  let q := p.eval (placard d x h) (coeffs g)
  change _ ≤ q + q at ha
  change _ ≤ q.unbotD 0
  generalize q = u at ha ⊢
  induction u with
  | bot => exact (WithBot.coe_ne_bot (le_antisymm ha bot_le)).elim
  | coe z =>
    rw [← WithBot.coe_add,WithBot.coe_le_coe] at ha
    change _ ≤ z; linarith

end Projection

omit [Zero H] in
lemma level_ge {d : ι → Letter} (p : Plain H) (x : ι → H) (h) (g : RatGate (dims d)) :
    p.eval (placard d x h) (coeffs g) ≤ ↑(level p x h g) := by
  suffices ∀ a : WithBot ℝ, a ≤ ↑(a.unbotD 0) from this _
  intro a; induction a with
  | bot => exact bot_le
  | coe => exact le_rfl

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
