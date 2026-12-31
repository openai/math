module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.JobsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Caps.Bridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Measure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Caps.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Place

/-!
# Temporal bills: the step case

In order that a job offer contribute to a positive call, its bill
at a schedule taking values -1,0 in temporal order must be bounded.
This is the early rank cut, using the memory bound from a triangular
presentation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Caps

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L : Type} [Finite L]

/-- Bound on temporal bill (with arbitrary test context and bounded slack). -/
def Bill (w : World I C H) (P Q : Ports C) (f : L → Mor P.obj Q.obj) (r : ℝ) :=
  ∀ {S}, Small w.t S 1 → ∀ {x y : Offer C H (S ×ₗ words w.t L)},
    (job w P Q f).permits x → y.Legal w.t w.k →
    ∀ {z}, (x.pair y).Win w z → x.bill ≤ r

/-- Bound uniform across worlds (with the routing property). -/
def Curb (t : Timer I) (k : Kit C) (g : Gap H) (P Q : Ports C)
    (f : L → Mor P.obj Q.obj) :=
  ∃ r, ∀ b law wire,
    let w := World.mk t k g b law wire
    Routes w → Bill w P Q f r

section

variable {A B A' B' X Y U V X' Y' U' V' M : C}

omit [QLinear C] in
private lemma through (k : Kit C) {r : ℝ} (h : k.rank M ≤ r)
    {f : Mor (A ⊗ₒ A') (B ⊗ₒ B')} (b : Bridge M f)
    (x : Jack .send X Y A) (y : Jack .take U V B)
    (x' : Jack .send X' Y' A') (y' : Jack .take U' V' B') :
    Through k (Jack.attach f (x.pair x') (y.pair y'))
      ((k.rank Y * k.rank X') * (k.rank V * k.rank U') * r) := by
  obtain ⟨p,q,rfl⟩ := b
  let e : Mor (X ⊗ₒ U) ((Y ⊗ₒ V) ⊗ₒ M) :=
    Jack.attach p x ((tAssoc U B M).inv ≫ₐ y ▷ₐ M) ≫ₐ (tAssoc ..).inv
  let l : Mor (M ⊗ₒ X' ⊗ₒ U') (Y' ⊗ₒ V') :=
    (tAssoc ..).inv ≫ₐ Jack.attach q (M ◁ₐ x' ≫ₐ
      (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ A' ≫ₐ (tAssoc ..).hom) y'
  refine ⟨((Y ⊗ₒ V) ⊗ₒ M) ⊗ₒ X' ⊗ₒ U', ?_,
    (tInterchange ..).hom ≫ₐ e ▷ₐ _,(tAssoc ..).hom ≫ₐ _ ◁ₐ l ≫ₐ (tInterchange ..).hom,?_⟩
  · simp only [k.rank_tensor]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (mul_nonneg
      (mul_nonneg (k.rank_nonneg _) (k.rank_nonneg _))
      (mul_nonneg (k.rank_nonneg _) (k.rank_nonneg _))))
  · dsimp only [e,l,stage,Jack.attach,Jack.pair,Pole.other,Pole.join,tInterchange]
    strings

end

variable {A B X Y : Ports C} {f : L → Mor (A ⊗ₚ X).obj (B ⊗ₚ Y).obj}

private lemma bill_sorted
    (a : ∀ i, A.time i = -1) (b : ∀ i, B.time i = -1)
    (x : ∀ i, X.time i = 0) (y : ∀ i, Y.time i = 0)
    {M : L → C} (br : ∀ l, Bridge (M l) (f l)) {r : ℝ}
    (bound : ∀ i (l : words w.t L i),
      w.k.rank ((phase w.t i).eval (M ∘ l)) ≤ exp (r*w.t.N i)) :
    Bill w (A ⊗ₚ X) (B ⊗ₚ Y) f (1 + log (Nat.card L) + r) := by
  intro S small _ o h ho z win
  have safe := (((job w _ _ f).legal h).pair ho).safe win.balance
  obtain ⟨_,_,hu,hv,rfl⟩ := h
  obtain ⟨u,u',hu1,hu2,rfl⟩ := hu.as_pair
  obtain ⟨v,v',hv1,hv2,rfl⟩ := hv.as_pair
  have scale := (((hu1.legal.toValid.tgtBound.mul hu2.legal.toValid.srcBound).mul
    (hv1.legal.toValid.tgtBound.mul hv2.legal.toValid.srcBound)).mul
      (exp_linear w.t r)).mul ho.toValid.srcBound
  simp only [add_zero] at scale
  have h : 0 ≤ 1 + log (Nat.card L) + (u.rate + v.rate + r) := by
    refine w.rank_cut_many safe ?_ (small.prod (small_words ..)) scale win.pos
    refine .of_forall fun i => ⟨_,rfl,fun l => ?_⟩
    exact (through w.k (bound i l.2) (Bridge.batch A B X Y _ fun _ => br _) ..).tensor
      (through_src w.k (o.run i l))
  change u.bill + u'.bill + (v.bill + v'.bill) ≤ _
  rw [hu1.bill_eq a,hv1.bill_eq b,hu2.bill_eq x,hv2.bill_eq y]
  linarith only [h]

lemma curb_sorted (t : Timer I) (k : Kit C) (g : Gap H)
    (a : ∀ i, A.time i = -1) (b : ∀ i, B.time i = -1)
    (x : ∀ i, X.time i = 0) (y : ∀ i, Y.time i = 0)
    (tri : ∀ l, Triangular (f l)) :
    Curb t k g (A ⊗ₚ X) (B ⊗ₚ Y) f := by
  choose M br using tri
  obtain ⟨r,h⟩ := packed_rank k t M
  exact ⟨1 + log (Nat.card L) + r,fun _ _ _ _ => bill_sorted a b x y br h⟩

variable {t : Timer I} {k : Kit C} {g : Gap H}
variable {P Q : Ports C}

lemma Curb.of_rewire {e d} (a : Rewire P X e) (b : Rewire Q Y d)
    {f : L → Mor P.obj Q.obj}
    (h : Curb t k g X Y (fun l => e.inv ≫ₐ f l ≫ₐ d.hom)) :
    Curb t k g P Q f := by
  obtain ⟨r,h⟩ := h
  refine ⟨r,?_⟩
  intro β law wire w routes S small x y hx hy z win
  have sim : (job w P Q f).Sim (job w X Y (fun l => e.inv ≫ₐ f l ≫ₐ d.hom)) :=
    routes a b fun _ => (IsoA.hom_inv_seq ..).symm
  obtain ⟨_,o,twin⟩ := sim hx
  rw [twin.1]
  exact h β law wire routes small o hy ((twin.pair hy.twin).win
    (((job w _ _ _).legal hx).pair hy) (((job w _ _ _).legal o).pair hy) win)

abbrev jump (r s : ℝ) : ℝ := if s < r then -1 else 0

lemma curb_jump (t : Timer I) (k : Kit C) (g : Gap H)
    {f : L → Mor P.obj Q.obj} (hf : ∀ l, Runs P Q (f l)) (r : ℝ) :
    Curb t k g (P.mapTime (jump r)) (Q.mapTime (jump r)) f := by
  have a := split_right r P
  have b := split_right r Q
  let s := jump r
  apply Curb.of_rewire (a.rewire.mapTime s) (b.rewire.mapTime s)
  exact curb_sorted (A := (splitAt r P).early.mapTime s) (X := (splitAt r P).late.mapTime s)
    (B := (splitAt r Q).early.mapTime s) (Y := (splitAt r Q).late.mapTime s) t k g
    (fun i => ((splitAt r P).early.mapTime_time s i).trans (ite_eq_left (a.early i)))
    (fun i => ((splitAt r Q).early.mapTime_time s i).trans (ite_eq_left (b.early i)))
    (fun i => ((splitAt r P).late.mapTime_time s i).trans (ite_eq_right (a.late i).not_gt))
    (fun i => ((splitAt r Q).late.mapTime_time s i).trans (ite_eq_right (b.late i).not_gt))
    (fun l => split_triangular r (hf l))

/-! ## Temporal synthesis -/

private lemma stairs (p : (ℝ → ℝ) → Prop) (const : ∀ a, p (fun _ => a))
    (step : ∀ s, p s → ∀ a b : ℝ, 0 ≤ a → p (s + a • jump b))
    (F : Finset ℝ) :
    ∃ s, p s ∧ ∀ x ∈ F, s x = x := by
  have aux (G : Finset ℝ) (a : ℝ) (ha : ∀ x ∈ G, a < x) :
      ∃ s, p s ∧ (∀ x ∈ G, s x = x) ∧ ∀ x ≤ a, s x = a := by
    induction G using Finset.induction_on_min generalizing a with
    | empty =>
      exact ⟨_,const a,by simp,fun _ _ => rfl⟩
    | insert b G h ih =>
      obtain ⟨s,v,g,e⟩ := ih b h
      have hab := ha b (Finset.mem_insert_self ..)
      refine ⟨_,step s v (b-a) b (sub_nonneg.mpr hab.le),?_,?_⟩
      · intro x hx
        rw [Pi.add_apply,Pi.smul_apply]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [e _ le_rfl,jump,ite_eq_right (lt_irrefl _),smul_zero,add_zero]
        · rw [g x hx,jump,ite_eq_right (h x hx).not_gt,smul_zero,add_zero]
      · intro x hx
        rw [Pi.add_apply,Pi.smul_apply,e x (hx.trans hab.le),jump,ite_eq_left (hx.trans_lt hab),
          smul_eq_mul]
        ring
  obtain ⟨m,h⟩ := F.finite_toSet.bddBelow
  obtain ⟨_,v,g,_⟩ := aux F (m-1) fun _ hx => (sub_one_lt m).trans_le (h hx)
  exact ⟨_,v,g⟩

section

variable (t : Timer I) (k : Kit C) (g : Gap H)

lemma curb_constant (f : L → Mor P.obj Q.obj) {s : ℝ}
    (hp : ∀ i, P.time i = s) (hq : ∀ i, Q.time i = s) :
    Curb t k g P Q f := by
  refine ⟨|s| * (1 + log (Nat.card L)),?_⟩
  intro b law wire w _ _ small x y hx hy z win
  have u := Offer.rate_bound ((job w P Q f).legal hx) hy (small.prod (small_words ..)) win
  obtain ⟨u₁,u₂,h1,h2,rfl⟩ := hx
  change u₁.bill + u₂.bill ≤ _
  rw [h1.bill_eq hp,h2.bill_eq hq,← mul_add]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left u (abs_nonneg _)

variable {t k g}
variable {s r : ℝ → ℝ} {a : ℝ} {f : L → Mor P.obj Q.obj}

lemma Curb.plus
    (hs : Curb t k g (P.mapTime s) (Q.mapTime s) f)
    (hr : Curb t k g (P.mapTime r) (Q.mapTime r) f) (ha : 0 ≤ a) :
    Curb t k g (P.mapTime (s + a • r)) (Q.mapTime (s + a • r)) f := by
  unfold Ports.mapTime at *
  rw [Ports.vectors_eq,Ports.vectors_eq] at hs hr ⊢
  obtain ⟨c,hs⟩ := hs
  obtain ⟨d,hr⟩ := hr
  refine ⟨c+a*d,?_⟩
  rintro b law wire w routes _ small _ y ⟨x,x',p,q,rfl⟩ hy z win
  obtain ⟨m,e,_,u⟩ := p.meter
  obtain ⟨n,g,_,v⟩ := q.meter
  have F (i : P.pos → ℝ) (j : Q.pos → ℝ) (wage : ℝ)
      (h : Bill w (P.retime i) (Q.retime j) f wage) : m i + n j ≤ wage := by
    refine h small (parcel_permits (w := w) (P := P.retime i) (Q := Q.retime j) f (u i) (v j)) hy
      (z := z - (x.bill+x'.bill+y.bill) + (m i+n j+y.bill)) ⟨win.balance,?_⟩
    erw [add_sub_cancel_right]
    exact win.pos
  have S := F (s ∘ P.time) (s ∘ Q.time) _ (hs b law wire routes)
  have R := F (r ∘ P.time) (r ∘ Q.time) _ (hr b law wire routes)
  change x.bill + x'.bill ≤ _
  rw [← e, ← g]
  change m (s ∘ P.time + a • (r ∘ P.time)) + n (s ∘ Q.time + a • (r ∘ Q.time)) ≤ _
  rw [map_add,map_add,map_smul,map_smul,add_add_add_comm,← smul_add]
  exact add_le_add S (mul_le_mul_of_nonneg_left R ha)

lemma curb (t : Timer I) (k : Kit C) (g : Gap H)
    (hf : ∀ l, Runs P Q (f l)) : Curb t k g P Q f := by
  obtain ⟨s,h,g⟩ := stairs
    (fun s => Curb t k g (P.mapTime s) (Q.mapTime s) f)
    (fun a => curb_constant t k g (P := P.mapTime fun _ => a)
      (Q := Q.mapTime fun _ => a) f (P.mapTime_time _) (Q.mapTime_time _))
    (fun _ hs _ b ha => hs.plus (curb_jump t k g hf b) ha)
    (Finset.univ.image P.time ∪ Finset.univ.image Q.time)
  have p : (fun i => s (P.time i)) = P.time := funext fun i => g _ (by simp)
  have q : (fun i => s (Q.time i)) = Q.time := funext fun i => g _ (by simp)
  unfold Ports.mapTime at h
  rw [Ports.vectors_eq,Ports.vectors_eq,p,q] at h
  exact h

end

end Caps

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
