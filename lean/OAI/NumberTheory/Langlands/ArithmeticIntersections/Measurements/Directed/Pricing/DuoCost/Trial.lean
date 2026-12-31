module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairStable

/-!
# Palms and stable pair tests

Regard two palm strategies as a two-party test. The exact conditions
on tests are captured by stable bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace DuoCost

open scoped NNReal

variable {I : Type} {t : Timer I}

private lemma size_div {r s e f : I → ℝ} (h : Size t r e) (k : Size t s f) :
    Size t (fun i => r i / s i) (e-f) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨_,div_pos ha hb,(h.div k hb.ne').congr fun i => ?_⟩
  dsimp only [Pi.div_apply]
  rw [mul_div_mul_comm,← exp_sub]
  simp only [Pi.sub_apply, neg_sub_neg,neg_sub]

private lemma size_zero {r : I → ℝ} :
    Size t r 0 ↔ ∃ a b, 0 < a ∧ ∀ᶠ i in t.fl, r i ∈ Set.Icc a b := by
  simp [size_iff]

private lemma size_natural {r : I → ℝ} (h : ∀ᶠ i in t.fl, 0 < r i) :
    Size t r (fun i => log (r i)) :=
  size_iff_log.mpr ⟨0,h.mono fun _ p => ⟨p,by simp⟩⟩

private lemma rate_size {r e : I → ℝ} (h : Size t r e) {a} :
    Rate t (fun i => log (r i)) a ↔ Rate t e a := by
  constructor
  · intro p
    simpa using p.sub h.rate
  · intro p
    simpa using h.rate.add p

variable {C : Ac.{0}} [Tensor C]
variable {L : Label I} {A B : I → C} {k : Kit C}

abbrev Trial (A B : I → C) :=
  ∀ i, PairTest (A i) (B i)

abbrev trial (p : Palm .send L A) (q : Palm .take L B)
    (fin : ∀ i, Fintype (L i)) : Trial A B :=
  fun i => {
    X := p.src.obj i
    Y := q.src.obj i
    U := p.tgt.obj i
    V := q.tgt.obj i
    L := L i
    finite := fin i
    enter := p.run i
    exit := fun l => (tBraid ..).hom ≫ₐ q.run i l }

abbrev Balanced (p : Palm .send L A) (q : Palm .take L B) :=
  p.src.energy + q.src.energy = p.tgt.energy + q.tgt.energy

open PairTest

lemma trial_stable {p : Palm .send L A} {q : Palm .take L B}
    (fin : ∀ i, Fintype (L i)) {ε} (s : Small t L ε)
    (a : p.Valid t k) (b : q.Valid t k) (bal : Balanced p q) :
    StableBound t k (trial p q fin) q.rate ε where
  stable_X := a.src.stable
  stable_Y := b.src.stable
  stable_U := a.tgt.stable
  stable_V := b.tgt.stable
  good := by
    filter_upwards [a.src.stable.good,b.src.stable.good,a.tgt.stable.good,b.tgt.stable.good,
      Size.pos a.src.sized,Size.pos b.src.sized,Size.pos a.tgt.sized,Size.pos b.tgt.sized,
      a.free,b.free] with i x y u v px py pu pv e f
    exact ⟨x,y,u,v,px,py,pu,pv,e,fun l => (k.free_braid ..).1.seq (f l)⟩
  ratio := by
    have v := size_div (Size.mul a.tgt.sized b.tgt.sized) (Size.mul a.src.sized b.src.sized)
    rw [bal, sub_self] at v
    exact size_zero.mp v
  rate :=
    (rate_size (size_div b.tgt.sized b.src.sized)).mpr b.rate
  slack η he := by
    filter_upwards [ExpBound.plain s.bound he] with i h
    rw [← Nat.card_eq_fintype_card,mul_comm]
    exact h

lemma trial_rep {T : Trial A B} {β ε : ℝ} (e : 0 ≤ ε)
    (h : StableBound t k T β ε) :
    ∃ L, Small t L ε ∧ ∃ (p : Palm .send L A) (q : Palm .take L B),
      p.Valid t k ∧ q.Valid t k ∧ Balanced p q ∧ q.rate = β ∧ ∃ fin, T = trial p q fin := by
  let L : Label I := ⟨fun i => (T i).L, fun _ => inferInstance⟩
  let x i := log (k.rank (T i).X)
  let y i := log (k.rank (T i).Y)
  let v i := log (k.rank (T i).V)
  let u := x + y - v
  let p : Palm .send L A :=
    ⟨⟨fun i => (T i).X,x⟩, ⟨fun i => (T i).U,u⟩, -β, fun i => (T i).enter⟩
  let q : Palm .take L B :=
    ⟨⟨fun i => (T i).Y,y⟩, ⟨fun i => (T i).V,v⟩, β,
      fun i l => (tBraid ..).inv ≫ₐ (T i).exit l⟩
  have X : Size t (fun i => k.rank (T i).X) x :=
    size_natural (h.good.mono fun _ g => g.pos_X)
  have Y : Size t (fun i => k.rank (T i).Y) y :=
    size_natural (h.good.mono fun _ g => g.pos_Y)
  have V : Size t (fun i => k.rank (T i).V) v :=
    size_natural (h.good.mono fun _ g => g.pos_V)
  have U : Size t (fun i => k.rank (T i).U) u := by
    have r := size_div ((size_zero.mpr h.ratio).mul (X.mul Y)) V
    rw [zero_add] at r
    apply r.congr
    filter_upwards [h.good] with i g
    have nz := (mul_pos g.pos_X g.pos_Y).ne'
    dsimp only [ratio,target,source]
    rw [div_mul_cancel₀ _ nz,mul_div_cancel_right₀ _ g.pos_V.ne']
  have r := (rate_size (size_div V Y)).mp h.rate
  refine ⟨L,?_,p,q,
    ⟨⟨X,h.stable_X⟩, ⟨U,h.stable_U⟩, ?_, h.good.mono fun _ g => g.enter⟩,
    ⟨⟨Y,h.stable_Y⟩, ⟨V,h.stable_V⟩, r,
      h.good.mono fun _ g l => (k.free_braid ..).2.seq (g.exit l)⟩,
    (sub_add_cancel _ _).symm, rfl, (fun i => (T i).finite), ?_⟩
  · refine ⟨⟨.of_forall fun _ => Nat.cast_nonneg _, ?_⟩, e⟩
    intro b hb
    filter_upwards [h.slack b hb] with i hi
    rw [← Nat.card_eq_fintype_card,mul_comm] at hi
    rw [Pi.zero_apply, zero_add]
    exact hi
  · change Rate t (x+y-v-x) (-β)
    rw [show x+y-v-x = -(v-y) by abel]
    exact r.neg
  · funext i
    simp only [trial,p,q, IsoA.hom_inv_seq]
    rfl

end DuoCost

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
