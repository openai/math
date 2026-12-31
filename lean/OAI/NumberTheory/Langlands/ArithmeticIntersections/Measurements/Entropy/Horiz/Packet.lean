module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Leaf

/-!
# Ridge law for literal packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Horiz

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem]

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

variable {V : Venue} {T : Teller V}

lemma actual {r : Leaf} {Y} (h : r.Has T Y) {δ : ℝ} (hd : 0 < δ) :
    ∃ x : Packet V T.P T.rigid r,
      (x.report T.h).entropy = Y.entropy ∧
      (x.report T.h).height * r.C.arch ≤ Y.height * r.C.arch + δ := by
  obtain ⟨x,k⟩ := T.buy h.1 (h.2.trans_lt (lt_add_of_pos_right _ hd))
  refine ⟨⟨x.u,x.n,x.n*(Y.entropy*r.C.arch),x.pos,x.legal,x.ready.resp,x.ready.back,
    x.lane,x.joint,fun ρ e i => (Leaf.marks ..).mp (x.marks ρ e i)⟩,?_⟩
  simp only [Packet.report]
  have p := x.pos
  have q := r.C.arch_pos
  constructor
  · field_simp
  · rw [← div_div, div_mul_cancel₀ _ q.ne']
    exact k.le


def part {r : Request} (R : ℝ) (i : r.idx) (y : Ridge.Report) :=
  (y.height + R * (r.bin i).A * (r.K - y.entropy)) * (r.bin i).c.arch


omit [VerticalSystem] in
lemma tolerance (J : Type*) [Fintype J] {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, (∑ _ : J, (δ : ℝ)) ≤ ε := by
  refine ⟨ε / (Fintype.card J + 1),by positivity,?_⟩
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  linarith

omit [VerticalSystem] in
lemma charge_le {r : Request} [Fintype r.idx]
    {R ε δ : ℝ} (h : (∑ _ : r.idx, δ) ≤ ε)
    {X Y : r.idx → Ridge.Report}
    (le : ∀ i, part R i (X i) ≤ part R i (Y i) + δ) :
    r.charge R X ≤ r.charge R Y + ε := by
  unfold Request.charge
  rw [add_right_comm _ _ ε]
  apply add_le_add _ le_rfl
  simp only [finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_sum (fun i _ => le i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl h
lemma purchase {r : Request} {C : Prices} {S : Album C r.P}
    (hs : ∀ o, (S o).pack = T.pack r.P o)
    {Y : r.idx → Ridge.Report} (hy : r.Has S Y)
    (R : ℝ) {ε} (he : 0 < ε) :
    ∃ x : Suite V T.P T.rigid r, r.charge R (showings x T.h) ≤ r.charge R Y + ε := by
  let := Fintype.ofFinite r.idx
  obtain ⟨δ,p,h⟩ := tolerance r.idx he
  simp only [Request.Has,hs] at hy
  choose x e k using fun i => actual (r := task r i) (hy i (r.bin i).c.lt) p
  refine ⟨x, charge_le h ?_⟩
  intro i
  rw [part,showings,e,part,add_mul,add_mul,add_right_comm _ _ δ]
  exact add_le_add (k i) le_rfl

namespace Sweep

lemma Strong.goes {w : Sweep} {F : Forecast} {C b}
    (k : w.Strong F C b) (supply : Supply C)
    (hp : w.P.F ∈ V.fields) (acc : T.Access w.P) :
    ∃ x : ∀ j, Suite V T.P T.rigid (w.req b j),
      w.total b (fun j => showings (x j) T.h) < w.J * w.target F := by
  obtain ⟨S,hS⟩ := supply V T w.P hp acc
  obtain ⟨Y,g,t⟩ := k S
  obtain ⟨δ,p,a⟩ := tolerance (Fin w.J) (half_pos (sub_pos.mpr t))
  have pa j : 0 < (w.α j)^2 := pow_pos (alpha_pos ..) _
  choose x le using fun j =>
    purchase (r := w.req b j) hS (g j) w.E.card (div_pos p (pa j))
  refine ⟨x, lt_of_le_of_lt ?_ (lt_sub_iff_add_lt'.mp
    (lt_of_le_of_lt a (half_lt_self (sub_pos.mpr t))))⟩
  rw [total,total,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  convert! mul_le_mul_of_nonneg_left (le j) (pa j).le using 1
  rw [mul_add, mul_div_cancel₀ _ (pa j).ne']

end Sweep


end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
