module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Represents
public import OAI.NumberTheory.EllipticRank.Inv.Price.Risk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

/-- Reference split instruction: input b, output kernel k and image i. -/
structure Op (P : Palette) where
  K : Shape P.g
  I : Shape P.g
  b : Bundle P.W (K.prod I)
  k : Bundle P.W K
  i : Bundle P.W I

variable {ι : Type} [Fintype ι]

namespace Op

abbrev shape (p : P.Op) := p.K.prod p.I
abbrev result (p : P.Op) := p.k.prod p.i

/-- Instruction for a reset (or identity): empty image. -/
@[implicit_reducible] def stub {K} (a b : Bundle P.W K) : P.Op :=
  ⟨_,_,a.stub,b,.nil _⟩

/-- Batch as one instruction. -/
@[implicit_reducible] def pi (p : ι → P.Op) : P.Op :=
  ⟨_,_,.fuse (fun j => (p j).b),.pi (fun j => (p j).k),.pi (fun j => (p j).i)⟩

variable (p : ι → P.Op)

theorem pi_vol : (pi p).shape.vol = ∑ j, (p j).shape.vol := by
  simp [shape,pi,Shape.vol_prod,Shape.vol_pi,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

theorem pi_input : (pi p).b.l.bag = ∑ j, (p j).b.l.bag :=
  SlotList.bag_pi _

theorem pi_result : (pi p).result.l.bag = ∑ j, (p j).result.l.bag := by
  simp only [result,pi,slot_simp,Finset.sum_add_distrib]

variable {μ : P.Mask}

/-- Effect on cargo. -/
def Action (μ : P.Mask) (q : P.Op) (a b : P.Cargo) : Prop :=
  μ.Represents q.b a ∧ μ.Represents q.result b

theorem action_stub {K} {a b : Bundle P.W K} {m n}
    (ha : μ.Represents a m) (hb : μ.Represents b n) : Action μ (stub a b) m n := by
  refine ⟨ha,?_⟩
  simp only [Mask.Represents,result,stub,slot_simp,add_zero]
  exact hb

theorem action_pi {a b : ι → P.Cargo} (h : ∀ j, Action μ (p j) (a j) (b j)) :
    Action μ (pi p) (∑ j, a j) (∑ j, b j) := by
  simp only [Action,Mask.Represents,map_sum]
  rw [pi_result,pi_input]
  exact ⟨Finset.sum_congr rfl (fun j _ => (h j).1),Finset.sum_congr rfl (fun j _ => (h j).2)⟩

end Op

namespace Seal
variable {s : Seal W B} {x y : State W}

/-- Net risk bound for one instruction: charge f plus slack.
Subtract twice projection price in a possibly different ready state. -/
def Priced (s : Seal W B) (p : P.Op) (f : ℝ) : Prop :=
  ∀ ⦃x z : State W⦄, s.Near x → Ready B.toCabinet s.mask z ((P.s.T : ℝ)^300) →
    x.w.risk p.b p.k p.i - 2 * z.w.q.proj p.b ≤
      f + p.shape.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^300

/-- Like `Priced`, for a fused instruction (both states Near; frame constraints). -/
def Covered (s : Seal W B) (p : P.Op) (f : ℝ) : Prop :=
  s.Frame p.b → s.Frame p.result →
  ∀ {x y}, s.Near x → s.Near y →
    x.w.risk p.b p.k p.i - 2 * y.w.q.proj p.b ≤
      f + p.shape.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^200

theorem Near.proj_lower (n : s.Near x) (p : ι → P.Op) (e : s.Frame (Op.pi p).b)
    (f : ι → ℝ)
    (price : ∀ j z, Ready B.toCabinet s.mask z ((P.s.T : ℝ)^300) →
      f j ≤ (z : State W).w.q.proj (p j).b) :
    ∑ j, f j ≤ x.w.q.proj (Op.pi p).b := by
  have same := Bundle.proj_fuse (P := Clock.dry) (fun j => (p j).b) 1
  exact le_trans (n.peel (fun j => (p j).b.proj 0 1) (e.rich n)
    (e.size.trans (by pay)) f (fun j z b => price j z (s.tower.below b)))
    (x.sound.cold_same same.symm).le

/-- Fuse priced pieces. Risk subadditive; need lower bound on joint projection
price in second state. Peel there: enough to bound component prices separately
over a larger envelope, still ready. -/
theorem fusion (p : ι → P.Op) (f : ι → ℝ)
    (card : Fintype.card ι ≤ P.s.T^50)
    (price : ∀ j, s.Priced (p j) (f j)) :
    s.Covered (Op.pi p) (∑ j, f j) := by
  intro b r x y n m
  have has := ((b.rich n).prod (r.rich n)).has
    (by rw [SlotList.size_prod]; pay [b.size,r.size])
  have h : x.w.risk (Op.pi p).b (Op.pi p).k (Op.pi p).i ≤
      ∑ j, x.w.risk (p j).b (p j).k (p j).i :=
    x.sound.risk_pi (fun j => (p j).b) (fun j => (p j).k) (fun j => (p j).i) has

  have g := m.proj_lower p b (fun j =>
    (x.w.risk (p j).b (p j).k (p j).i - f j -
      (p j).shape.vol / (P.s.G : ℝ)^58 - 1 / (P.s.T : ℝ)^300) / 2)
    (fun j _ hz => by pay [price j n hz])
  simp only [div_eq_mul_inv] at g
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Op.pi_vol,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at g
  pay [h,g,card]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
