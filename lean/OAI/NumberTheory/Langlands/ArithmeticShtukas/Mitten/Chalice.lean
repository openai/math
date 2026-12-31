module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Glove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Coffer
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal

/-!
# Authorizing vouchers through an era
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {σ : Type} {O : Pillar.Orchard σ}

def Small (U : UFrame I) (w m e loss : I → ℝ) : Prop :=
  Tendsto (fun i => loss i / (w i * m i)) U.f (𝓝 0) ∧
  Tendsto (fun i => loss i / (w i * e i)) U.f (𝓝 0)

section
variable {g : I → Gear} {B : Wire g} {S : Type*} {p : Crate U g S B}
    {a : S → ℝ} {E F : Plate g B}

abbrev tiny (p : Crate U g S B) := Small U (fun i => (p.stall i).width)
  (fun i => (p.stall i).mass) (fun i => (p.stall i).unit)

lemma stable_full (h : p.Full a E) (l : tiny p (fun i => dist (E i) (F i))) :
    p.Full a F := by
  constructor
  · intro n ε he
    filter_upwards [h.pays n _ (half_pos he), l.1.eventually_le_const (half_pos he)] with i hi li
    intro x hx
    have sp := mul_pos (p.stall i).width_pos (p.stall i).mass_pos
    have g : gap (F i) (E i) ≤ dist (F i) (E i) := gap_le_rdist (F i) (E i)
    rw [dist_comm] at g
    exact (gap_triangle _ _ _).trans ((add_le_add (g.trans ((div_le_iff₀ sp).mp li)) (hi x hx)).trans
      (by rw [← add_mul,add_halves]))
  · intro G gh
    refine (h.spans G gh).trans ?_
    exact squeeze_zero (fun i => div_nonneg (gap_nonneg ..) (p.cash_pos i).le)
      (fun i => div_le_div_of_nonneg_right (gap_le_rdist ..) (p.cash_pos i).le) l.2
end

section
variable {g : I → Gear} {L : Shelves g} {B : Wire g}
    {p : Register U g O.S B} {r : ℝ} {a : O.Fee}
    {t : ∀ i, Gift (g i) (p.amb i)}

lemma authorized (h : p.Fiscal r) (full : p.crate.Full a (fun i => (t i).clip))
    (room : p.crate.Room a) (y)
    {b : ∀ i, Bond (g i) (p.amb i)}
    (cov : ∀ i, Reserves (L i) (t i) (b i))
    (l : tiny p.crate (fun i => (b i).loss (t i))) :
    p.Authorized O L y a (fun i => (t i).sp.post (p.send i)) := by
  let F : Wire g := fun i => (b i).E
  let q := p.wr F
  have w : Light U F := .of_forall fun i => (cov i).tenant.rank
  let E : Plate g q.amb := fun i => (b i).trim
  refine ⟨F,q.post E,.of_forall fun i => tenant_jet (p.send i) (cov i).tenant, ?_⟩
  have hf := full.wr w h.special.healthy room
  have fw : q.crate.Full a E := stable_full hf l
  exact ((h.wr w).full_post room fw).clear

end

namespace Coffer
open PIT Supply Emission Lander

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records} {f : Face}
    (b : Coffer r m U f O) (c : Cabinet r O)

abbrev Notes (r : Run g.costumer T) (O : Pillar.Orchard σ) :=
  ∀ i, O.Fee → (w : Sigils) →
    Bond (r.locker i).gear (purchaseWire g (r.actor i).wire w)

abbrev due (n : Notes r O) (a : O.Fee) (β : Badges) (m : T.Records) (i : I) :=
  (n i a (aim m i β)).loss (c i a (aim m i β))

structure Backed (n : Notes r O) : Prop where
  reserves (i a w) : Reserves (r.locker i).shelf (c i a w) (n i a w)
  valid : ∀ᶠ t in U.f, ∀ β, b.period.ok t β → ∀ a,
    O.Live (b.period.pigment β) a →
      let p := (b.period.wallet t β).crate
      p.Room a → p.Full a (cut b c a t β) ∧ tiny p (due c n a β m)

variable {b c}

lemma trusted (g : b.period.Good) (s : f.slots.card = 1)
    (flat : ∀ β i, (b.prices β i).width = 1)
    (rk : ∀ i X, (r.locker i).c.rank X = (r.actor i).B.rank X)
    {n} (h : b.Backed c n) :
    b.Trusted c where
  flat := flat
  single := s
  good := g
  rank i a w := (rk i _).symm.trans (h.reserves i a w).rank
  sal i a w := (h.reserves i a w).sal
  valid := by
    obtain ⟨_,t⟩ := g.trusted
    filter_upwards [t,h.valid] with i ht hv
    intro β ok a l room
    obtain ⟨full,loss⟩ := hv β ok a l room
    refine ⟨?_, full⟩
    exact authorized (t := fun j => c j a (aim m j β))
      (ht.promising ok).fiscal full room _ (fun j => h.reserves j a (aim m j β)) (by exact loss)
end Coffer
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
