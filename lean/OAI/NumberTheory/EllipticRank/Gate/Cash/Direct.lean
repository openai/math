module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Company

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck Test)
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv

variable {t : Script} {r : Shard}

section
variable {W W' : Type*} {α : W → Type} {β : W' → Type} {K : Gems.Clock}
variable {I Ω : Type} [Fintype I] {l l' : I → W}
variable (p : Db α K)

abbrev siteCtx (l : I → W) (e : Ω ≃ ∀ i, α (l i)) : Ctx α where
  I := I
  slot := l
  Ω := Ω
  symbols := e

lemma site_eq {e : Ω ≃ ∀ i, α (l i)} {e' : Ω ≃ ∀ i, α (l' i)}
    (h : ∀ i, l i = l' i)
    (k : ∀ i x, cast (congrArg α (h i)) (e x i) = e' x i)
    (v s u) :
    p ⟨siteCtx l e, v, s, u⟩ = p ⟨siteCtx l' e', v, s, u⟩ := by
  cases funext h
  cases show e = e' from Equiv.ext (fun x => funext fun i => k i x)
  rfl

lemma site_prod (m : Rename β α) (c d : Ctx β) (v s u) :
    p ⟨(m.ctx c).prod (m.ctx d), v, s, u⟩ =
      p ⟨m.ctx (c.prod d), v, s, u⟩ :=
  site_eq p (l := ((m.ctx c).prod (m.ctx d)).slot)
    (l' := (m.ctx (c.prod d)).slot) (by intro i; cases i <;> rfl)
    (by intro i x; cases i <;> rfl) v s u

end

namespace Cast
variable (x : Cast t r)

abbrev raw (c : Ctx (t.cat r).Sym) :=
  (Deck.mk (x.cues c) 0 (x.messages c))

lemma raw_single (s) : x.raw (.single _ s) = (x.packet s).deck := by
  refine Deck.reindex _ _ (.refl _)
    { toFun := fun w => w ()
      invFun := fun v _ => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma raw_prod (c d : Ctx (t.cat r).Sym) :
    x.raw (c.prod d) = (x.raw c).prod (x.raw d) := by
  rw [raw,raw,raw,Deck.prod_mk]
  let e : (x.cues (c.prod d)).Ω ≃ (x.cues c).Ω × (x.cues d).Ω :=
    Equiv.sumPiEquivProdPi
      (fun i => ((x.packet ((c.prod d).slot i)).desk.1))
  refine Deck.reindex _ _ (.refl _) e ?_ ?_ ?_ (fun _ => rfl)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> intro <;> rfl
  · intro i; cases i <;> rfl

lemma physical_ent (c : Ctx (t.cat r).Sym) {A : Type} (f : c.Ω → A) :
    x.physical.ent c f = ((x.raw c).push f).ent / t.E r := by
  rw [raw,Deck.push_mk,Deck.ent_mk]
  simp only [Db.ent,physical,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have e := Kit.cold_scale (x.cues c) 0 (Test.exact 1 (f ∘ x.messages c)) t.n_pos.le
  calc
    _ = (t.n : ℝ) * (x.cues c).ent (f ∘ x.messages c) / t.Z r :=
      congrArg (· / t.Z r) e
    _ = _ := by
      rw [Stage.Z]
      field_simp [t.n_pos.ne']

lemma physical_rate (s) : x.physical.rate s = x.rate s := by
  rw [Db.rate,physical_ent,raw_single]
  rw [Deck.push_id, Flow.Packet.ent_deck]

end Cast

namespace Script.Play
variable (q : Play t r) (j : t.J)

abbrev role (t : Script) (j : t.J) (r : Shard) : Ctx (t.cat r).Sym :=
  .single _ (.key (.win j))

abbrev fog := (q.cast.award j).noise.ctx

lemma role_raw : q.cast.raw (role t j r) = (q.win j).pile :=
  q.cast.raw_single _

lemma fog_raw : q.cast.raw (q.fog j) = (q.m.bill j).haze := by
  rw [Bill.haze_stack]
  rfl

lemma ray_price (i) :
    q.cast.physical.ent ((role t j r).prod (q.fog j))
      (fun z u => (q.cast.award j).test i (z.1 u,z.2 u))
      = (q.m.bill j).receipt.ask i (q.win j) := by
  rw [Cast.physical_ent,Cast.raw_prod,role_raw,fog_raw,Receipt.ask,← Bill.eat_deck]
  rfl

lemma role_small : (role t j r).size ≤ t.I.M ^ 5 := by
  change Fintype.card Unit ≤ _
  rw [Fintype.card_unit]
  gpay t

lemma fog_small : ((role t j r).prod (q.fog j)).size ≤ t.I.M ^ 5 := by
  change Fintype.card (Unit ⊕ (t.demand j).noise.I) ≤ _
  rw [Fintype.card_sum,Fintype.card_unit]
  change 1 + (t.demand j).noise.size ≤ _
  gpay t [(t.demand j).noise_le]

variable (p : t.Price r)
variable (h : ∀ (w : Query (t.cat r).Sym t.clock), w.c.size ≤ t.I.M ^ 5 →
  (∀ i, t.plain r (w.c.slot i)) → p ((t.cat r).offer.query w) = q.cast.physical w)

include h

lemma role_rate : p.rkey (.seed (.win j)) = (q.win j).e :=
  (h ⟨role t j r, none, 0, .exact 1 id⟩ (role_small j) (fun _ => trivial)).trans
    (q.cast.physical_rate (.key (.win j)))

lemma ask :
    (q.cast.award j).ask (t.cat r).offer p (.single (t.cat r).tokens (.seed (.win j))) =
      (q.m.bill j).receipt.toll (q.win j) := by
  refine Finset.expect_congr rfl (fun i _ => ?_)
  let c := (role t j r).prod (q.fog j)
  let f := fun (z : c.Ω) u => (q.cast.award j).test i (z.1 u,z.2 u)
  have plain (k) : t.plain r (c.slot k) := by cases k <;> trivial
  exact (site_prod p (t.cat r).offer (role t j r) (q.fog j)
    none 0 (.exact 1 f)).trans <|
    (h ⟨c, none, 0, .exact 1 f⟩ (q.fog_small j) plain).trans (q.ray_price j i)

/-- If agreement on plain queries, also have winner bounds. -/
lemma direct : q.cast.Direct p where
  plain := h
  winner j := by
    rw [q.ask j p h,q.role_rate j p h]
    apply (q.near j).trans
    exact add_le_add ((q.m.bill j).receipt.merit_le_score _) (by gpay t)
