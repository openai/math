module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Reel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot

namespace Playhouse

lemma cart_earn (z : Playhouse) (c a) :
    (z.cart c a).earn = hcard Quota * c.x + c.y - c.s.mu := by
  have e : hcard z.Pod = hcard Quota := by
    have p := z.pad; pstd with p; simp [p]
  rw [Advert.earn,← e,cart_y,cart_s]
  congr 2; pstd; simp

end Playhouse
namespace Run
variable (z : Run)

/-- Gather input spools. -/
abbrev row : z.Via z.Sock (Knobs.pi fun _ : Quota => z.String) :=
  Knobs.tuple (fun i => z.spool (z.stepIn (z.seat i)))

local instance : z.feed.knobs.Coherent :=
  FQ.Input.instCoherentKnobs z.feed

local instance : z.feed.knobs.Ar Quota := ⟨inferInstance⟩

local instance : (⊤ : Obs z.G).q.Small Quota := inferInstanceAs (z.G.Small Quota)

lemma row_col (i : Quota) :
    (Knobs.eval (fun _ : Quota => z.String) i).comp z.row =
      z.spool (z.stepIn (z.seat i)) :=
  Knobs.Coherent.eval_tuple (by legal) (by legal)

variable [PrismAPI] [z.toPlayhouse.OffBook] [z.Starry]
variable (sale : z.NilSale) {c : Quote} {f : z.cfg.Cart}
include sale

omit [z.Starry] in
lemma cart_print (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    (z.cart c f).Print (z.cartKey c f) :=
  (z.cart_keeps sale z.v hc hf).stamp

lemma tapped_cart (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    z.Tapped (z.cable (z.cartKey c f)) z.wheel := by
  intro a
  rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · right
    refine ⟨(Knobs.eval (fun _ : Quota => z.String) (z.ticketNo j)).comp (Knobs.fst ..),?_⟩
    refine ((z.row_col (z.ticketNo j)).trans (by rw [Playhouse.seat_ticket])).symm.trans ?_
    standardize; rfl
  by_cases h : j = 0
  · subst j; right; exact ⟨Knobs.snd ..,by standardize; rfl⟩
  · left; exact z.spool_void (z.cart_fit hc hf) (z.cart_print sale hc hf) (Advert.width_empty _ h)

lemma cartzone_le (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    z.cartzone c f ≤ (Zone.pi fun _ : Quota => z.axis c.x).prod (z.axis c.y) := by
  have u := z.sheath (z.cart_fit hc hf) (z.cart_print sale hc hf)
  refine Zone.image_le_iff.mpr fun _ h => ?_
  rw [wheel,HX.act_pair,Zone.mem_prod,Pin.fst_pair,Pin.snd_pair,Zone.mem_pi]
  constructor
  · intro i
    have l := u (z.stepIn (z.seat i))
    rw [Advert.width_in, Playhouse.cart_x] at l
    rw [Pin.eval_act_tuple]
    exact l (Zone.act_mem_image _ h)
  · have r := u z.there
    rw [Advert.width_there, Playhouse.cart_y] at r
    exact r (Zone.act_mem_image _ h)

lemma cartzone_dim (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    z.base.unit * (z.G.res (hcard Quota) * z.G.res c.x + z.G.res c.y - z.G.res c.s.mu) ≤
      (z.cartzone c f).dim := by
  have q := z.cart_keeps sale z.v hc hf
  rw [Playhouse.cart_earn] at q
  obtain ⟨x,y⟩ := hc.wide rfl
  have n : z.G.Mod (hcard Quota) := Scale.Small.mod
  have a := z.size_mod (z.width_size z.v x.1)
  have b := z.size_mod (z.width_size z.v y.1)
  have m := z.size_mod (z.width_size z.v hc.live.mu)
  rw [cartzone,(z.tapped_cart sale hc hf).dim,←Scale.res_mul n a,←Scale.res_add (n.mul a) b,
    ←Scale.res_sub ((n.mul a).add b) m]
  exact z.le_dim_cable q (((n.mul a).add b).sub m)

omit [z.Starry] in
lemma cartzone_price (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    z.base.height (z.cartzone c f) ≤ z.G.res (z.cfg.cashBound c) * z.base.unit := by
  have m : z.G.Mod (z.cfg.cashBound c) := by
    unfold Params.cashBound
    trop only [z.v.range,z.facts,hc.wide rfl,hc.live]
  rw [mul_comm]
  have : z.base.G.Light z.base.primes := z.cfg.g_small
  exact (z.base.Q.ht_isWeight.image_le ..).trans (z.fee_cable (z.cart_keeps sale z.v hc hf) m)

end Run

end OAI.NumberTheory.EllipticRank.Casting
