module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Line
public import OAI.NumberTheory.HeckeWeil.Flats.FeedbackSpec

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable (c : Scale)

/-- High bits at start. -/
@[oom_hint] def hi := 20 * c.dp

/-- Block index bits. -/
@[oom_hint] def block := ⌜2000⌝ * c.dp

/-- Low bits. -/
@[oom_hint] def lo := c.dH - hi c - block c

/-- Low lane. -/
@[oom_inline] abbrev Stripe := Vec (lo c)

/-- Index within block. -/
@[oom_inline] abbrev Block := Vec (block c)

/-- Initial row lane. -/
@[oom_inline] abbrev First := Lane (hi c) (lo c)

/-- Letter width in bits. -/
@[oom_hint] def L := 2 ^ block c

@[oom_hint] lemma card_vector (n) : Nat.card (Vec n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_vec]

namespace Seed

/-- Linear split of prepared lane. -/
def split : c.Lane ≃+ First c × Block c :=
  let e : Fin c.dH ≃ (Fin (hi c) ⊕ Fin (lo c)) ⊕ Fin (block c) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; oom)
  { toEquiv := (Equiv.arrowCongr e (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow ..).trans
        ((Equiv.sumArrowEquivProdArrow ..).prodCongr (Equiv.refl _)))
    map_add' := fun _ _ => rfl }

/-- High bits encode slice. -/
def slice : Vec (hi c) ≃ c.Slice := Fintype.equivOfCardEq (by oom)

/-- Index chunk bits by low lane and index within block. -/
def grid : Stripe c × Block c ≃ Fin c.q := Fintype.equivOfCardEq (by oom)

/-- Choice of lane decoding we will give for `Feedback`. -/
def unlane : c.Unlane :=
  (split c).toEquiv.trans ((Equiv.prodAssoc ..).trans ((slice c).prodCongr (grid c)))

/-- Basic letter encoding. -/
def basic : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [Block, L])

/-- Zero-preserving letter encoding. -/
def blockEquiv : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  (basic c).trans (Equiv.swap ((basic c) (fun _ => false)) ⟨0, by positivity⟩)

lemma zero : ((blockEquiv c) (fun _ => false)).val = 0 := by simp [blockEquiv]

/-- Decode a letter. -/
def bit (x : ℕ) : Block c → Bool :=
  if h : x < 2 ^ L c then (blockEquiv c).symm ⟨x, h⟩ else fun _ => false

lemma bit_ok {x} (hx : x < 2 ^ L c) : (blockEquiv c (bit c x)).val = x := by simp [bit, hx]

lemma bit_put (v) : bit c (blockEquiv c v).val = v := by simp [bit]

lemma bit_zero : bit c 0 = fun _ => false := (zero c ▸ bit_put c _)

end Seed

/-- Exterior letter (given chunk and low index). -/
def air {c : Scale} (x : c.Exterior) (a : c.Outer) (s : Stripe c) : ℕ :=
  (Seed.blockEquiv c (fun b => x a (Seed.grid c (s, b)))).val

namespace Seed

variable {c : Scale} (g : c.Prepared)

open scoped Classical
open Scale (Dir)

/-- Initial line assignment via prepared chunk assignment. -/
def lines : Lines c.Outer (Fin g.n) Unit (hi c) (lo c) :=
  fun v h _ => Function.extend g.pin (fun a => some (a, 0)) (fun _ => none) (v, slice c h)

lemma thin : (lines g).Thin := by
  have identify {z a t} (e : (lines g).spot z = some (a, t)) :
      z = (((g.pin a).1, (slice c).symm (g.pin a).2, t), ()) := by
    rcases z with ⟨⟨v, h, s⟩, _⟩
    dsimp only [Lines.spot, lines, Function.extend] at e
    split at e
    next h' =>
      simp only [Option.map_some, zero_add, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [h'.choose_spec]
    next => contradiction
  rintro z z' ⟨a, t⟩ e e'
  exact (identify e).trans (identify e').symm

/-- Reading letter bit gives corresponding prepared input bit. -/
lemma input (x) (z : Fin g.n × First c) (b) :
    bit c ((lines g).ext (air x) z ()) b =
      g.input (unlane c) x z.1 ((split c).symm (z.2, b)) := by
  simp only [Lines.ext, Lines.spot, lines, Scale.Prepared.input, unlane,
    Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    AddEquiv.apply_symm_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map]
  unfold Function.extend
  split
  · simp [air, bit_put]
  · exact congrFun (bit_zero c) b

end OAI.NumberTheory.HeckeWeil.Flats.Press.Seed
