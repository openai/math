module
public import OAI.NumberTheory.EllipticRank.Desk.Charge
public import OAI.NumberTheory.EllipticRank.Flux.Predict
public import OAI.NumberTheory.EllipticRank.Rebase.Mesh

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  Performance.padWire Performance.rawWire

local instance : z.H.G.Light z.H.primes := (z.raw .high).g_small
local instance : (z.input .high).G.Light (z.input .high).marks := (z.input .high).marks_light

lemma mesh : MeshLaw z.M.toParams :=
  MeshParameters.law z.ready.watered.rooted.mesh

variable {c : Quote} {f : z.M.Cart}

lemma cash_bound (h : z.M.Client c) :
    z.M.cashBound c ≤ 2 * Slack 580000000 := by
  linarith [z.mesh.slack h, (z.mesh.floor h).2, (z.mesh.target h).2,
    Slack_positive 580000000]

lemma cash_abs (h : z.M.Client c) :
    |z.M.cashBound c| ≤ 2 * Slack 580000000 := by
  rw [abs_of_nonneg]
  · exact z.cash_bound h
  · -- via positivity facts
    unfold Params.cashBound
    trop [h.live,(h.wide rfl).2,z.ready.watered.rooted.mesh.large]

lemma upper_sale (h : z.M.Client c) (hf : z.M.Filled c f) :
    z.H.costCart c f ⊥ ≤ z.H.G.res (z.M.cashBound c) := by
  rw [← mul_one (z.H.G.res _)]
  exact z.ready.sale .high .solo (z.upstairs h) (show z.H.Filled c f from hf)

lemma upper_size (h : z.M.Client c) (hf : z.M.Filled c f) :
    (EjS 1).Mod (z.H.costCart c f ⊥).val := by
  have nn : 0 ≤ z.H.costCart c f ⊥ := z.H.Q.ht_isWeight.nonneg _
  rtrop [z.upper_sale h hf, z.cash_abs h]

abbrev padWire :=
  @Knobs.prod z.H.sigX.toKnobs (Knobs.pi fun _ : Quota => z.H.w) z.H.w

/-- Paint a mask. With the cart selector from `Signed` this will read the high-solo cart cut
for zero. -/
def stencil (a : (z.showing .high).U) : z.pool.Paint z.padWire where
  src := (z.paint a).src
  batch := (z.paint a).batch
  trap := (z.paint a).trap
  out := z.t.out
  lock := (z.paint a).lock
  fine := (z.paint a).fine
  allowed := (z.paint a).allowed

lemma read_stencil (a) :
    (z.stencil a).read z.high = (z.traceMask .high a).image z.t.out := by
  let t := z.traceMask .high a
  have e : t.ker (0 : z.H.sigX.Arr _ (z.showing .high).pairWire) = t := by
    ext; simp
  exact congrArg (·.image z.t.out) e

lemma mask_cost (h : z.M.Client c) (hf : z.M.Filled c f) :
    z.H.costCart c f ⊥ = z.high.ht ((z.stencil (z.t.cart c f)).read z.high) := by
  rw [read_stencil,← z.signed.mask (z.upstairs h) (show z.H.Filled c f from hf)]
  have hb : (z.H.X c.s).hull ⊥ = ⊥ := by
    apply Obj.Sub.zone_injective; simp [Obj.hull]
  rw [Plates.costCart,hb]; rfl

/-- Global prediction on paint from Flux (proved from pool/production data). -/
abbrev oracle := (prediction z.high z.pool).choose

@[internal] def assess {u : Input}
    (p : ★[F := u.f]((B : Gems.Shape F.g) → Dye F B → ℝ))
    (B s : u.Reg) (x : u.Ore s) (t : u.Reg) (f : u.Map s B) (g : u.Map s t) : ℝˢ :=
  ★[b := B.val,a := s.val,C := t.val](p b (Dye.mk a x C f g))

/-- Feed in the raw data for a stencil. -/
@[internal] def amount (a : (z.showing .high).U) : ℝˢ :=
  assess z.oracle z.padWire (z.showing .high).pairWire
    ((z.showing .high).note ((z.showing .high).mask a))
    (z.showing .high).pairWire z.t.out 0

def chart : (z.showing .high).U ⟶ᵢ ℝˢ := opack z.amount

lemma chart_ok (a) : z.chart a = z.amount a := by
  unfold chart; standardize; rfl

/-- Internal guess at high-solo bottom bill. -/
@[internal] def guess (c : Quote) (f : z.M.Cart) := z.chart (z.t.cart c f)

lemma guess_quality (h : z.M.Client c) (hf : z.M.Filled c f) :
    z.H.G.Mod (z.guess c f) ∧
    z.H.costCart c f ⊥ ≤ z.H.G.res (z.guess c f) ∧
    z.H.G.res (z.guess c f) ≤ (1+z.high.δ) * z.H.costCart c f ⊥ := by
  rw [z.mask_cost h hf,guess,z.chart_ok]
  exact (prediction z.high z.pool).choose_spec _ (z.stencil (z.t.cart c f))

lemma guess_close (h : z.M.Client c) (hf : z.M.Filled c f) :
    z.guess c f =ₐ[Ej 13] (z.H.costCart c f ⊥).val := by
  obtain ⟨m,l,r⟩ := z.guess_quality h hf
  have d : z.high.δ = z.H.G.res ((Ej 15)⁻¹) := z.toPlayhouse.δ .high
  rw [d, add_mul] at r
  rtrop [z.upper_size h hf]

/-- Internal bid at chorus size. -/
@[internal] def bid (c : Quote) (f : z.M.Cart) := Ej 12 * z.guess c f

/-- Bid approximates middle-chorus bottom bill through `Ej 12`. -/
lemma bid_close (h : z.M.Client c) (hf : z.M.Filled c f) :
    z.bid c f =ₐ[Ej 12] (z.M.costCart c f ⊥).val := by
  have a : z.bid c f =ₐ[Ej 12] Ej 12 * (z.H.costCart c f ⊥).val := by
    unfold bid
    change _ - _ ≺ₐ[_] 1
    rw [←mul_sub]; trop [z.guess_close h hf]
  trop [z.transfer_cash h hf]

lemma bid_bound (h : z.M.Client c) (hf : z.M.Filled c f) :
    |z.bid c f| ≤ Ej 13 := by
  unfold bid; trop [z.guess_close h hf,z.upper_size h hf]

/-- Finite greedy selection of cart with spare column, near-stable against its replacement. -/
private theorem market {B : Type} (zero : B) (ok : B → Prop) (hz : ok zero)
    (n : ℕ) (s : (Fin n → B) → ℝ) {L δ : ℝ}
    (bd : ∀ f, (∀ i, ok (f i)) → |s f| ≤ L) (gap : 2*L < n*δ) :
    ∃ f, (∀ i, ok (f i)) ∧
      ∃ i, f i = zero ∧ ∀ b, ok b → s (Function.update f i b) ≤ s f + δ := by
  by_contra! h
  have make (k : ℕ) (hk : k ≤ n) :
      ∃ f, (∀ i, ok (f i)) ∧ (∀ i : Fin n, k ≤ i.val → f i = zero) ∧
      -L + k * δ ≤ s f := by
    induction k with
    | zero => exact ⟨_,fun _ => hz, fun _ _ => rfl,
        by simpa using (abs_le.mp (bd (fun _ => zero) (fun _ => hz))).1⟩
    | succ k ih =>
      obtain ⟨f,hf,free,lo⟩ := ih (by omega)
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨b,hb,better⟩ := h f hf i (free i le_rfl)
      refine ⟨Function.update f i b, ?_, ?_, by push_cast; linarith⟩
      · intro j; by_cases e : j = i <;> simp [e,hb,hf]
      · intro j hj
        rw [Function.update_of_ne (by rintro rfl; exact Nat.not_succ_le_self _ hj), free j (by omega)]
  obtain ⟨f,hf,_,lo⟩ := make n le_rfl
  linarith [(abs_le.mp (bd f hf)).2]

/-- Internal purchase criterion sufficient for saturation. -/
@[internal] def Best (c : Quote) (f : z.M.Cart) : Prop :=
  z.M.Filled c f ∧ ∃ i : Quota, f i = 0 ∧ ∀ a, z.M.Buys c a →
    z.bid c (z.M.replace f i a) ≤ z.bid c f + (Ej 13)⁻¹

theorem exists_best (h : z.M.Client c) : ∃ f, z.Best c f := by
  have bd : ∀ f, z.M.Filled c f → |z.bid c f| ≤ Ej 13 := fun _ hf => z.bid_bound h hf
  have gap : 2*Ej 13 < (EjN 14 : ℝˢ)*(Ej 13)⁻¹ := by trop
  have oz : z.M.Buys c 0 := .inl rfl
  unfold Best Params.Filled at *
  std_named [ok := opack (B := fixed Prop) (fun a : z.M.branch => truthData (z.M.Buys c a)),
    score := opack (z.bid c)] with oz bd gap
  exact market 0 ok oz _ score bd gap

theorem replace_filled (hf : z.M.Filled c f) (i : Quota) {a} (ha : z.M.Buys c a) :
    z.M.Filled c (z.M.replace f i a) := by
  unfold Params.Filled Params.replace at *
  standardize with hf ha
  intro j
  by_cases e : j = i
  · simpa [e] using ha
  · simpa [e] using hf j

theorem best_sat (h : z.M.Client c) (b : z.Best c f) : z.M.Saturated c f := by
  obtain ⟨hf,i,zero,hb⟩ := b
  refine ⟨hf,i,zero,fun a ha => ?_⟩
  trop [hb a ha,z.bid_close h hf,z.bid_close h (z.replace_filled hf i ha)]

/-- A net of quotes. -/
def sheet := z.mesh.exists_net.choose

theorem net : z.M.Net z.sheet := z.mesh.exists_net.choose_spec

abbrev Tests := z.sheet.J

abbrev quote (j : z.Tests) : Quote := z.sheet.ask j

theorem client (j : z.Tests) : z.M.Client (z.quote j) := z.net.1 j

lemma shopping : ∃ u : z.Tests ⟶ᵢ z.M.Cart, ∀ j, z.Best (z.quote j) (u j) := by
  have h : ∀ j, ∃ f, z.Best (z.quote j) f := fun j => z.exists_best (z.client j)
  standardize with h
  exact Classical.axiomOfChoice h

/-- Internal selections achieving saturation. -/
def order := z.shopping.choose

lemma saturated (j : z.Tests) : z.M.Saturated (z.quote j) (z.order j) :=
  z.best_sat (z.client j) (z.shopping.choose_spec j)

lemma filled (j : z.Tests) : z.M.Filled (z.quote j) (z.order j) := (z.saturated j).1

end Roost
end OAI.NumberTheory.EllipticRank.Desk
