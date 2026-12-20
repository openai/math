module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Pan
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Legacy
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arsenal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

open OAI.NumberTheory.RankCircuits XCfg Dusk

variable {K : Type} [Field K] [NumberField K] {D : Deck}
variable {B : TPM.Board D K} {u : Ultrafilter ℕ+}

/-- Archimedean unit-show envelope. Constant uniform in the context. -/
def ArchCharge (C : Costs D.S K) : Prop :=
  ∀ (σ : Arch K) (q : Script K), ∃ M : ℝ, ∀ {α : Type} [Finite α] [Nonempty α]
    {x : XCfg D.S K α} (_ : x.Valid) {f} (_ : x.Holds 0 f) {R : ℝ}, 1 ≤ R →
    C.cost (.arch σ) (x + play q f 0 1) ≤
      (1-1/R) * C.cost (.arch σ) x + (C.cost (.arch σ) (x + play q f 0 R) + M)/R + q.q.charge

/-- Config costs with renderings on Dusk days, engine realizations,
and sharp archimedean envelope on submissions. -/
structure Brew (T : TPM.Table B u) (l : Lift B u) where
  C : Costs D.S K
  engine (v : FinPlace K) : Chip.XAgree C v.2
  charge : ArchCharge (D := D) C
  render (v : FinPlace K) {α : Type} : XCfg D.S K α →+ Ledger D.S v.1 α
  pull (v) {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : β → α) (x) :
    render v (XCfg.pull f x) = pre f (render v x)
  legacy (v) {α : Type} (x : XCfg D.S K α) :
    ∃ extra, render v x = raw v.2 x.base + extra
  record (v) {α β : Type} [Finite α] [Nonempty α] (p) (f : α → β) :
    render v (XCfg.record p f) = stamp D.S v.1 p f
  submit (v) (d) {α : Type} [Finite α] [Nonempty α] (x : XCfg D.S K α)
    (q : Script K) (f : α → q.A) (s : ℝ) :
    cost d (render v (x + play q f 0 s)) =
    cost d (pre Prod.fst (render v x) + pre (Prod.map f id) (q.q.dusk D v s))
  pos (v) {α : Type} [Finite α] [Nonempty α] {x : XCfg D.S K α} (hx : x.Valid) :
    0 ≤ render v x
  holds (v) {α β : Type} [Finite α] [Nonempty α] {x : XCfg D.S K α} (hx : x.Valid)
    {f : α → β} (hf : x.Holds 0 f) :
    render v x + stamp D.S v.1 0 f = render v x
  zero (v) {α : Type} [Finite α] [Nonempty α] {x : XCfg D.S K α} (hx : x.Valid)
    (q : Script K) {f} (hf : x.Holds 0 f) :
    render v (x + play q f 0 0) = render v x
  price (v) {α : Type} [Finite α] [Nonempty α] {x : XCfg D.S K α} (hx : x.Valid) (d) :
    cost d (render v x) = pay d (render v x)
  bounded (v) {α : Type} [Finite α] [Nonempty α] {x : XCfg D.S K α} (hx : x.Valid) :
    Mean.Bounded (fun d => pay d (render v x))
  avg (v) {α : Type} [Finite α] [Nonempty α] {x : XCfg D.S K α} (hx : x.Valid) :
    (means T l v).avg (fun d => pay d (render v x)) = C.cost (.fin v) x
  cold (v) {α : Type} [Finite α] [Nonempty α] {x : XCfg D.S K α} (hx : x.Valid) (s) :
    pay (l v s) (render v x) ≤ C.cost .cold x
  convex (v) {α : Type} [Finite α] [Nonempty α] {x y z : XCfg D.S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) (s) :
    pay (l v s) (render v z) ≤
      (1-t)*pay (l v s) (render v x) + t*pay (l v s) (render v y)

def BrewService : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}
    (T : TPM.Table B u) (l : Lift B u), l.Good → Nonempty (Brew T l)

end OAI.NumberTheory.BSD.RADCOM.Rostrum
