module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.HueCost
public import OAI.NumberTheory.Langlands.Livery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Salary

/-!
## Voucher API

Usable for the Possession costs in appointment invoicing. A **voucher**
packages the common calendar badge (appointment crown) and a flare
preserving billing and purchase. Aperture and budget uniform also as p varies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


open AG Space

/-- Year's minting pattern. -/
structure Medal (g : Config F) (l : g.setup.Scope p) where
  f : (g.arcForm l).Flare
  k : f.base.Chronicle

namespace Medal

variable (M : Medal g l)

abbrev cloth := M.f.base.ermine.weave M.f.graph

structure Constant : Prop where
  aperture : M.k.market.aperture = 1/4
  degree : M.f.m = g.clock.totalDim / 2
  base : M.cloth = M.f.base.ermine
  single : Single M.f.base
  homog : M.cloth.Homog M.f.m

lemma Constant.rate {M : Medal g l} (h : M.Constant) :
    Subunion.tag M.cloth M.f.m = tag g := by
  rw [h.degree, h.base, h.single.rate]

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Orientation l.ground.k]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]


abbrev play : BoxOffice.Creator (g.arcForm l) :=
  ⟨M.f.m, M.f.base.i, M.f.made⟩

variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]


structure Voucher (a : Census) (u : ℕ) (b : Badge g l) : Prop extends
    Constant M, b.Good a u where
  tradeAll (A : Ordnance (g.arcForm l)) :
    A.T = b.A.T → A.N = b.A.N → A.D.Portrait → A.Epoch →
    M.k.market.Trade A () 1
  issues {σ : Type} [Finite σ] (d : Dial (g.arcForm l) σ) :
    d.Valid → M.k.market.Issues b.A d () M.f.m M.cloth M.f.base.i M.f.made 1
  cheap {σ : Type} [Finite σ] (d : Dial (g.arcForm l) σ) {r U} (o : b.A.Award d) {v}
      {y : σ → ℝ} :
    d.Valid → M.k.market.Prices () 1 U o.X o.fee → o.Valid 1 → o.Star M.cloth v →
    0 ≤ y → y ≠ 0 → 0 < r → (g.arcForm l).Backs (1 / 4) (d.width y) r →
    (∀ j i, |r * v j i| ≤ y i) → o.Cheap (tag g) r y

lemma Voucher.trade {M : Medal g l} {a u b} (h : M.Voucher a u b) :
    M.k.market.Trade b.A () 1 :=
  h.tradeAll b.A rfl rfl h.ready.portrait b.k.epoch

/-- Minting available in lantern locales. -/
def Admits (a : Census) (u : ℕ) (z : Bundle g p) : Prop :=
  ∃ b, b.z = z ∧ M.Voucher a u b


open BoxOffice Filter

namespace Voucher

variable {M : Medal g l} {a : Census} {u : ℕ} {b : Badge g l} (h : M.Voucher a u b)
  {σ : Type} [Finite σ] {d : Dial (g.arcForm l) σ} (dv : d.Valid)
  {v : (g.arcForm l).Panel → σ → ℝ}

include h dv

lemma serves (hv : d.Lifts v) :
    Serves M.k.market () 1 M.cloth v (M.play.price b.A d) := by
  intro t
  filter_upwards [h.issues d dv v hv t.U t.coin t.small] with X hx
  rcases hx with ⟨q, w, s, valid, star, price, redeem⟩
  refine ⟨⟨q, w, s⟩, valid, star, price, fun {μ} ht => (redeem μ ht).trans ?_⟩
  unfold BoxOffice.Creator.price Ordnance.ChartBook.Stamp.cost
  rw [LinearMap.sum_apply]
  rfl

lemma cheque (hv : d.Lifts v) {r} {y : σ → ℝ} (hy : 0 ≤ y) (ny : y ≠ 0)
    (hr : 0 < r) (back : (g.arcForm l).Backs (1 / 4) (d.width y) r)
    (bound : ∀ j i, |r * v j i| ≤ y i)
    (t : Token b.A.D) :
    ∀ᶠ X : b.A.Rig in atTop, ∃ s : Slip b.A d X,
      Honors M.k.market () 1 M.cloth v (M.play.price b.A d) t s ∧
      s.award.Cheap (tag g) r y := by
  filter_upwards [h.serves dv hv t] with X hx
  obtain ⟨s, grip⟩ := hx
  exact ⟨s, grip, h.cheap d s.award dv grip.price grip.valid grip.star hy ny hr back bound⟩

end Voucher
end Medal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
