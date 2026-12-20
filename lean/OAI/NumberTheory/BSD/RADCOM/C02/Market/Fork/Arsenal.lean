module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.XCfg
public import OAI.NumberTheory.RankCircuits.Chip.Engine
public import OAI.NumberTheory.RankCircuits.Mean
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena

@[expose] public section
noncomputable section

/-! ## Source: RC Config.Cost -/

namespace OAI.NumberTheory.RankCircuits.XCfg

open NumberField

export Config (Flavor Cert expAvg rangeLog)

variable {K : Type} [Field K]

/-- A bound for arch excesses, additive in sensors and plays.
`fee` depends only on band and read function. -/
structure Fees (K : Type) [Field K] where
  fee {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : 0 ≤ fee b x
  showFee (q : Script K) : ℝ
  showFee_nonneg (q : Script K) : 0 ≤ showFee q

def Fees.total {S : Scene} {α : Type} [Finite α] [Nonempty α] (f : Fees K)
    (x : XCfg S K α) : ℝ :=
  (x.sensors.map (fun z => f.fee z.band z.read)).sum +
    (x.tokens.map (fun z => f.showFee z.script)).sum

open Filter

section Cluster
variable {α B I : Type} [Fintype I]

/-- Sensor cluster (and behind record at −s). -/
def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : XCfg S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

end Cluster

/-- Configuration costs. -/
structure Costs (S : Scene) (K : Type) [Field K] [NumberField K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : XCfg S K α) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (v) {x : XCfg S K α} (hx : x.Valid) :
    0 ≤ cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : XCfg S K α} {y : XCfg S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : XCfg S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (XCfg.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] (v) {x y : XCfg S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] (v) {x : XCfg S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] (v) {x : XCfg S K α} (hx : x.Valid) (c : ℝ) :
    cost v (XCfg.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] (v) {x y z : XCfg S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  move {α : Type} [Finite α] [Nonempty α] (v) {x : XCfg S K α}
    {p q : S.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    cost v (x + record q f) ≤ cost v (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair (v) (α : Type) [Finite α] [Nonempty α] {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost v (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : XCfg S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : XCfg S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  play_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : XCfg S K α} (hx : x.Valid) (q : Script K) {f : α → q.A} {c} (h : x.Holds (S.core c) f) :
    cost v (x + play q f c 0) = cost v x
  mask_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : XCfg S K α} (hx : x.Valid) (b f c) :
    cost v (x + mask b f c 0) = cost v (x + record (S.core c) f)
  scale {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (XCfg.scale t x) = t * cost .cold x
  arch_held {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid)
    {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read)
    {σ : Arch K} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ i, β + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    cost (.arch σ) (x + sensor z) ≤ cost (.arch σ) x + 100 * Real.exp (-β) / z.band.a
  fees : Fees K
  fin_le {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α}
    (hx : x.Valid) (v : FinPlace K) : cost (.fin v) x ≤ cost .cold x
  arch_le {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α}
    (hx : x.Valid) (σ : Arch K) : cost (.arch σ) x ≤ cost .cold x + fees.total x
  pf {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid)
    (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cost .cold x - cost (.fin v) x) ≤ ∑ σ, (cost (.arch σ) x - cost .cold x)
  cert {α B I : Type} [Finite α] [Nonempty α] [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → B} {σ : Arch K} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      cost (.arch σ) (cluster S b z s + record (S.core d) u)
        ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε

end OAI.NumberTheory.RankCircuits.XCfg

/-! ## Source: RC Spectrum.Test -/

namespace OAI.NumberTheory.RankCircuits
open NumberField Set
open scoped RealInnerProductSpace

variable {S : Scene} {K α : Type} [Field K]

namespace Spectrum

variable {L : Type}

namespace ATest

def XHeld (t : ATest S L α) (c : XCfg S K α) :=
  t.word.All (c.Holds (S.core t.center))

end ATest

/-- XValid test context. -/
structure XValid (c : XCfg S K α) (ts : Multiset (ATest S L α)) : Prop where
  config : c.Valid
  held : ∀ t ∈ ts, t.XHeld c

end Spectrum
end OAI.NumberTheory.RankCircuits

/-! ## Source: RC Spectrum.Arena -/

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open NumberField
open scoped RealInnerProductSpace

variable {S : Scene} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- Test API at a single finite place. -/
structure XArena (C : XCfg.Costs S K) (v : FinEmb K p) where
  cost {α : Type} [Finite α] [Nonempty α] (c : XCfg S K α) (ts : Multiset (ATest S (Cp p) α)) : ℝ
  N {α : Type} [Finite α] [Nonempty α] (c : XCfg S K α) (ts : Multiset (ATest S (Cp p) α)) (center : ℝ) :
    Word S (Cp p) α → ℝ
  compact : ModelCompact S (Cp p)
  stable : EnvelopeStable S (Cp p)
  base {α : Type} [Finite α] [Nonempty α] {c : XCfg S K α} (hc : c.Valid) :
    cost c 0 = C.cost (.fin ⟨p,v⟩) c
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {d : XCfg S K β} {us} (hd : XValid d us) :
    cost (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      cost c ts + cost d us
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : XCfg S K α} {ts} (hc : XValid c ts) (e : β ≃ α) :
    cost (XCfg.pull e c) (ts.map (ATest.pull e)) = cost c ts
  mono {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {d : XCfg S K α} {us} (hd : XValid (c+d) (ts+us)) :
    cost c ts ≤ cost (c+d) (ts+us)
  free {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + XCfg.record x f) ts = cost c ts
  convex {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {d e : XCfg S K α} {us ws} (hd : XValid d us) (he : XValid e ws)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hm : XCfg.Mix t c d e) (hw : ATest.Mix t ts us ws) :
    cost e ws ≤ (1-t)*cost c ts + t*cost d us
  move {α : Type} [Finite α] [Nonempty α] {c : XCfg S K α} {ts}
    {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
    (hx : XValid (c + XCfg.record x f) ts) (hy : XValid (c + XCfg.record y f) ts) :
    cost (c + XCfg.record y f) ts ≤ cost (c + XCfg.record x f) ts + d * XCfg.rangeLog f
  copy {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    cost (c + ∑ x ∈ r, XCfg.record (F.site x) f) ts ≤
      cost c ts + (gwidth r - gwidth s) * XCfg.rangeLog f
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts) (b f x) :
    cost (c + XCfg.mask b f x 0) ts = cost (c + XCfg.record (S.core x) f) ts

  model {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {x : ℝ} {B : Type} {f : α → B} (h : c.Holds (S.core x) f) :
    Realizable.{1} (N c ts x ∘ Word.map f)
  extend {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : XCfg S K α} {ts} (hc : XValid c ts) (m : ℝ)
    {f : β → α} (hf : Function.Surjective f)
    {x : ℝ} {w} (hw : Word.All (c.Holds (S.core x)) w)
    {d : XCfg S K β} {us}
    (hd : XValid (XCfg.pull f (XCfg.shift m c) + d)
                ((ts.map (ATest.shift m)).map (ATest.pull f) + us)) :
    N (XCfg.pull f (XCfg.shift m c) + d)
      ((ts.map (ATest.shift m)).map (ATest.pull f) + us) (x + m) (w.map f)
    ≤ N c ts x w
  transport {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {x y : ℝ} {w} (hx : Word.All (c.Holds (S.core x)) w)
    (hy : Word.All (c.Holds (S.core y)) w)
    (F : Frame S) {U : Set F.M} (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    N c ts y (w.cut F U h) ≤ Real.exp d * N c ts x (w.cut F U h)
  wall {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    (x : ℝ) (F : Frame S) (z : F.M) (f : α → Cp p)
    (hx : c.Holds (S.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    {U : Set F.M} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
    N c ts x ((Word.leaf f).cut F U h) ≤ Real.exp (-b)

  test {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {t} (ht : t ∈ ts) :
    Meets (N c ts t.center) t.word t.F t.U (fun r => t.h+t.d*r)
  add_test {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {t : ATest S (Cp p) α} (ht : t.XHeld c)
    (a b : ℝ) (hab : ∀ k ∈ t.U, 0 ≤ a+b*k.fst)
    (hm : Meets (N c ts t.center) t.word t.F t.U (fun r => (t.h-a)+(t.d-b)*r)) :
    cost c (ts + {t}) ≤ cost c ts + (t.F.mass t.U * a + t.F.moment t.U * b)
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
    N c ts x ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤
      Real.exp (-t)
  add_sensor {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts) (z : Sensor K α)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S)
    (hm : Slabs (N c ts x) (Word.leaf (fun j => v (z.read j))) F (z.lo x) (z.hi x)
                  (z.tent x)) :
    cost (c + XCfg.sensor z) ts = cost c ts
  add_shift_sensor {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} {ts} (hc : XValid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    {d : ℝ} (hd : 0 ≤ d) :
    let y := { z with center := z.center + d }
    x ∈ Ioo y.minus y.plus →
      cost (c + XCfg.sensor y) ts ≤
        cost c ts + d * max 0 (Real.log (y.hi x / y.lo x))
  copy_bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ bs : Finset Band, ∀ {α : Type} [Finite α] [Nonempty α]
      {c : XCfg S K α} {ts}, XValid c ts →
      ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
      (∀ i ∈ bs,
        N c ts x
          ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab i) (F.slab_cell i)) ≤
          Real.exp (ε - d*i.a)) →
      cost (c + XCfg.record (S.core (x+d)) z) ts ≤ cost c ts + ε

/-- XArena choices for finite places. -/
def XArenas (C : XCfg.Costs S K) := ∀ (p : Nat.Primes) (v : FinEmb K p), XArena C v

end OAI.NumberTheory.RankCircuits.Spectrum

/-! ## Source: RC Chip.Engine -/

namespace OAI.NumberTheory.RankCircuits.Chip

open Set Filter Spectrum MeasureTheory Momentum
open NumberField

variable {S : Scene}

variable {R K α L : Type} [Field K] [NormedField L]

/-- Single-chip cost system. -/
structure XEngine (S : Scene) (R : Type) (v : K →+* L) where
  cost {α : Type} [Finite α] [Nonempty α]
    (c : XCfg S K α) (t : Extras S R L α) : EReal
  prod {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β]
    {d : XCfg S K β} (hd : d.Good) {w}
    (h : Disjoint (used t) (used w))
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost (c.prod d) (t.map (Extra.pull Prod.fst) + w.map (Extra.pull Prod.snd)) = ↑(f+g)
  pull {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β] (e : β ≃ α) :
    cost (XCfg.pull e c) (t.map (Extra.pull e)) = cost c t
  mono {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {d} (hd : XCfg.Good d) :
    cost c t ≤ cost (c+d) t
  mono_tap {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (z p) : cost c t ≤ cost c (t + {.tap z p})
  mono_split {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (r z s) (hr : r ∉ used t) (hz : r ∉ vars z) :
    cost c t ≤ cost c (t + {.split r z s})
  free {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + XCfg.record x f) t = cost c t
  convex {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {d e : XCfg S K α} (hd : d.Good) (he : e.Good) {w u}
    {x : ℝ} (hx : x ∈ Icc 0 1)
    (h : XCfg.Mix x c d e) (h' : Mix x t w u)
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost e u ≤ ↑((1-x)*f+x*g)
  move {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} (f : α → B) :
    cost (c + XCfg.record y f) t ≤ cost (c + XCfg.record x f) t + ↑(d * XCfg.rangeLog f)
  copy {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    cost (c + ∑ x ∈ r, XCfg.record (F.site x) f) t ≤
      cost c t + ↑((gwidth r - gwidth s) * XCfg.rangeLog f)
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (b f x) :
    cost (c + XCfg.mask b f x 0) t = cost (c + XCfg.record (S.core x) f) t
  bit {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (z : α → Bool) (b : Band) (x d : ℝ) (hd : 0 < d) :
    cost (c + XCfg.record (S.core (x+d)) z) t ≤
      cost (c + XCfg.mask b (fun i => if z i then 1 else 0) x d) t +
        ↑(2*d * Real.log ((2*b.a+b.b)/(b.a+b.b)))
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size) (r : R) (hr : r ∉ used t) :
    cost (c + XCfg.sensor m) t =
      cost c (t + {.split r (reading v m) (fun _ => sensorSplit S hm)})
  free_sensor {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size)
    (z : Signal R L α)
    (h : ∀ᶠ n in atTop, Has t n z (minus S m) ∧ Has t n (reading v m - z) (plus S m)) :
    cost (c + XCfg.sensor m) t = cost c t
  free_tap {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {z} {p : ℕ → Pair S.Site} (h : ∀ᶠ n in atTop, Free c.base t n z (p n)) :
    cost c (t + {.tap z p}) = cost c t
  tap {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {z} (F : Frame S) (A : ℕ → Book F.M) (p : ℕ → Pair F.M)
    (h : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ HasBook t n z ((A n).map F.site))
    (b : ℝ) (hb : AtMost (fun n => tapBill F (A n) (p n)) b) :
    cost c (t + {.tap z (fun n => (p n).map F.site)}) ≤ cost c t + b
  split {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (r z) (hr : r ∉ used t) (hz : r ∉ vars z)
    (F : Frame S) (A : ℕ → Book F.M) (s : ℕ → Split F.M)
    (h : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ HasBook t n z ((A n).map F.site))
    (hb : AtMost (fun n => splitBill F (A n) (s n)) 0) :
    cost c (t + {.split r z (fun n => (s n).map F.site)}) = cost c t

end OAI.NumberTheory.RankCircuits.Chip

/-! ## Source: RC Chip.Interface -/

namespace OAI.NumberTheory.RankCircuits.Chip

variable {S : Scene} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- Agreement between engines and costs. -/
def XAgree (C : XCfg.Costs S K) (v : FinEmb K p) : Prop :=
  ∀ (R : Type) [Infinite R], ∃ (I : Type 1) (eng : I → XEngine S R v) (E : Mean I),
    ∀ {α : Type} [Finite α] [Nonempty α] (c : XCfg S K α), c.Valid →
    ∃ f : I → ℝ, (∀ i, (eng i).cost c 0 = f i) ∧
      Mean.Bounded f ∧ C.cost (.fin ⟨p,v⟩) c = E.avg f

end OAI.NumberTheory.RankCircuits.Chip
