module

public import OAI.NumberTheory.RankCircuits.Spectrum.Arena
public import OAI.NumberTheory.BSD.C02.Fiscal.Config

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill

open RankCircuits hiding Config
open Spectrum hiding Arena Arenas
open Set Filter Topology
open NumberField
open scoped RealInnerProductSpace

variable {O : Objects} {S : Scene} {K : Type} [Field K]

/-- Availability of the signals of the test. -/
def _root_.OAI.NumberTheory.RankCircuits.Spectrum.ATest.HeldBy {L α : Type}
    (t : ATest S L α) (c : Config O S K α) :=
  t.word.All (c.Holds (S.core t.center))

structure ValidTests {L α : Type}
    (c : Config O S K α) (ts : Multiset (ATest S L α)) : Prop where
  config : c.Valid
  held : ∀ t ∈ ts, t.HeldBy c

variable [NumberField K] {p : Nat.Primes}


/-- Test API at a single finite place. -/
structure Arena (C : Config.Costs O S K) (v : FinEmb K p) where
  cost {α : Type} [Finite α] [Nonempty α] (c : Config O S K α) (ts : Multiset (ATest S (Cp p) α)) : ℝ
  N {α : Type} [Finite α] [Nonempty α] (c : Config O S K α) (ts : Multiset (ATest S (Cp p) α)) (center : ℝ) :
    Word S (Cp p) α → ℝ
  compact : ModelCompact S (Cp p)
  stable : EnvelopeStable S (Cp p)
  base {α : Type} [Finite α] [Nonempty α] {c : Config O S K α} (hc : c.Valid) :
    cost c 0 = C.cost (.fin ⟨p,v⟩) c
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {d : Config O S K β} {us} (hd : ValidTests d us) :
    cost (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      cost c ts + cost d us
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config O S K α} {ts} (hc : ValidTests c ts) (e : β ≃ α) :
    cost (Config.pull e c) (ts.map (ATest.pull e)) = cost c ts
  mono {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {d : Config O S K α} {us} (hd : ValidTests (c+d) (ts+us)) :
    cost c ts ≤ cost (c+d) (ts+us)
  free {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + Config.record x f) ts = cost c ts
  convex {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {d e : Config O S K α} {us ws} (hd : ValidTests d us) (he : ValidTests e ws)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hm : Config.Mix t c d e) (hw : ATest.Mix t ts us ws) :
    cost e ws ≤ (1-t)*cost c ts + t*cost d us
  move {α : Type} [Finite α] [Nonempty α] {c : Config O S K α} {ts}
    {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
    (hx : ValidTests (c + Config.record x f) ts) (hy : ValidTests (c + Config.record y f) ts) :
    cost (c + Config.record y f) ts ≤ cost (c + Config.record x f) ts + d * Config.rangeLog f
  copy {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    cost (c + ∑ x ∈ r, Config.record (F.site x) f) ts ≤
      cost c ts + (gwidth r - gwidth s) * Config.rangeLog f
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts) (b f x) :
    cost (c + Config.mask b f x 0) ts = cost (c + Config.record (S.core x) f) ts

  model {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {x : ℝ} {B : Type} {f : α → B} (h : c.Holds (S.core x) f) :
    Realizable.{1} (N c ts x ∘ Word.map f)
  extend {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config O S K α} {ts} (hc : ValidTests c ts) (m : ℝ)
    {f : β → α} (hf : Function.Surjective f)
    {x : ℝ} {w} (hw : Word.All (c.Holds (S.core x)) w)
    {d : Config O S K β} {us}
    (hd : ValidTests (Config.pull f (Config.shift m c) + d)
                ((ts.map (ATest.shift m)).map (ATest.pull f) + us)) :
    N (Config.pull f (Config.shift m c) + d)
      ((ts.map (ATest.shift m)).map (ATest.pull f) + us) (x + m) (w.map f)
    ≤ N c ts x w
  transport {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {x y : ℝ} {w} (hx : Word.All (c.Holds (S.core x)) w)
    (hy : Word.All (c.Holds (S.core y)) w)
    (F : Frame S) {U : Set F.M} (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    N c ts y (w.cut F U h) ≤ Real.exp d * N c ts x (w.cut F U h)
  wall {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    (x : ℝ) (F : Frame S) (z : F.M) (f : α → Cp p)
    (hx : c.Holds (S.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    {U : Set F.M} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
    N c ts x ((Word.leaf f).cut F U h) ≤ Real.exp (-b)

  test {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {t} (ht : t ∈ ts) :
    Meets (N c ts t.center) t.word t.F t.U (fun r => t.h+t.d*r)
  add_test {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {t : ATest S (Cp p) α} (ht : t.HeldBy c)
    (a b : ℝ) (hab : ∀ k ∈ t.U, 0 ≤ a+b*k.fst)
    (hm : Meets (N c ts t.center) t.word t.F t.U (fun r => (t.h-a)+(t.d-b)*r)) :
    cost c (ts + {t}) ≤ cost c ts + (t.F.mass t.U * a + t.F.moment t.U * b)
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
    N c ts x ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤
      Real.exp (-t)
  add_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts) (z : Sensor K α)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S)
    (hm : Slabs (N c ts x) (Word.leaf (fun j => v (z.read j))) F (z.lo x) (z.hi x)
                  (z.tent x)) :
    cost (c + Config.sensor z) ts = cost c ts
  add_shift_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config O S K α} {ts} (hc : ValidTests c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    {d : ℝ} (hd : 0 ≤ d) :
    let y := { z with center := z.center + d }
    x ∈ Ioo y.minus y.plus →
      cost (c + Config.sensor y) ts ≤
        cost c ts + d * max 0 (Real.log (y.hi x / y.lo x))
  copy_bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ bs : Finset Band, ∀ {α : Type} [Finite α] [Nonempty α]
      {c : Config O S K α} {ts}, ValidTests c ts →
      ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
      (∀ i ∈ bs,
        N c ts x
          ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab i) (F.slab_cell i)) ≤
          Real.exp (ε - d*i.a)) →
      cost (c + Config.record (S.core (x+d)) z) ts ≤ cost c ts + ε

/-- Arena choices for finite places. -/
def Arenas (C : Config.Costs O S K) := ∀ (p : Nat.Primes) (v : FinEmb K p), Arena C v

end OAI.NumberTheory.BSD.C02.Mill
