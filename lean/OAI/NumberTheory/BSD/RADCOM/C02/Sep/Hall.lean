module

public import OAI.NumberTheory.BSD.RADCOM.C02.Box
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep
public import OAI.NumberTheory.BSD.RADCOM.C02.ExtendGL
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Cell
public import OAI.NumberTheory.HeckeWeil.AR.Solar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil AR G
open OAI.NumberTheory.BSD.RADCOM.C02 (Cell)

structure Hall where
  Pt : Slots → Type 1
  [bt : ∀ i, BT (Pt i)]
  rate_one (i : Slots) : Axis.rate (Pt i) = 1
  rows : Cell Pt
  win {a b : ℝ} : a < b → rows.Win (fun _ => anchor a) (fun _ => anchor b)

  dist_perm (i j : Slots) (e : i ≃ j) (x y : Pt i) :
    dist (rows.perm i j e x) (rows.perm i j e y) = dist x y
  dist_mix (i : Slots) (g : i.GLQ) (x y : Pt i) :
    dist (rows.mix i g x) (rows.mix i g y) = dist x y
  dist_stack (k i : Slots) (x y : k → Pt i) :
    dist (rows.stack k i x) (rows.stack k i y) ^ 2 =
      (∑ a, dist (x a) (y a) ^ 2) / Fintype.card k
  perm_shift (i j : Slots) (e : i ≃ j) (x : Pt i) (s : ℝ) :
    rows.perm i j e (shift x s) = shift (rows.perm i j e x) s
  mix_shift (i : Slots) (g : i.GLQ) (x : Pt i) (s : ℝ) :
    rows.mix i g (shift x s) = shift (rows.mix i g x) s
  stack_shift (k i : Slots) (x : k → Pt i) (s : ℝ) :
    rows.stack k i (fun a => shift (x a) s) = shift (rows.stack k i x) s

attribute [instance] Hall.bt

namespace Hall
variable (H : Hall)

structure Realizes {E : Type} [Fintype E]
    (pt : ∀ i : Slots, QBox i E → H.Pt i) : Prop where
  mono {i : Slots} {x y : QBox i E} (hx : x.Good) (hy : y.Good) :
    x ≤ y → pt i x ≤ pt i y
  units (i : Slots) : pt i (QBox.units i E) = 0
  perm (i j : Slots) (e : i ≃ j) {x : QBox i E} (hx : x.Good) :
    pt j (x.perm e) = H.rows.perm i j e (pt i x)
  mix (i : Slots) (g : i.GLQ) {x : QBox i E} (hx : x.Good) :
    pt i (x.mix g) = H.rows.mix i g (pt i x)
  stack (k i : Slots) {x : k → QBox i E} (hx : ∀ a, (x a).Good) :
    pt (k.prod i) (QBox.stack k x) = H.rows.stack k i (fun a => pt i (x a))
  shift (i : Slots) (s : ℝ) {x : QBox i E} (hx : x.Good) :
    pt i (x.shift s) = shift (pt i x) s

abbrev rep (k : Slots) {i : Slots} (y : H.Pt i) : H.Pt (k.prod i) :=
  H.rows.stack k i (fun _ => y)

abbrev dp (k d i : Slots) (g : (k.prod d).GLQ) (x : H.Pt (d.prod i)) : ℝ :=
  let v := H.rows.perm (k.prod (d.prod i)) ((k.prod d).prod i)
    (Equiv.prodAssoc ..).symm (H.rep k x)
  dist v (H.rows.mix ((k.prod d).prod i) (extendGL (k.prod d) i g) v)

abbrev fins (n : ℕ) [NeZero n] := Slots.of (Fin n)

def Separates (r : Request) (i : Slots) (z : ℝ → H.Pt ((fins r.D).prod i)) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    Meets r (fun k _ g => H.dp (fins k) (fins r.D) i g (z t) / t)

abbrev diag (i : Slots) (u : i → ℝ) : H.Pt i :=
  H.rows.perm (i.prod (.of Unit)) i (Equiv.prodPUnit i)
    (H.rows.stack i (.of Unit) (fun j => anchor (u j)))

def Literal (i : Slots) (z : ℝ → H.Pt i) : Prop :=
  IsRay z ∧ ∃ (u : i → ℝ) (g : i.GLQ) (C : ℝ),
    ∀ t : ℝ, 0 ≤ t →
      dist (z t) (H.rows.mix i g (H.diag i fun j => t * u j)) ≤ C

structure Witness (r : Request) where
  i : Slots
  y : H.Pt i
  capped : Capped y
  rays : Slots
  z : rays → ℝ → H.Pt ((fins r.D).prod i)
  zero (a) : z a 0 = H.rep (fins r.D) y
  literal (a) : H.Literal _ (z a)
  bound (a) (t : ℝ) (ht : 0 ≤ t) :
    shift (z a 0) (-20*t) ≤ z a t ∧ z a t ≤ shift (z a 0) (20*t)
  separates : H.Separates r i
    (fun t => Finset.univ.sup' Finset.univ_nonempty (fun a => z a t))

end Hall

def Wins (r : Request) {E : Type} [Fintype E]
    (d : ∀ i : Slots, QBox i E → QBox i E → ℝ) : Prop :=
  ∀ (H : Hall) (pt : ∀ i : Slots, QBox i E → H.Pt i),
    H.Realizes pt →
    (∀ (i : Slots) (x y : QBox i E), x.Good → y.Good → dist (pt i x) (pt i y) = d i x y) →
    Nonempty (H.Witness r)

end OAI.NumberTheory.BSD.RADCOM.Sep
