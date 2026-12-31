module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.Lens
public import OAI.NumberTheory.Langlands.XUL
public import OAI.NumberTheory.Langlands.EN.ULScale.Scale

/-!
# Ultralimit relation on entropy geometries

`L : GeoUL E s Gs G` relates a limit geometry `G` to a family `Gs`.
`E` is a label lens (typically the lens `F.lens` on an ultraproduct kit, or
`U.fixedLens` on fixed finite labels). `s` gives divisors for scaling.

* `hx : L.Rep xs x` says the sequence represents `x`.
* For each label this is an abstract pointed metric ultralimit `XUL`.
* `hx.dist hy`, `hx.tens hy`, `hx.push ...`, etc.

Cursors: for typical concrete use `L.Rep` suffices; if abstracting over lenses,
use `L.RepAt c`. See `Lens`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}

open Classical in
/-- Push by a map when it is a gate. Zero otherwise.
In ultralimit arguments the representing maps of a gate may be only eventually gates. -/
def pushIf {G : Geo K} {A B : Lab K} (f : Map A B) (x : State G A) : State G B :=
  if h : Function.Bijective f then push ⟨Equiv.ofBijective _ h, f.isMap⟩ x else 0

@[simp] lemma pushIf_gate {G : Geo K} {A B : Lab K} (e : Gate A B) (x : State G A) :
    pushIf e.toMap x = push e x := by
  rw [pushIf, dite_eq_left (show Function.Bijective e.toMap from e.toEquiv.bijective)]
  congr 1
  exact Gate.ext fun _ => rfl

/-- `G` realizes the entropy ultralimit via the given pointwise relations. -/
structure GeoUL (E : LabLens F K) (s : ULScale I)
    (Gs : (i : I) → Geo (F.K i)) (G : Geo K) where
  space {A} (c : E.Cursor A) : XUL F.U.ultra s.distFactor
    (fun i => State (Gs i) (c.seq i)) (State G A)
  rateAt {A} (c : E.Cursor A) :
    Tendsto (fun i => rate (Gs i) (c.seq i) / s.R i) F.U.f (𝓝 (rate G A))
  lon_lim {A} {c : E.Cursor A} {xs x} (hx : (space c).Rep xs x) :
    Tendsto (fun i => lon (xs i) / s.L i) F.U.f (𝓝 (lon x))
  tens_rep {A B} {c : E.Cursor A} {d : E.Cursor B} {xs x ys y}
      (hx : (space c).Rep xs x) (hy : (space d).Rep ys y) :
    (space (c.prod d)).Rep (fun i => xs i ⊗ₑ ys i) (x ⊗ₑ y)
  warm_rep {A} {c : E.Cursor A} {xs x} {ts : I → ℝ} {t}
      (hx : (space c).Rep xs x) (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    (space c).Rep (fun i => warm (xs i) (ts i)) (warm x t)
  pushIf_rep {A B} {c : E.Cursor A} {d : E.Cursor B} {xs x}
      (hx : (space c).Rep xs x) (e : Gate A B) (f : (i : I) → Map (c.seq i) (d.seq i))
      (hf : c.Reps d e (fun i => f i)) :
    (space d).Rep (fun i => pushIf (f i) (xs i)) (push e x)

namespace GeoUL

variable {Gs : (i : I) → Geo (F.K i)} {G : Geo K} (L : GeoUL E s Gs G)
  {A B : Lab K} {c : E.Cursor A} {d : E.Cursor B}

/-- A representing sequence (version with a cursor). -/
abbrev RepAt (c : E.Cursor A) (xs : (i : I) → State (Gs i) (c.seq i))
    (x : State G A) : Prop := (L.space c).Rep xs x

/-- A representing sequence. -/
abbrev Rep (xs : (i : I) → State (Gs i) (E.seq A i)) (x : State G A) : Prop :=
  L.RepAt (E.base A) xs x

theorem zeroAt (c : E.Cursor A) : L.RepAt c (fun _ => 0) 0 := (L.space c).zero
theorem zero (A) : L.Rep (fun _ => 0) (0 : State G A) := L.zeroAt _

include L in
lemma rate (A) :
    Tendsto (fun i => rate (Gs i) (E.seq A i) / s.R i) F.U.f (𝓝 (rate G A)) :=
  L.rateAt (E.base A)

lemma exists_repAt (c : E.Cursor A) (x) : ∃ xs, L.RepAt c xs x :=
  (L.space c).exists_rep x

lemma exists_rep (x : State G A) : ∃ xs, L.Rep xs x :=
  L.exists_repAt (E.base _) x

lemma exists_limAt (c : E.Cursor A) {xs : (i : I) → State (Gs i) (c.seq i)}
    (h : ∃ C : ℝ, ∀ᶠ i in F.U.f, dist (xs i) 0 / s.D i ≤ C) :
    ∃ x, L.RepAt c xs x := by
  apply (L.space c).exists_lim
  simpa only [UltraBound, s.distFactor_mul]

lemma exists_lim (A) {xs : (i : I) → State (Gs i) (E.seq A i)}
    (h : ∃ C : ℝ, ∀ᶠ i in F.U.f, dist (xs i) 0 / s.D i ≤ C) :
    ∃ x : State G A, L.Rep xs x :=
  L.exists_limAt (E.base _) h

namespace RepAt

variable {L} {xs xs' : (i : I) → State (Gs i) (c.seq i)}
  {x x' : State G A}

lemma dist (hx : L.RepAt c xs x) (hx' : L.RepAt c xs' x') :
    Tendsto (fun i => dist (xs i) (xs' i) / s.D i) F.U.f (𝓝 (dist x x')) := by
  simpa only [s.distFactor_mul] using XUL.Rep.dist hx hx'

lemma eq_iff (hx : L.RepAt c xs x) (hx' : L.RepAt c xs' x') :
    x = x' ↔ Tendsto (fun i => Dist.dist (xs i) (xs' i) / s.D i) F.U.f (𝓝 0) := by
  simpa only [s.distFactor_mul] using XUL.Rep.eq_iff hx hx'

lemma rep_iff (hx : L.RepAt c xs x) :
    L.RepAt c xs' x ↔ Tendsto (fun i => Dist.dist (xs' i) (xs i) / s.D i) F.U.f (𝓝 0) := by
  simpa only [s.distFactor_mul] using XUL.Rep.rep_iff (y := xs') hx

lemma congr (hx : L.RepAt c xs x) (h : ∀ᶠ i in F.U.f, xs i = xs' i) :
    L.RepAt c xs' x :=
  XUL.Rep.congr hx h

lemma lon (hx : L.RepAt c xs x) :
    Tendsto (fun i => lon (xs i) / s.L i) F.U.f (𝓝 (lon x)) :=
  L.lon_lim hx

lemma tens {ys y} (hx : L.RepAt c xs x) (hy : L.RepAt d ys y) :
    L.RepAt (c.prod d) (fun i => xs i ⊗ₑ ys i) (x ⊗ₑ y) :=
  L.tens_rep hx hy

lemma warm {ts : I → ℝ} {t} (hx : L.RepAt c xs x)
    (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.RepAt c (fun i => warm (xs i) (ts i)) (warm x t) :=
  L.warm_rep hx ht

lemma pushIfAt (hx : L.RepAt c xs x) (d : E.Cursor B) (e : Gate A B)
    (f : (i : I) → Map (c.seq i) (d.seq i)) (hf : c.Reps d e (fun i => f i)) :
    L.RepAt d (fun i => pushIf (f i) (xs i)) (push e x) :=
  L.pushIf_rep hx e f hf

lemma pushAt (hx : L.RepAt c xs x) (d : E.Cursor B) (e : Gate A B)
    (f : (i : I) → Gate (c.seq i) (d.seq i)) (hf : c.Reps d e (fun i => f i)) :
    L.RepAt d (fun i => push (f i) (xs i)) (push e x) := by
  simpa only [pushIf_gate] using hx.pushIfAt d e (fun i => (f i).toMap) hf

lemma push (hx : L.RepAt c xs x) (e : Gate A B)
    (f : (i : I) → Gate (c.seq i) (E.seq B i)) (hf : c.Reps (E.base B) e (fun i => f i)) :
    L.Rep (fun i => push (f i) (xs i)) (push e x) :=
  hx.pushAt (E.base B) e f hf

end RepAt

lemma anchorAt (c : E.Cursor A) {ts : I → ℝ} {t}
    (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.RepAt c (fun i => anchor (Gs i) (c.seq i) (ts i)) (anchor G A t) :=
  (L.zeroAt c).warm ht

lemma anchor (A : Lab K) {ts : I → ℝ} {t}
    (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.Rep (fun i => anchor (Gs i) (E.seq A i) (ts i)) (anchor G A t) :=
  L.anchorAt (E.base A) ht

end GeoUL

end OAI.NumberTheory.Langlands.EN
