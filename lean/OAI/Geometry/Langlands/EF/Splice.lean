module

public import OAI.Geometry.Langlands.EF.World

/-!
# Splicing through rails

The `q^k` sites are placed near the origin on a regular grid. Each has
`2*k` old bundles of rails (alphabet `A` per bundle), to endpoints of
a coordinate frame. For each coordinate, the positive and negative
bundles together travel along the whole row in that coordinate direction,
one bundle in each half. Thus at every site `s`, for **each** of the
`q-1` other origins on the row, one bundle passes through. It's as if
`s` can borrow an additional identity tensor on alphabet `A^(q-1)`
between the west and east sides of the site.

See `OAI.Geometry.Langlands.EF.Splice.SpliceCost` for the rail price estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Splice

abbrev Site (k q : ℕ) := Fin k → Fin q

/-- Interior rail segments: axis direction, origin, cut (0 = after first site). -/
abbrev Hidden (k q : ℕ) := Fin k × Site k q × Fin (q-1)

variable {k q : ℕ} {A : Type}

/-- The cut (from 0 to q) touched by the axis at this site. -/
def cut (s : Site k q) (a : Axis k) : ℕ :=
  if a.2 then (s a.1).val else (s a.1).val + 1

/-- Enumeration of the sites other than j on a row. -/
def skip (j : Fin q) : Fin (q-1) ≃ {t : Fin q // t ≠ j} :=
  Fintype.equivOfCardEq (by simp)

section
variable (x : Axis k → Site k q → A) (z : Hidden k q → A)

/-- The rail at cut c along origin t's row. -/
def signal (i : Fin k) (t : Site k q) (c : ℕ) : A :=
  if hc : c = 0 then x (i,true) t
  else if hb : c < q then z (i,t,⟨c-1, by omega⟩)
  else x (i,false) t

/-- Site s, old rails. -/
def old (s : Site k q) (a : Axis k) : A :=
  signal x z a.1 s (cut s a)

/-- Site s, catalysts. -/
def catalyst (s : Site k q) (a : Axis k) (m : Fin (q-1)) : A :=
  signal x z a.1 (Function.update s a.1 (skip (s a.1) m).val) (cut s a)

end

/-- Tensor contraction through rail segments, connecting all site axes
to the exterior. Each site tensor has `q-1` candidates per axis
for catalyst bundles, in addition to the ordinary exterior rails. -/
def join {R : Type} [CommSemiring R]
    (T : Site k q → (Axis k → Fin (q-1) → A) → (Axis k → A) → R)
    (x : Axis k → Site k q → A) : R :=
  ∑ᶠ z : Hidden k q → A, ∏ s, T s (catalyst x z s) (old x z s)

end OAI.Geometry.Langlands.EF.Splice
