module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Slope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Caption
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Validation.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Moorings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Core


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra

open Abelian Laurent Ports Samples

set_option autoImplicit false

/-! ## Classical data -/

/-- Grounding: choices of period rings etc., and
the reference coefficient X (Tate squared). -/
structure Grounding (M : Menu) where
  a : Atlas
  link : a.j = M.j
  F (p : Nat.Primes) : Fontaine p (a.zeta p)
  X : M.Primary
  ready (S) : M.entry S X
  k : (M.repr X.obj).ι
  only (i) : i = k
  action (p g) : (M.repr X.obj).act p g k k = Samples.cyclo p g ^ 2

abbrev Grounding.tag {M : Menu} (b : Grounding M) (S) : M.Entries S :=
  ⟨b.X, b.ready S⟩

/-- Lie basis and period coordinates. -/
structure Labels {M : Menu} (b : Grounding M)
    {Y : Points ℚ} {V : Profile} (t : Betti V M.j Y) where
  n : ℕ
  e : Y.LieBasis n
  per : Matrix (Fin n) V.ι ℂ
  col (p) : Fin n → V.ι → (b.F p).D
  arch : ArchTag t e per
  low (p) : Treasury.Low b.a V p n
  kum (p i) : ∃ u, KummerTag t b.a (b.F p) (e.b i) (col p i) u

/-! ## Arithmetic isomorphisms at a puncture set

Use a record from the archive. Dial chooses a numbered axis and an interval.
-/

variable {R : Machine} {K : Sky R.L} {S : Finset Nat.Primes}

abbrev Dial.cal (d : Dial) (r : Record R K S) :=
  r.e _ (d.live K)

/-- Arithmetic comparison on the reference page (lamp);
including both arch calibration and p-adic second jet action. -/
structure Reference (Ω : Grain R.C.R) (b : Grounding R.M) (r : Record R K S) (d : Dial) where
  page : Span R.C.R
  fits : Validation d r.s r.i (b.tag S) page
  lamp : Lamp page
  sound : lamp.Sound Ω ((Real.exp d.hi - Real.exp d.lo) / K.b)
  pitch : lamp.Sloped d.lo d.hi
  jet (p) : JetAction (b.F p) lamp.s lamp.α
  sectors (U) : Shadows b.a lamp U
    (fits.arch fits (d.cal r) b.k b.k U)

/-- Arithmetic comparison for Y (lyra).
V is the based realization of Y; t is its Betti marking. -/
structure Reading {Ω : Grain R.C.R} {b : Grounding R.M} {r : Record R K S} {d : Dial}
    (q : Reference Ω b r d) {Y : Points ℚ} (V : R.M.Entries S)
    {t : Betti (R.M.systemOf V) R.M.j Y} (v : Labels b t) where
  page : Span R.C.R
  fits : Validation d r.s r.i V page
  lyra : Lyra q.lamp page (Fin v.n)
  sound : lyra.Sound
  pitch : lyra.Sloped d.lo d.hi
  arch (i) : Soundings b.a lyra (v.per.col i)
    (q.fits.arch fits (d.cal r) b.k i ⊤)
  fin (p) : Caption (R.M.systemOf V) (R.M.repr b.X.obj) b.k
    lyra (q.jet p) (v.col p)
    (fits.fin q.fits (d.cal r) p)

/-! ## Result -/

/-- We can choose reference and Lie markings. For every puncture set and dial,
we have the reference arithmetic comparison; and a reading for each split semiabelian Y
over ℚ which is ready at the puncture set.

Use with the Ports `Foundation`; in particular, valid iff split semiabelian.
Readiness automatic after raising the puncture set sufficiently. -/
def Result (R : Machine) (H : Archive R) (P : Pantry R.M) (m : P.Moorings R) : Prop :=
  ∃ (b : Grounding R.M)
    (v : ∀ Y (y : P.valid Y), Labels b (m.betti Y y)),
  ∀ S (hs : Guard S) d, ∃ q : Reference H.Ω b (H.recd S hs) d,
    ∀ Y (y : P.valid Y) (h : P.ready S Y y),
    Nonempty (Reading q (P.tag S Y y h) (v Y y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
