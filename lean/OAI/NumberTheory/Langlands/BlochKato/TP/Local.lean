module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Mooring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Temperature

/-!
# Temperature cabins & incidence

Local experiment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Filter
open scoped NNReal

namespace Concerto

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
  (U : Zoom E) (S : Finset ℕ) (t : C.Test)
  {x y : ℕ}

/-- Project temperatures of solutions to one cabin. -/
def tagCabin (x) : (C.hall S t).Temp U →ₗ[U.target.R] (C.tune x).Temp U :=
  (C.hall S t).tmap U _ (C.hallTag S t x)

/-- A tie for an edge test: lifts to representatives
satisfying the test. -/
def Tie (e : C.Edge x y)
    (a : (C.tune x).Temp U) (b : (C.tune y).Temp U) : Prop :=
  ∃ (u : (C.tune x).warm U) (v : (C.tune y).warm U),
    (C.tune x).pack U u = a ∧ (C.tune y).pack U v = b ∧
    ∀ᶠ ω in U.env, C.Horizontal e (U.rep u.val ω) (U.rep v.val ω)

variable {C S t}

lemma Ready.tag_tie (h : C.Ready S t) (hx : x ∈ S) (hy : y ∈ S) {e : C.Edge x y}
    (he : e ∈ t x y) (z : (C.hall S t).Temp U) :
    C.Tie U e (C.tagCabin U S t x z) (C.tagCabin U S t y z) := by
  obtain ⟨u, rfl⟩ := (C.hall S t).pack_surjective U z
  let A := C.hall S t
  refine ⟨A.wmap U _ (C.hallTag S t x) u, A.wmap U _ (C.hallTag S t y) u,
    rfl, rfl, ?_⟩
  filter_upwards [A.rep_wmap U _ (C.hallTag S t x) u, A.rep_wmap U _ (C.hallTag S t y) u]
    with _ ⟨g, a⟩ ⟨_, b⟩
  rw [a, b]
  exact (h.tame.mp g).2.2 x hx y hy e he

lemma Ready.tag_out (h : C.Ready S t) (hx : x ∉ S) (z : (C.hall S t).Temp U) :
    C.tagCabin U S t x z = 0 := by
  have ht : C.hallTag S t x = 0 :=
    LinearMap.ext fun u ↦ Subtype.ext ((h.tame.mp u.property).2.1 x hx)
  rw [tagCabin, ht, ACloud.tmap_zero, LinearMap.zero_apply]

end Concerto

namespace Gait.Desk

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (r : Echo.Radar K J)

local notation "canticleLocal" => d.concerto B T r

/-- Through this stamp (a fixed-depth prefix, in the application). -/
abbrev prefixBox (J : Type) [Fintype J] (x : ℕ) (u : Pole K) :=
  ACloud.pi fun _ : J ↦ B.cloud T (d.pad x u)

/-- Correct reading through this stamp. -/
def ReadsPrefix (x : ℕ) (u : Pole K) (f : ((canticleLocal).tune x).tame →ₗ[T.target.R]
    (d.prefixBox B T J x u).tame) : Prop :=
  ∀ k, u ≤ d.run k → ∀ z j,
    (f z).val j = d.slicer (B.cut T) x u (d.run k) (z.val k j)

open Classical in
/-- Reading through this stamp; see `prefixRead_reads` in `Gait.Desk.Prefix`. -/
def prefixRead (x : ℕ) (u : Pole K) :
    ((canticleLocal).tune x).tame →ₗ[T.target.R] (d.prefixBox B T J x u).tame :=
  if h : ∃ f, d.ReadsPrefix B T r x u f then h.choose else 0

def preview (Ω : Zoom T.target) (x : ℕ) (u : Pole K) :=
  ((canticleLocal).tune x).tmap Ω (d.prefixBox B T J x u) (d.prefixRead B T r x u)

/-- Actual data of the Arch experiment. Boxes and readings use stamps
for fixed depths at least `d.width x`. -/
def moor (A : Finset ℕ) (Ω : Zoom T.target) :
    Palace.Mooring Ω.target (Seam K) (((d.orchestra B T r).auditorium A).Temp Ω) where
  cabin x := Ob.of _ (((canticleLocal).tune x).Temp Ω)
  tag := (canticleLocal).tagCabin Ω A (tests 0.06)
  tie x y e a b :=
    ∃ l : Label K, l.Valid ∧ l.e = turn e ∧ (canticleLocal).Tie (x := y) (y := x) Ω l b a
  box x t := Ob.of _ ((d.prefixBox B T J x (d.tub x t)).Temp Ω)
  through x t := d.preview B T r Ω x (d.tub x t)

end Gait.Desk

end OAI.NumberTheory.Langlands.BlochKato.TP
