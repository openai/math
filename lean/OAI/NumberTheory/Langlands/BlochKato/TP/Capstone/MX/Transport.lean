module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Stroke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.SwellRow
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Script

/-!
# Single-edge transport

See `Conduct` for the claim of action by intertwiners.
Here we get this action assuming that we can carry out one
test-level comparison:

* The comparison hypothesis `Tested` is that `M` respects the
  digit match, in suitable cascades across the epochs of
  `Service.audit`. Matrix action here is on coordinates in
  **each** row of a batch (`Swells`); we ask that if there's
  a match on an edge with appropriate bounds and depth
  conditions, then it survives this action.
* The `blow` tests from `Cascade` are compatible with
  the matrix action `stroke` on the actual ports:
  see `blow_swells`.
* Thus if we have an equation on a bounded pair of ports, bring
  them into the test using `Service.authentic`, hit the test
  data with `M`, get back using `Service.audit`.
* `Service.horizontal_local` lets us reduce general tame
  to bounded. We have thus obtained horizontal compatibility.
  Combine with `playsThrough` to finish.

`ConductClosure` supplies the test-level comparison using
`Crossing`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real

-- Speed up scalar action search on the subtype.
private local instance tameSMul {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
    (P : ACloud E V) : SMul E.R P.tame := inferInstance

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)
  (d : Desk K) {I J : Type} [Fintype I] [Fintype J]
  (r : Echo.Radar K I) (s : Echo.Radar K J) (M : Matrix J I ℝ)

open Filter Scale Concerto Amp

section
variable {epochIndex : Unit} [epoch : Epoch epochIndex]
  (Ω : Zoom T.target)

def PlaysTest
    (F : Cascade (d.concerto B T r) Ω seats)
    (G : Cascade (d.concerto B T s) Ω seats) : Prop :=
  let C := d.concerto B T r
  ∀ {x y} {e : ℕ → C.Edge x y} {k},
    (d.tactus B T r).Drive e k →
    ∀ {a b u v},
      Swells Ω theater (fun n => B.cloud T (d.page x (k n))) M a u →
      Swells Ω theater (fun n => B.cloud T (d.page y (C.later e k n))) M b v →
      C.Low room a → C.Low room b → F.Resonates e k a b → G.Resonates e k u v

/-- `blow`ing before/after matrix action gives batches related by
that matrix on the rows. -/
theorem blow_swells (z : X.Level) (x) (u : (port B T d r z x).tame)
    (k : ℕ → ℕ) (m : Fork Ω seats) :
    Swells Ω theater (fun n => B.cloud T (d.page x (k n))) M
      (blow (C := d.concerto B T r) (x := x) m u.val k).val
      (blow (C := d.concerto B T s) (x := x) m (stroke B T d r s M z x u).val k).val := by
  let f := stroke B T d r s M z x
  refine (Track.test₂
    (blow (C := d.concerto B T r) (x := x) m u.val k)
    (blow (C := d.concerto B T s) (x := x) m (f u).val k)
    (fun p => Swell (B.cloud T (d.page x (k p.n))) M)).mpr (.of_forall ?_)
  intro p
  rw [blow_at, blow_at]
  let a := T.target.of (m p)
  refine ⟨notes B T d r z x (a • u) (k p.n),rfl,?_⟩
  have h : notes B T d s z x (a • f u) (k p.n) =
      mix M (notes B T d r z x (a • u) (k p.n)) := by
    rw [← f.map_smul]
    exact stroke_tuning B T d r s M z x _ _
  rw [← h]
  rfl

end

/-- Test-level compatibility, epoch by epoch. -/
def Tested : Prop :=
  ∀ {e} [Epoch e], ∃ Ω F G,
    PlaysTest B T d r s M Ω F G ∧
    F.Flowing (d.tactus B T r) ∧ G.Flowing (d.tactus B T s)

private abbrev thin {z : X.Level} (t : z.tiny) : Band where
  v := z.w
  one := by obtain ⟨b,e⟩ := X.Level.band t; rw [← e]; exact b.one
  mono := by obtain ⟨b,e⟩ := X.Level.band t; rw [← e]; exact b.mono
  mild := by obtain ⟨b,e⟩ := X.Level.band t; rw [← e]; exact b.mild
  covers := by obtain ⟨b,e⟩ := X.Level.band t; rw [← e]; exact b.covers

private def Synced (z : X.Level) (x y : ℕ) (l : Label K)
    (u : (port B T d r z x).tame) (v : (port B T d r z y).tame) : Prop :=
  (d.orchestra B T r).Eqn x y l u.val v.val ∧
  ∃ a, u.val ∈ (port B T d r z x).ball a ∧ v.val ∈ (port B T d r z y).ball a

variable {B T d r s M} {z : X.Level} {x y : ℕ} {l : Label K}

private theorem eqn_iff (src : (d.tactus B T r).Service) (tiny : z.tiny)
    (ne : x ≠ y) (ok : l.Valid) (u : (port B T d r z x).tame) (v : (port B T d r z y).tame) :
    (d.orchestra B T r).Eqn x y l u.val v.val ↔
      ∀ᶠ m in free T.target, Synced B T d r z x y l (T.target.of m • u) (T.target.of m • v) :=
  src.horizontal_local (thin tiny) (x := x) (y := y) (a := l) ⟨ne,ok⟩ u.property v.property

variable (src : (d.tactus B T r).Service) (dst : (d.tactus B T s).Service)

include src dst

private theorem Synced.map (test : Tested B T d r s M)
    (tiny : z.tiny) (ne : x ≠ y) (ok : l.Valid)
    {u v} (h : Synced B T d r z x y l u v) :
    Synced B T d s z x y l (stroke B T d r s M z x u) (stroke B T d r s M z y v) := by
  obtain ⟨eqn,_,hu,hv⟩ := h
  obtain ⟨p,hp⟩ := stroke_ball B T d r s M z x _ u hu
  obtain ⟨q,hq⟩ := stroke_ball B T d r s M z y _ v hv
  have fu := (port B T d s z x).mono (le_max_left p q) hp
  have fv := (port B T d s z y).mono (le_max_right p q) hq
  refine ⟨dst.audit (thin tiny) (x := x) (y := y) (a := l) ⟨ne,ok⟩ fu fv ?_, _,fu,fv⟩
  intro e _
  obtain ⟨Ω,F,G,play,f,g⟩ := test (e := e)
  refine ⟨Ω,G,g,?_⟩
  intro k probe m
  have lawful : (d.tactus B T r).OK (x := x) (y := y) l := ⟨ne,ok⟩
  have c := src.steady.covered (thin tiny) lawful probe
  refine play c.drive
    (blow_swells B T d r s M Ω z x u k m)
    (blow_swells B T d r s M Ω z y v _ m)
    ?_ ?_
    ((src.authentic f (thin tiny) lawful hu hv eqn).beep probe m)
  · exact (blow_low (C := d.concerto B T r) m (thin tiny) hu c.root).relax
  · exact (blow_low (C := d.concerto B T r) m (thin tiny) hv c.leaf).relax

theorem carries (test : Tested B T d r s M) (tiny : z.tiny) :
    Carries B T d r s M z := by
  intro x y ne l ok u v h
  apply (eqn_iff dst tiny ne ok _ _).mpr
  filter_upwards [(eqn_iff src tiny ne ok u v).mp h] with m hm
  rw [← map_smul, ← map_smul]
  exact Synced.map src dst test tiny ne ok hm

omit dst in
theorem prepped : Prepped B T d r :=
  fun A => src.sharp slow A (src.steady.genuine _)

theorem transport (test : Tested B T d r s M) :
    PlaysThrough B T d r s M :=
  playsThrough B T d r s M (prepped src) (prepped dst) (fun _ => carries src dst test)

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
