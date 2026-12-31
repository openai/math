module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Regalia
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Fired
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Offset
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Quartz
import OAI.NumberTheory.Langlands.BlochKato.TP.CrownPrism

/-!
# Rosettes of victory

Sharpen the baseline recovery to the native point. The actual quotient
by invisibility, and actual isomorphisms!
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio Scale CX REC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime] {A : Aura K} {S : Finset CMP.VPlace}

section

variable {I : Batch} {E : Point} {F : Fabric E.R (HD I K)}
  {J : Type} [Fintype J] {D : Shift (HD I K)}
  {η : ℝ} {B : Set ℕ} {M : Roll F J} {s : F.Spin}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma clear_of_dot {x : ℕ}
    (st : ∀ d : ℝ, E.Stone (s.dot ∅ (glimpse S D x d) 1)) :
    (REC.gaze x : Gaze E (Volume S η B M s D)).Clear := by
  intro d
  let P := s.dot ∅ (glimpse S D x d) 1
  let f : Volume S η B M s D →ₗ[E.R] J → P :=
    LinearMap.pi fun j ↦ (LinearMap.proj j ∘ₗ view x d).codRestrict P fun u ↦
      (s.dots_up ∅ (seen S D x d) 1).maps (u.fair.dot x 6 j)
  refine ⟨Ob.of _ (J → P), f, Point.Stone.pi fun _ ↦ st d, ?_⟩
  rw [gaze_ker]
  ext u
  exact ⟨fun h ↦ funext fun j ↦ congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp h) j),
    fun h ↦ funext fun j ↦ Subtype.ext (congrFun (LinearMap.mem_ker.mp h) j)⟩

variable {h : A.Sound R} {l : LieQuotient K}

theorem Orb.clear_width (f : Orb h l S) (v : Rotor K p J)
    {w : Poles K} (hw : Warm A.b w) (x : ℕ) :
    (REC.gaze x : Gaze A.Z (Volume S η B (f.fleet.roll v) f.spin (offset f.I w))).Clear :=
  clear_of_dot (fun d ↦ h.quartz f.I hw S x d 0)

theorem Orb.clear (f : Orb h l S) (a : Axes A.b) (v : Rotor K p J) :
    (f.gaze a v).Clear := by
  have c x : (f.eye a v x).Clear := by
    have h' := f.clear_width (η := 0.06) (B := a.J) v (warm_zero A.D.pos) x
    rw [offset_zero] at h'
    exact h'
  exact (c a.x).duo (c a.y)

end

variable {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {e : Court A.S} {z : Zenith R c.χ A e} {tr : Routes c S}
  {a : Axes A.b} {f : Orb z.sound c.q S} {d₀ : Dress e tr}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {m : I → Mode c J} {r : ℕ}

theorem Triumph.rosettes {acute : Prop} (t : Triumph acute r m z tr a f d₀) :
    ∃ L : I → A.Lamp,
      (f.gaze a c.R).Crystal (∀ i, (L i).Rack (m i).C) (total m) ∧
        ∀ i, (f.gaze a (m i).R).Crystal ((L i).Rack (m i).C) (4 * (m i).order) := by
  obtain ⟨L, pkt, each⟩ := t.seals
  have s i := (L i).rack_stone z.lights.stage (m i).C
  exact ⟨L, pkt.crystal (f.clear a _) (Point.Stone.pi s),
    fun i ↦ (each i).crystal (f.clear a _) (s i)⟩

theorem Triumph.victory (t : Triumph True r m z tr a f d₀) :
    (d₀.main.gallery A.T a).Victory (f.gaze a c.R) Δ r (total m) :=
  t.prize.victory (f.clear a _) (d₀.main.fired A.T a)

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
