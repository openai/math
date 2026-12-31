module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Report
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pilot

/-! Stage near-local data: the p-disk solver meets the Lab pilot. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open BKF Lab Gauge

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop}
  {k : Kit p I}

/-- A Pilot is on decoded columns (scalar caps). This witness only refers to
the pilot data used by the p-disk solver, not the period formula. -/
structure Setlist (g : Q.Cool ok) (G : Pilot A.E.R k Q.J) where
  voice : Q.Voice g.near
  back (e) : Module.End A.E.R (Q.bank g.near (Q.y e))
  σ (e) : Q.bank g.near (Q.tipB e) →ₗ[A.E.R] Q.bank g.near (Q.vx e.x)
  sing (x) : Q.bank g.near (Q.vx x) ≃ₗ[A.E.R] G.X x
  play (e) : Q.bank g.near (Q.y e) ≃ₗ[A.E.R] G.Y e

variable {g : Q.Cool ok} {G : Pilot A.E.R k Q.J}

abbrev Cool.dualLeg (g : Q.Cool ok) (e) :=
  Q.tip g.near e ∘ₗ Q.beta g.near e

namespace Setlist

variable (d : Panel p) (s : Setlist g G)


structure Active : Prop where
  high_ok : ∀ i ∈ d.treble k.w, 2 ≤ i
  low_ok : ∀ i ∈ d.bass k.w, ∃ j : ℕ, i = p^j

  vertex (i) :
    (Q.staffGauge g.near _).DepthZ (Q.line g.near _) (s.voice.x i)
  edge (e) :
    (Q.staffGauge g.near _).DepthZ (Q.line g.near _) (s.voice.y e)
  tip (e) :
    (Q.staffGauge g.near _).DepthZ (Q.line g.near _) (s.voice.c e)

  dual (e) :
    (Q.staffGauge g.near _).Gain (Q.staffGauge g.near _) 0 (s.σ e)
  left (e t) :
    s.σ e (g.dualLeg e t) = high p (s.voice.x e.x) (d.treble k.w) t
  right (e t) :
    g.dualLeg e (s.σ e t) = high p (s.voice.c e) (d.treble k.w) t
  comm_σ (e t) :
    s.σ e (s.voice.c e t) = s.voice.x e.x (s.σ e t)
  comm_r (e t) :
    Q.sendX g.near e (s.voice.x e.x t) = s.voice.y e (Q.sendX g.near e t)
  comm_π (e t) :
    g.project g.near e (s.voice.y e t) = s.voice.c e (g.project g.near e t)
  comm_t (e t) :
    g.sendY g.near e (s.voice.x e.y t) = s.back e (g.sendY g.near e t)
  comm_z (e t) :
    s.back e (s.voice.y e t) = s.voice.y e (s.back e t)
  gain (e) :
    (Q.staffGauge g.near _).Gain (Q.staffGauge g.near _) 0 (s.back e)

  speed (e) (n : ℕ) (t) : g.sendY g.near e ((s.voice.x e.y ^ n) t) ∈
    LinearMap.range (s.voice.y e ^
      (n+((d.bass k.w).length+1+(d.treble k.w).length)))
  reflect (e n t) :
    Q.entry g.near e t ∈ Q.line g.near _ n → t ∈ Q.line g.near _ n

structure Matches : Prop where
  gauge (i) :
    (Q.staffGauge g.near _).IsoBall (G.g i) (s.sing i).toLinearMap
  x (i t) :
    s.sing i (s.voice.x i t) = G.z d i (s.sing i t)
  y (e t) :
    s.play e (s.voice.y e t) = G.zx d e (s.play e t)
  z (e t) :
    s.play e (s.back e t) = G.zy d e (s.play e t)
  diff (e : Edge Q.J) (x y) :
    s.play e (g.sendY g.near e y - Q.sendX g.near e x) =
      G.diff d e (s.sing e.x x) (s.sing e.y y)
  restore (i t) :
    t ∈ LinearMap.range (Q.restored g.near i) ↔ s.sing i t ∈ LinearMap.range (G.v0 d i)
  span (e t) :
    t ∈ Q.exposed g.near e ↔
      s.play e t ∈ LinearMap.range (G.r0 d e) ⊔ LinearMap.range (G.t0 d e)
  enter (e t) :
    t ∈ LinearMap.range (Q.entry g.near e) ↔ s.play e t ∈ LinearMap.range (G.r d e)


variable (a : G.Iris)

/-- Target parameters. Definitionally Pilot.T. -/
abbrev audience (G : Pilot A.E.R k Q.J) : Ob A.E.R := Ob.pi fun _ : k.Pos => G.nom

/-- Report obtained by pulling the Lab data into actual caps. -/
def showtime : Report g (audience G) where
  near :=
    { vertex := fun x => (a.N x).comap (s.sing x).toLinearMap
      edge := fun e => (a.O e).comap (s.play e).toLinearMap }
  period e := (s.play e).symm.toLinearMap ∘ₗ a.β e

lemma play_period (e t) :
    s.play e ((s.showtime a).period e t) = a.β e t :=
  (s.play e).apply_symm_apply _

end Setlist

end Bench

/-- Seam between Lab data and disk engine. -/
def Showtime : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
    {k : Kit p I} {G : Pilot A.E.R k Q.J} {d : Panel p} {s : Bench.Setlist g G} {a : G.Iris},
    s.Active d → s.Matches d → Pilot.Reads d a →
    (s.showtime a).Works ∧ (k.Tate → (s.showtime a).Strict)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
