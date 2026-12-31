module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Lanes

/-! Setlist assembler from the frame and duality conditions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Lab Gauge

section
variable {R : Type} [Ring R]
  {X : Type} [AddCommGroup X] [Module R X]
    {Y : Type} [AddCommGroup Y] [Module R Y]

lemma frames_symm (i : X ≃ₗ[R] Y) (z : Module.End R Y) :
    Frames i i (framed i.symm i.symm z) z := by
  intro x
  simp [framed]

end

open Studio CMP BKF

def tempoCost {p : ℕ} [Fact p.Prime] (d : Panel p) (w : ℕ) :=
  (d.bass w).length+1+(d.treble w).length

namespace Bench

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {Q : Bench A p I} {ok : Holes → Holes → Prop}
  {k : Kit p I}
  {g : Q.Cool ok} (G : Pilot A.E.R k Q.J)
  (d : Panel p)
  {a b : ℝ}
  (v : Q.Voice g.near)
  (sing : ∀ i, Q.bank g.near (Q.vx i) ≃ₗ[A.E.R] G.X i)
  (play : ∀ e, Q.bank g.near (Q.y e) ≃ₗ[A.E.R] G.Y e)

local notation "U" => Q.staffGauge g.near
local notation "V" => Q.line g.near

def eastNear (g : Q.Cool ok) (e : Edge Q.J) := (((Q.east e Q.cold).tail g.near.u e.x).L p)
def westNear (g : Q.Cool ok) (e : Edge Q.J) := (((Q.west e Q.cold Q.cold).tail g.near.u e.x).L p)


variable (a b)

structure Acoustics : Prop where
  vx (i) : Frames (sing i) (sing i) (v.x i) (G.z d i)
  vy (e : Edge Q.J) : Frames (play e) (play e) (v.y e) (G.zx d e)
  iso (i) : (U _).IsoBall (G.g i) (sing i).toLinearMap
  stable (e : Edge Q.J) : ∃ B, (U _).IsoBall B (play e).toLinearMap ∧ B.Gain B 0 (G.zy d e)
  echoX (e : Edge Q.J) : Echoes (G.z d e.x) (G.zx d e) (G.r d e ∘ₗ across (G.vx e))
  echoY (e : Edge Q.J) : Echoes (G.z d e.y) (G.zy d e) (G.move e ∘ₗ across (G.vy e))
  echoZ (e : Edge Q.J) : Echoes (G.zx d e) (G.zx d e) (G.zy d e)

  sendX (e : Edge Q.J) : Frames (sing e.x) (play e) (Q.sendX g.near e) (G.r d e ∘ₗ across (G.vx e))
  sendY (e : Edge Q.J) : Frames (sing e.y) (play e) (g.sendY g.near e) (G.move e ∘ₗ across (G.vy e))
  entry (e : Edge Q.J) : ∃ i, Frames i (play e) (Q.entry g.near e) (G.r d e)
  east (e : Edge Q.J) : ∃ i, Frames i (play e) (eastNear g e) (G.r0 d e)
  west (e : Edge Q.J) : ∃ i, Frames i (play e) (westNear g e) (G.t0 d e)
  restored (x) : ∃ i, Frames i (sing x) (Q.restored g.near x) (G.v0 d x)

  high_ok : ∀ i ∈ d.treble k.w, 2 ≤ i
  low_ok : ∀ i ∈ d.bass k.w, ∃ j : ℕ, i = p^j

  vertex (i) : (U _).DepthZ (V _) (v.x i)
  edge (e : Edge Q.J) : (U _).DepthZ (V _) (v.y e)
  tip (e : Edge Q.J) : (U _).DepthZ (V _) (v.c e)
  stile (e : Edge Q.J) : Stile (d.treble k.w) (U _) (U _) (v.x e.x) (v.c e) (g.dualLeg e)
  project (e : Edge Q.J) : Echoes (v.y e) (v.c e) (g.project g.near e)
  reflect (e n t) : Q.entry g.near e t ∈ V _ n → t ∈ V _ n

  up (i) : Climb ((Q.vx i).deep p Q.cold g.near.u) (v.x i) a b
  over (e : Edge Q.J) : Climb ((Q.y e).deep p Q.cold g.near.u) (v.y e) a b
  ratio : b ≤ (4*p)*a
  tempo : tempoCost d k.w * b ≤ (4*p-1)*Q.D

variable {G d a b v sing play}

lemma Acoustics.encore (h : Acoustics G d a b v sing play) :
    ∃ s : Setlist g G, s.Active d ∧ s.Matches d ∧ s.play = play ∧ s.sing = sing := by
  choose σ hσ using h.stile
  let back := fun e => framed (play e).symm (play e).symm (G.zy d e)
  have f e : Frames (play e) (play e) (back e) (G.zy d e) := frames_symm _ _
  refine ⟨⟨v,back,σ,sing,play⟩, ?_, ?_,rfl,rfl⟩
  · exact {
      high_ok := h.high_ok
      low_ok := h.low_ok
      vertex := h.vertex
      edge := h.edge
      tip := h.tip
      dual := fun e => (hσ e).1
      left := fun e => (hσ e).2.1
      right := fun e => (hσ e).2.2.1

      comm_σ := fun e => (hσ e).2.2.2
      comm_r := fun e => (h.sendX e).echoes (h.vx _) (h.vy _) (h.echoX e)
      comm_π := h.project
      comm_t := fun e => (h.sendY e).echoes (h.vx _) (f e) (h.echoY e)
      comm_z := fun e => (f e).echoes (h.vy _) (h.vy _) (h.echoZ e)
      gain := fun e => by
        obtain ⟨_,i,b⟩ := h.stable e
        exact (f e).gain i i b
      speed := fun e =>
        (g.gains_sendY g.near e).speed (h.up _) (h.over _) h.ratio _ h.tempo
      reflect := h.reflect }
  · exact {
      gauge := h.iso
      x := h.vx
      y := h.vy
      z := f
      diff := fun e x y => by
        change play e _ = _
        rw [map_sub,h.sendY e y,h.sendX e x]
        rfl
      restore := fun i => (h.restored i).choose_spec.range
      span := fun e => (h.east e).choose_spec.sup (h.west e).choose_spec
      enter := fun e => (h.entry e).choose_spec.range }

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
