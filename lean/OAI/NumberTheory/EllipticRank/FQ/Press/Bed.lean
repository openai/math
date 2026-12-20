module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Slab
public import OAI.NumberTheory.EllipticRank.FQ.Press.Marginal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input}

@[internal] def beds (z : Input) : Obj.{1} := ★[F := z.f](Slab F.C.tokens.Sym)

/-- Timed source (`Slab` after transfer). -/
abbrev Bed (z : Input) : Type 1 := beds z

namespace Bed

@[internal] def stage (x : Bed z) : Stage z := ★(x.c)
@[internal] def start (x : Bed z) (i : x.stage.idx) : ℝˢ := ★(x.s i)
@[internal] def Clamp (x : Bed z) (H : ℝˢ) := ★(x.Clamp H)

structure Ready (x : Bed z) : Prop where
  sound : x.stage.Sound
  moderate : ∀ i, z.G.Mod (x.start i)

variable {x y : Bed z}

theorem Ready.bounds (h : x.Ready) : ∃ H, z.G.Mod H ∧ x.Clamp H := by
  have := h.sound.small
  obtain ⟨H,m,_,b⟩ := Legal.exists_mod_bound (by legal) h.moderate
  exact ⟨H,m,by standardize with b; exact b⟩

@[internal] def prod (x y : Bed z) : Bed z := ★(x.prod y)

theorem stage_prod (x y : Bed z) :
    (x.prod y).stage = x.stage.prod y.stage := by standardize; rfl

theorem Ready.prod (hx : x.Ready) (hy : y.Ready) : (x.prod y).Ready := by
  refine ⟨by rw [stage_prod]; exact hx.sound.prod hy.sound, fun i => ?_⟩
  have : (∃ j, (x.prod y).start i = x.start j) ∨ ∃ j, (x.prod y).start i = y.start j := by
    standardize; cases i; exact .inl ⟨_,rfl⟩; exact .inr ⟨_,rfl⟩
  rcases this with ⟨j,e⟩|⟨j,e⟩
  · rw [e]; exact hx.moderate _
  · rw [e]; exact hy.moderate _

@[internal] def late (x : Bed z) (d : ℝˢ) : Bed z := ★(x.late d)

theorem stage_late (x : Bed z) (d) : (x.late d).stage = x.stage := by standardize; rfl

theorem Ready.late (h : x.Ready) {d} (hd : z.G.Mod d) : (x.late d).Ready := by
  refine ⟨by rw [stage_late]; exact h.sound, fun i => ?_⟩
  obtain ⟨j,e⟩ : ∃ j, (x.late d).start i = x.start j + d := by standardize; exact ⟨_,rfl⟩
  rw [e]; exact (h.moderate _).add hd

variable {I : Obj.{0}} [hi : HFinite I]

@[internal] def pi (x : I ⟶ᵢ beds z) : Bed z :=
  ★(letI := @Fintype.ofFinite I hi; Slab.pi x)
@[internal] def stages (x : I ⟶ᵢ beds z) : I ⟶ᵢ contexts z :=
  ★(fun i => (x i).c)

theorem stage_pi (x : I ⟶ᵢ beds z) :
    (pi x).stage = Stage.pi (stages x) := by standardize; rfl

omit hi in
theorem stages_apply (x : I ⟶ᵢ beds z) (i : I) :
    stages x i = stage (x i) := by standardize; rfl

variable [z.G.Small I]

theorem Ready.pi {x : I ⟶ᵢ beds z} (h : ∀ i, Ready (x i)) :
    (pi x).Ready := by
  constructor
  · rw [stage_pi]; exact .pi (fun i => by rw [stages_apply]; exact (h i).sound)
  · intro j
    obtain ⟨i,k,e⟩ : ∃ i k, (Bed.pi x).start j = start (x i) k := by
      standardize; exact ⟨j.1,j.2,rfl⟩
    rw [e]; exact (h i).moderate _

variable (ω : Oracle.Eye)

abbrev rate (x : Bed z) := x.stage.rate ω

theorem rate_late (x : Bed z) (d) : (x.late d).rate ω = x.rate ω := by
  rw [rate,stage_late]

theorem rate_prod (hx : x.Ready) (hy : y.Ready) :
    (x.prod y).rate ω = x.rate ω + y.rate ω := by
  rw [rate,stage_prod]; exact hx.sound.rate_prod _ hy.sound

theorem rate_pi {x : I ⟶ᵢ beds z} (h : ∀ i, Ready (x i)) :
    (pi x).rate ω = Scale.sum (fun i => rate ω (x i)) := by
  rw [rate,stage_pi,Stage.Sound.rate_pi ω (fun i => by rw [stages_apply]; exact (h i).sound)]
  simp [rate,stages_apply]
