module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Timbre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ActorBasic

/-!
# Comparing the spec vocabulary with actors and consoles
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {L : Levels} {W : Windows p (len : C → ℝ) L}
  {M : Type} {k : Keys (Cp p) M W} {i : L.Index} {μ : M} {rev : Bool}
  {u : Pitch} {c : Console (Cp p) (End (W.V i)) u}

lemma tends_rank_iff {ι : Type*} {f : ι → End X} {l : Filter ι} {g : End X} :
    Tendsto (fun i => rank len (f i - g)) l (𝓝 0) ↔ Tendsto f l (𝓝 g) := by
  rw [tendsto_iff_dist_tendsto_zero (a := g)]; rfl

abbrev hear (A : Actor p X) : Action (timbre p) len X where
  time := A.time
  scalar := A.scalar
  commute := A.comm
  univ := A.time.univ
  strip := A.range
  inter := A.time.inter
  compl := A.time.compl
  fallback := A.time.not_measurable
  continuous _ h g := tends_rank_iff.mpr (A.countable h g)

abbrev Action.actor (a : Action (timbre p) len X) : Actor p X where
  time := ⟨a.time, a.fallback, a.univ, a.compl, a.inter⟩
  scalar := a.scalar
  range := a.strip
  countable _ h g := tends_rank_iff.mp (a.continuous _ h g)
  comm := a.commute

lemma actor_eval (a : Action (timbre p) len X) (x) :
    a.actor.eval x = a.sel x := by cases x <;> rfl

/-- A console supplying the marker's operations in both orientations. -/
structure Sounds (k : Keys (Cp p) M W) (i) (μ) (rev : Bool)
    (c : Console (Cp p) (End (W.V i)) u) : Prop where
  width : k.width μ = u.aperture
  direction : rev = c.rev
  proj (b I) : k.op i μ b (.freq I) = c.stereo.proj b I
  repl (b I a) : k.op i μ b (.taylor I a) = c.stereo.repl b a I

namespace Sounds
variable (h : Sounds k i μ rev c)
include h

lemma flip : Sounds k i μ (!rev) c.flip :=
  ⟨h.width, congrArg Bool.not h.direction, h.proj, h.repl⟩

lemma span {I} : In (k.width μ) I ↔ I ≤ u.span := by rw [h.width]; rfl

lemma freq (I) : k.op i μ rev (.freq I) = c.P I := by rw [h.proj,h.direction]; rfl
lemma taylor (I a) : k.op i μ rev (.taylor I a) = c.rewrite a I := by rw [h.repl,h.direction]; rfl
lemma jet (a d) : k.jet i μ rev a d = c.van a d := by
  change dead (k.op i μ rev (.taylor (left (k.width μ) d) a)) = _
  rw [h.width,h.taylor]; rfl
lemma H (I) : k.H i μ rev I = c.band I := by
  rw [Keys.H,h.jet,h.flip.jet,h.width,c.flip_van_zero,c.band_eq,inf_comm]

lemma mem (t) : k.op i μ rev t ∈ c.ring := by
  cases t with
  | freq _ => rw [h.freq]; exact c.P_mem _
  | taylor _ _ => rw [h.taylor]; exact c.rewrite_mem _ _

end Sounds

/-- Consoles supplying the elementary operations. -/
def SoundsAll (k : Keys (Cp p) M W) (i : L.Index) :=
  ∀ μ rev, ∃ (u : Pitch) (c : Console _ _ u), Sounds k i μ rev c

omit [Length C] in
lemma residue_eq :
    imageSubobject ((p : ℕ) • 𝟙 X) = Actor.residue p X := by
  change _ = imageSubobject _
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
