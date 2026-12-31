module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Twinned
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Braid

/-!
# Extract the high-width section diagram
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio Scale Filter Duo

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}
variable {T : Zoom E} {L : Fabric T.target.R (Paint K)}
    {D D' : Day K E} {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}
    {q : Floor K} {S : Finset (Place ℚ)} {k C : ℝ} {y : ℕ}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma ne {x z B s t} (l : Boom.Legal q x (.edge z B s t)) : x ≠ z := by
  cases l
  assumption

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma diagram {W : Set (Paint K)} {bad} {g : Clove K (q.b y)}
    (u : ∀ {b x c J d}, High q y bad W C b x c J d →
      Nonempty (Braid M M' S k g x y c J d)) :
    Nonempty (Diagram T D D' S k (High q y bad W C) 0) := by
  exact ⟨{
    iso h := (u h).some.iso
    iso_grow h h' := (u h').some.grow_eq (u h).some
    iso_raise h h' := (u h').some.raise (u h).some
    iso_inlay h h' := (u h').some.inlay_eq (u h).some (Set.empty_subset _)
    iso_move h h' visa sub := by
      rcases visa with ⟨a,b,c,d,e,rfl⟩
      exact (u h').some.move (u h).some ⟨_,_,_,_,a,c⟩ b
        ⟨h.pos.le,d,e⟩ (ne h'.legal) sub
  }⟩

lemma twinned (pos : 0 < q.b y)
    (h : ∀ᶠ k in atTop, ∀ᶠ C in atTop, Pairing M M' q S k C) :
    Twinned T q D D' S y := by
  filter_upwards [h] with k e
  obtain ⟨C,p,nn⟩ := (e.and (eventually_ge_atTop 0)).exists
  obtain ⟨g⟩ := clove_exists (K:=K) pos
  refine ⟨C,nn,?_⟩
  intro W c rect zero
  choose ex count good using (fun x d => p.braid g pos x y d)
  refine ⟨⋃ x, ⋃ d ∈ W, ex x d, Set.countable_iUnion (fun x =>
    c.biUnion (fun d _ => count x d)),
    diagram (M:=M) (M':=M') (g:=g) ?_⟩
  intro b x t J d a
  rw [a.cuts]
  refine good x d a.pos (fun m => a.reg (Set.mem_iUnion.mpr ⟨x,
    Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨a.mem,m⟩⟩⟩)) ?_ a.space
  have eq : d = Studio.rect d.1 := Prod.ext rfl (rect d a.mem)
  unfold Floor.w
  rw [eq,Bed.w_rect,zero d a.mem,map_zero,add_zero]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
