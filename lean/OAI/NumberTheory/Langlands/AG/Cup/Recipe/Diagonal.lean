module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Step
public import OAI.NumberTheory.Langlands.AG.Cup.Detailed
import OAI.NumberTheory.Langlands.AG.Cup.Use

/-!
# Diagonal argument for intersections

Assembly given an inductive swap theorem. We constructed a new
symmetric multilinear family satisfying all axioms except swap
from one satisfying all axioms except cuts. The output family cut
against the input. Given the swap theorem for the new family,
we simply iterate, starting from masses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe
open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y T : Space k} {G : GD O} {H : GD X} {I : GD Y} {J : GD T}
  {f : X ⟶ O} {g : Y ⟶ X} {F : Map I H g} {ls : List H.lineR}
variable {d m n : ℤ} {μ ν : Degree G d} {v w : Values O}
attribute [local instance]
  Kit.toChartDimAPI Kit.toECyAPI Kit.toCycleAPI Kit.toFlatAPI Kit.toEulerAPI
  Kit.toCarrierAPI Kit.toChernAPI Kit.toTotalChowAPI Kit.toEulerOnAPI Kit.toECyEulerAPI
  Kit.toSplitAPI

private def seed (ν : Degree G d) : Values O where
  app {_ n} _ f ls := if ls.length = 0 then Probe.single (ν.mass f) n else 0
  perm := by
    intros _ _ _ _ _ _ p _; rw [p.length_eq]
  add := by intros; simp
  smul := by intros; simp

private lemma seed_state (h : μ.Valid) (b : μ.Extends ν) :
    State μ ν (seed ν) where
  fresh := h.fresh
  extendsDegree := b
  nil := by intros; simp [seed]
  mass hx dx c := by
    simp [seed,b.eq ⟨hx.charted,dx,c,hx.stable⟩]
  off e := by simp [seed,Probe.single,Ne.symm e]
  vertical := by intros; rfl
  push := by
    intro _ _ _ _ _ I n hx dx hy dy hg F c ls _ z
    by_cases e : d = n
    · subst n; cases ls
      · simpa [seed] using b.push hx dx (I := I) ⟨hy,hg,_,c⟩ dy z
      · rfl
    · cases ls <;> simp [seed,Probe.single,e]
  nonneg := by
    intro _ _ _ n hx dx ls _ _ z hz
    by_cases e : d = n
    · subst n; cases ls
      · simpa [seed] using b.nonneg hx dx hz
      · simp [seed]
    · cases ls <;> simp [seed,Probe.single,e]

private def diag (u : ℕ → Values O) : Values O where
  app H f ls := (u ls.length).app H f ls
  perm := by
    intros _ _ _ _ _ _ p _; rw [p.length_eq]; exact (u _).perm _ p _
  add := by intros; exact (u _).add ..
  smul := by intros; exact (u _).smul ..

private lemma glue (u : ℕ → Values O) (s : ∀ i, State μ ν (u i))
    (c : ∀ i, Cuts G (u (i+1)) (u i)) (p : ∀ i, Strong G (u (i+1))) :
    ∃ v, Laws μ v ∧ Strong G v := by
  refine ⟨diag u, ?_, ?_⟩
  · exact {
      mass := (s 0).mass
      off := (s 0).off
      push := by
        intro _ _ _ _ _ _ _ hx dx hy dy hg F b _ pl z
        simp only [diag,List.length_map]
        exact (s _).push hx dx hy dy hg F b pl z
      nonneg := by
        intro _ _ _ _ hx dx _ pl hl _ hz
        exact (s _).nonneg hx dx pl hl hz
      vertical := by
        intro _ _ _ _ _ _ _ _ hx dx ht dt hm ha hi hd F D E hD hE pD pE _ pl z
        exact (s _).vertical hx dx ht dt hm ha hi hd F D E hD hE pD pE pl z
      cut := by
        intro _ _ _ _ _ _ _ _ hx dx hy dy hm hj F b D hD pD _ pl z
        simp only [diag,List.length_map,List.length_cons]
        exact (c _).cut hx dx hy dy hm hj F b D hD pD pl z }
  · exact ⟨by
      intro _ _ _ _ hx _ _ pl hl wx _ hz
      exact (p _).first hx pl hl wx hz⟩

variable [Kit k]

-- Like Tally.cup_eq, now with an arbitrary family satisfying the laws.
private lemma compare [API k] {z : ECy X m} {r : ℝ} (h : μ.Valid) (b : Laws μ v)
    (t : Tally μ H f ls z r) : v.app H f ls z = r := by
  induction t with
  | base t =>
    obtain ⟨_,_,hy,_,a,e⟩ := t.toStage.thin_image h.charted t.dim
    rw [b.nil h t.toStage t.dim hy a e, h.laws.nil h t.toStage t.dim hy a e]
  | zero => exact map_zero _
  | add _ _ ih ih' => rw [map_add, ih, ih']
  | firstZero => exact v.zero ..
  | first u _ _ _ ih ih' => rw [v.add,v.smul,ih,ih',smul_eq_mul]
  | push t _ hj F hF a ih =>
    rw [b.push t.toStage t.dim a.ticket.charted a.ticket.dim
      (.of_closedImm a.ticket.charted t.charted hj) F hF t.port, ih]
  | cut D t _ hm hj hD F hF a ih =>
    rw [b.cut t.toStage t.dim a.ticket.charted a.ticket.dim hm hj F hF D hD.ge
      (t.port _ List.mem_cons_self) (fun _ hs => t.port _ (List.mem_cons_of_mem _ hs)), ih]

variable [DegreeBaseAPI k]

lemma diagonal
    (swap : ∀ {O : Space k} {G : GD O} {v w : Values O}, G.Fresh →
      Covariant G v → Covariant G w → Cuts G v w → Swap G v) :
    API k ∧ Detailed k := by
  have a : ∀ {O : Space k} {G : GD O} {d} {μ : Degree G d}, μ.Valid →
      ∃ v, Laws μ v ∧ Strong G v := by
    intro O G d μ h
    obtain ⟨ν,b⟩ := DegreeBaseAPI.extend μ h
    let u : ℕ → {v // State μ ν v} :=
      Nat.rec ⟨_,seed_state h b⟩ (fun _ v ↦
        let s := v.property
        ⟨s.step,s.step_state (swap s.fresh s.step_covar s.toCovariant s.step_cuts)⟩)
    exact glue _ (fun i ↦ (u i).property)
      (fun i ↦ (u i).property.step_cuts)
      (fun i ↦ (u i).property.step_strong)
  have : API k := ⟨fun _ h ↦ by obtain ⟨_,b,_⟩ := a h; exact ⟨_,b⟩⟩
  refine ⟨this,⟨?_⟩⟩
  intro _ _ _ _ _ _ _ _ _ _ h t wx hl z hz
  obtain ⟨_,b,c⟩ := a h
  rw [← compare h b (h.tally t z)]
  exact c.first ⟨t.toStage,t.toStage.fresh h.fresh,t.dim⟩ t.port hl wx hz

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
