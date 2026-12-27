module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.PushMaps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

/-!
# Hypercohomology of displayed sheaves

Given a finite family of closed embeddings into X, and a graded
morphism to complexes over each, suppose at each x the stalk
cohomology is the product of cohomologies at all points over x.
Then hypercohomology on X is the product of the hypercohomologies
on the family.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf
open Function Topology

variable {X : Type} [TopologicalSpace X] {I : Type} {Y : I → Type}
  [∀ i, TopologicalSpace (Y i)] {f : ∀ i, CMap (Y i) X} {x : X}
  {A A' : Sheaf X} {B B' : ∀ i, Sheaf (Y i)}
  {k l n : ℤ}
variable [Finite I]

theorem pi.display_RΓ_eval (P : I → Sheaf X) :
    DG.Display (fun i => (eval P i).RΓ) := by
  let := Fintype.ofFinite I
  refine DG.Display.of_split (fun i => (single P i).RΓ)
    (fun _ => map_zero _) (fun i x => ?_) (fun i j ne x => ?_) (fun x => ?_)
  · rw [← DG.Hom.comp_apply, ← Map.RΓ_comp, diag, Map.RΓ_id]
    rfl
  · rw [← DG.Hom.comp_apply, ← Map.RΓ_comp, off ne, Map.RΓ_zero]
    rfl
  · simp_rw [← DG.Hom.comp_apply, ← Map.RΓ_comp]
    rw [← DG.Hom.sum_apply, ← Map.RΓ_sum, total, Map.RΓ_id]
    rfl

omit [Finite I] in
theorem Display.pre_iff {u : ∀ i, A.Map (f i) (B i) k} {v : ∀ i, A'.Map (f i) (B i) l}
    (h : Display u) (p : A'.Hom A n)
    (e : ∀ i y a, u i y (p (f i y) a) = v i y a) :
    Display v ↔ p.Bijective := by
  refine forall_congr' fun x => (h x).pre_iff (p x) ?_
  rintro ⟨i,y,hy⟩
  subst x; exact e i y

variable {u : ∀ i, A.Map (f i) (B i) k}

/-- Replacing a family by supported models on X. -/
private structure Setup (u : ∀ i, A.Map (f i) (B i) k) where
  P : I → Sheaf X
  q : ∀ i, (P i).Map (f i) (B i)
  point : Display (fun i => (q i).comp (pi.eval P i))
  global : DG.Display (fun i => ((q i).comp (pi.eval P i)).RΓ)
  map : A.Hom (pi P) k
  reads (i : I) : ((q i).comp (pi.eval P i)).composeLeft map = u i

private theorem setup (hf : ∀ i, IsClosedEmbedding (f i)) :
    Nonempty (Setup u) := by
  let P i := (B i).push (f i)
  let q i := (B i).fromPush (f i)
  let w i := (u i).toPush
  have b i : (q i).Bijective := (B i).fromPush_bijective (hf i).isEmbedding
  have off i : ∀ x ∉ Set.range (f i), Subsingleton ((P i).stalk x) :=
    fun _ h => (B i).push_stalk_off (hf i) h
  have bij i := (b i).RΓ_of_closed (hf i) (off i)
  exact ⟨⟨P,q,pi.display q (fun i => (hf i).injective) b (fun i x h a => (off i x h).allEq _ _),
    (pi.display_RΓ_eval P).post _ bij (fun i x => by rw [Map.RΓ_comp]; rfl),
    pi.lift w,fun i => Map.composeLeft_pushAdj _ (.id X) (u i)⟩⟩

private theorem Setup.eq (s : Setup u) (i y a) :
    ((s.q i).comp (pi.eval s.P i)) y (s.map (f i y) a) = u i y a :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.reads i) y) a

theorem Display.RΓ (h : Display u) (hf : ∀ i, IsClosedEmbedding (f i)) :
    DG.Display (fun i => (u i).RΓ) := by
  obtain ⟨s⟩ := setup (u := u) hf
  have t := (s.point.pre_iff s.map s.eq).mp h
  exact (s.global.pre_iff s.map.RΓ (fun i x => by rw [← s.reads i,Map.RΓ_composeLeft]; rfl)).mpr
    t.RΓ

theorem DisplayQI.RΓ (h : DisplayQI u) (hf : ∀ i, IsClosedEmbedding (f i)) :
    DG.Display (fun i => (u i).RΓ.H) := by
  obtain ⟨s⟩ := setup (u := u) hf
  have t := (s.point.qi.pre_iff s.map s.eq).mp h
  refine (s.global.H.pre_iff s.map.RΓ.H ?_).mpr (Map.QI.RΓ t)
  intro i x
  rw [← s.reads i, Map.RΓ_composeLeft,DG.Hom.H_composeLeft]; rfl

end Sheaf

namespace Sheaf
open Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : CMap Y X}
  {A : Sheaf X} {B : Sheaf Y} {k : ℤ} {u : A.Map f B k}

theorem Map.QI.RΓ_of_closed (h : u.QI) (hf : IsClosedEmbedding f)
    (off : ∀ x ∉ Set.range f, (A.stalk x).Acyclic) :
    u.RΓ.QI := by
  have e : (B.fromPush f).composeLeft u.toPush = u :=
    Map.composeLeft_pushAdj _ (.id X) u
  have b := B.fromPush_bijective hf.isEmbedding
  have z := fun (x : X) => B.push_stalk_off (x := x) hf
  have q : u.toPush.QI := by
    intro x
    by_cases p : x ∈ Set.range f
    · obtain ⟨y,rfl⟩ := p
      apply ((B.fromPush f y).qi_of_bijective (b y)).compose_left_iff.mp
      have t : ((B.fromPush f).composeLeft u.toPush y).QI := by rw [e]; exact h y
      exact (DG.Hom.qi_cast (add_zero k)).mp t
    · exact (u.toPush x).qi_of_acyclic (off x p) (fun _ _ => ⟨0,(z x p).allEq _ _⟩)
  rw [← e,Map.RΓ_composeLeft]
  exact ((B.fromPush f).RΓ.qi_of_bijective (b.RΓ_of_closed hf z)).composeLeft q.RΓ

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
