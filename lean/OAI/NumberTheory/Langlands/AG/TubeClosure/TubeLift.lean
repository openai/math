module

public import OAI.NumberTheory.Langlands.AG.TubeClosure
public import OAI.NumberTheory.Langlands.AG.IsoAbove
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Lifting a high-order tube through a vertical modification
-/

@[expose] public section

open Set Function CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.TubeClosure

open Langlands
open Space

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Auxiliary radicial criterion used below. -/
def Criterion (k : Type) [Field k] : Prop :=
  ∀ ⦃X Y : Space k⦄ ⦃f : Y ⟶ X⦄, Charted X → Charted Y →
    PQPProper f → Surjective (ptMap f) →
    (∀ (K : Type) [Field K] [Algebra k K], Injective (f.app (A := CommAlgCat.of k K))) → IsIso f

section

variable {A : CommAlgCat.{0} k} [IsReduced A]

set_option backward.isDefEq.respectTransparency.types false in
lemma belongs {i : Z ⟶ Y} (hi : ClosedImm i) (y : Y A)
    (h : ∀ p, point y p ∈ range (ptMap i)) :
    ∃ z, i.app z = y := by
  have r : Reduced (Spec A) := by
    intro B x
    apply (mem_red _).mpr
    exact FLocal.of_forall (fun f => ⟨A,inferInstance,𝟙 A,fun _ => trivial,x ≫ f,by simp⟩)
  obtain ⟨u,e⟩ := hi.exists_lift r (ofPoint y) (by
    rw [range_ptMap_ofPoint]; rintro _ ⟨p,rfl⟩; exact h _)
  exact ⟨u.app (𝟙 A), show (u ≫ i).app _ = _ by rw [e,ofPoint_app]; exact Y.map_id _⟩

end

private lemma mono_on {R : Space k} (i : R ⟶ Y) (hi : ClosedImm i)
    (f : Y ⟶ X) (hf : Mono (i ≫ f)) {A} [IsReduced (A : CommAlgCat k)]
    {x y : Y A} (hx : ∀ p, point x p ∈ range (ptMap i))
    (hy : ∀ p, point y p ∈ range (ptMap i))
    (h : f.app x = f.app y) : x = y := by
  obtain ⟨a,rfl⟩ := belongs hi x hx
  obtain ⟨b,rfl⟩ := belongs hi y hy
  rw [app_injective (i ≫ f) h]

private lemma generic {f : Y ⟶ X} {s : Set X.Pt} (h : IsoAbove f s)
    (x : X.Pt) (hx : x ∈ s) : x ∈ range (ptMap f) := by
  induction x using Pt.inductionField with
  | point K x =>
    obtain ⟨y,e,-⟩ := h x (by intro p; rwa [Subsingleton.elim p ⊥])
    exact ⟨point y ⊥,by rw [ptMap_point,e]⟩

variable [ChartedAPI k]

private lemma section_of_inj (c : Criterion k) (hx : Charted X) (hy : Charted Y)
    {f : Y ⟶ X} (hf : PQPProper f) {u : Set X.Pt} (hu : Dense u)
    (g : IsoAbove f u)
    (step : ∀ (K : Type) [Field K] [Algebra k K]
      (a b : Y (CommAlgCat.of k K)),
      point a ⊥ ∈ closure (ptMap f ⁻¹' u) →
      point b ⊥ ∈ closure (ptMap f ⁻¹' u) →
      point (f.app a) ⊥ ∉ u →
      f.app a = f.app b → a = b) :
    ∃ j, j ≫ f = 𝟙 X := by
  let r := (Y.red (closure (ptMap f ⁻¹' u))).ι
  have p : PQPProper (r ≫ f) := (hy.red_proper isClosed_closure).comp hf
  have : IsIso (r ≫ f) := by
    apply c hx (hy.red isClosed_closure.isLocallyClosed) p
    · have h : IsClosed (range (ptMap (r ≫ f))) :=
        p.universallyClosed.isClosedMap.isClosed_range
      apply fun x => closure_minimal (s := u) ?_ h (hu x)
      intro x h
      obtain ⟨y,rfl⟩ := generic g x h
      obtain ⟨z,rfl⟩ := (range_red _).symm.subset (subset_closure (mem_preimage.mpr h))
      exact ⟨z,by rw [ptMap_comp]⟩
    · intro K _ _ a b e
      apply app_injective r
      by_cases h : point (f.app (r.app a)) ⊥ ∈ u

      · exact g.unique_app (by intro q; rwa [Subsingleton.elim q ⊥]) e
      · refine step K _ _ ?_ ?_ h e <;>
          rw [← ptMap_point] <;>
          exact (range_red _).subset (mem_range_self _)
  exact ⟨inv (r ≫ f) ≫ r,by rw [Category.assoc,IsIso.inv_hom_id]⟩

/-- A section of a vertical modification on a closed set implies
liftability on a high-order tube (not necessarily reduced as a power
condition; the source is charted and generic-dense). -/
theorem lift (c : Criterion k) (hx : Charted X) (hy : Charted Y)
    {f : Y ⟶ X} (hf : PQPProper f) {I : QIdeal X} (hi : I.FG)
    (g : IsoAbove f I.good)
    (J : QIdeal X) (s : (X.red J.vanishing).space ⟶ Y)
    (hs : s ≫ f = (X.red J.vanishing).ι) :
    ∃ m : ℕ, ∀ ⦃Z : Space k⦄, Charted Z →
      ∀ a : Z ⟶ X, Dense (ptMap a ⁻¹' I.good) →
        J.pull a ≤ (I.pull a)^m → ∃ b, b ≫ f = a := by
  have cl : ClosedImm (s ≫ f) := by rw [hs]; exact hx.red_closed J.isClosed_vanishing
  have b := cl.of_comp hf.separated
  have k0 : (J.pull f).vanishing ∩ (I.pull f).good ⊆ range (ptMap s) := by
    rw [QIdeal.vanishing_pull,QIdeal.good_pull]
    intro y
    induction y using Pt.inductionField with
    | point K y =>
      rw [mem_inter_iff,mem_preimage,mem_preimage,ptMap_point]
      rintro ⟨u,v⟩
      have h (q) : point (f.app y) q ∈ range (ptMap (s ≫ f)) := by
        rwa [hs,range_red,Subsingleton.elim q ⊥]
      obtain ⟨x,e⟩ := belongs cl _ h
      have eq : y = s.app x := g.unique_app (by intro q; rwa [Subsingleton.elim q ⊥]) e.symm

      exact ⟨point x ⊥,by rw [eq,ptMap_point]⟩
  obtain ⟨m,B⟩ := bound_closure hy (hi.pull f) b.pt.isClosed_range k0
  use m
  intro Z hz a d h
  have sq := pb.isPullback f a
  have v := B (pb.fst f a) (by
    rw [← QIdeal.pull_comp,← QIdeal.pull_comp,sq.w,QIdeal.pull_comp,QIdeal.pull_comp,
      ← QIdeal.pull_pow]
    exact QIdeal.pull_mono _ h)
  rw [← QIdeal.good_pull, ← QIdeal.vanishing_pull,
    ← QIdeal.pull_comp, sq.w, QIdeal.pull_comp, QIdeal.good_pull,QIdeal.good_pull,
    QIdeal.vanishing_pull,QIdeal.vanishing_pull] at v
  obtain ⟨j,r⟩ := section_of_inj c hz (hy.pb hz hx f a)
    (hf.base sq) d (g.base sq) (by
      intro K _ _ x y ux uy t e
      refine Subtype.ext (Prod.ext ?_ e)
      change (pb.fst f a).app x = (pb.fst f a).app y
      apply mono_on s b f cl.mono
      · intro p
        rw [Subsingleton.elim p ⊥, ← ptMap_point]
        apply v
        exact ⟨ux,by rw [mem_preimage,ptMap_point]; exact not_not.mp t⟩
      · intro p
        rw [Subsingleton.elim p ⊥, ← ptMap_point]
        apply v
        exact ⟨uy,by rw [mem_preimage,ptMap_point,← e]; exact not_not.mp t⟩
      · rw [sq.w_app,sq.w_app,e])
  exact ⟨j ≫ pb.fst f a,by rw [Category.assoc,sq.w,← Category.assoc,r,Category.id_comp]⟩

end OAI.NumberTheory.Langlands.AG.TubeClosure
