module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fork.Kit
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Edge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Repair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Graph

/-!
# The shared subsystem and Route construction
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac
open Fork
set_option autoImplicit false

variable {F B : Type} [Field F] {s : Assay F B} {S : LMS s.fabric.C}
variable {A : Row s.fabric.C} {U : Ultrafilter ℕ+}

namespace Floor

variable (X : Floor s S)

def see (i : Step) (x : S A) := s.fabric.view (X.emb i x)

section
variable [Kit]

theorem see_pr (p : A.Fork) (x : S A) (i) :
    X.see i (pr S p x) = pr (X.T i) (s.fabric.dropFork p) (X.see i x) := by
  rw [see, emb_pr]
  rfl

theorem see_rs (p : A.Fork) (x : S A) (i) :
    X.see i (rs S p x) = rs (X.T i) (s.fabric.dropFork p) (X.see i x) := by
  rw [see, emb_rs]
  rfl

theorem see_toll (p : A.Fork) (x : S A) (i) :
    toll (X.T i) (X.see i x) (s.fabric.dropFork p) = toll S x p :=
  (emb_toll (X.emb i) x p).symm

end

variable [NumberField F]

def Paid (U : Ultrafilter ℕ+) (i j : Step) (r : ℝ) (x : S A) : Prop :=
  ∀ p, toll (X.T j) (X.see j x) p ≤ toll (X.T i) (X.see i x) p + r * s.cost U p.proj

theorem stable [Kit] (cost : s.CostLaw U) (i j : Step) {r : ℝ} (hr : 0 ≤ r) :
    Stable S (X.Paid U i j r) where
  pr p x h q := by
    rw [X.see_pr p, X.see_pr p, ← toll_graft, ← toll_graft]
    apply (h _).trans
    gcongr
    rw [Row.Fork.graft_proj]
    exact cost.pre_le _ _ (smallFork (.drop p)) rfl
  rs p x h q := by
    rw [X.see_rs p, X.see_rs p]
    have k := h ((s.fabric.dropFork p).attach q)
    rw [toll_attach,toll_attach,see_toll,see_toll,add_assoc,add_le_add_iff_left] at k
    apply k.trans
    gcongr
    rw [Row.Fork.attach_proj]
    apply (cost.pre_le _ _ (s.small_dropIso p.iso).hom rfl).trans
    erw [cost.rules.sum,cost.rules.refl,zero_add]
  closed A := by
    unfold Paid
    rw [Set.ofPred_forall]
    have c (i : Step) : Continuous (fun x : S A => X.see i x) := (X.emb i).continuous _
    exact isClosed_iInter fun p => isClosed_le
      ((continuous_toll _ p).comp (c j)) (((continuous_toll _ p).comp (c i)).add continuous_const)

end Floor

namespace Deck

section
variable {C : Ac.{0}} [Tensor C] [Rows C] {S T T' : LMS C}

def pre (R : LMS.Rel T T') (e : S.Embedding T) : LMS.Rel S T' where
  has x y := R.has (e x) y
  zero A := by rw [e.map_zero]; exact R.zero _
  act h f := by rw [e.map_act]; exact R.act h f
  shift h t := by rw [e.map_shift]; exact R.shift h t
  sum h k s := by rw [e.map_sum]; exact R.sum h k s
  mul h k := by rw [e.map_mul]; exact R.mul h k

theorem diag_seed (R : LMS.Rel T T) (e : S.Embedding T) :
    Seed S (fun x => R.has (e x) (e x)) where
  zero A := by rw [e.map_zero]; exact R.zero _
  act f h := by rw [e.map_act]; exact R.act h f
  shift t h := by rw [e.map_shift]; exact R.shift h t
  sum s h k := by rw [e.map_sum]; exact R.sum h k s
  mul h k := by rw [e.map_mul]; exact R.mul h k

end

variable [Kit] [NumberField F] {p : B → ℕ+} {v : FinPlace F}
variable (D : Deck s p U v)

theorem route (realize : Charts.Volume.HasRealization) (cost : s.CostLaw U) :
    ∃ (S : LMS s.fabric.C) (X : Floor s S), Route U v X ∧ ∀ i, Shop (D.panel i) S := by
  -- Recovery in each panel.
  choose R trim using fun i => (D.panel i).recovered realize
  have fixed : D.Fixed R := fun i => Repair.repaired (R i)
  -- Hull of small pages at one panel; then map into each panel.
  let o := Step.geo 0
  obtain ⟨S,e,lift,gen⟩ := Kit.cut (fun x => (D.link R o o).has x x)
  have det (i) : ∃ f : S.Embedding (s.fabric.pull (R i).S),
      ∀ {A} {x : S A} {y}, (D.link R o i).has (e x) y → f x = y := by
    apply Kit.determines S _ (pre (D.link R o i) e)
    · intro A x y h
      change (D.link R o i).has (e x) y at h
      constructor
      · rw [emb_val e x,val,val,Fixed.rank_link h]
      · intro π; rw [emb_toll e x,fixed.toll_link h]
    · intro sub h
      apply gen
      rintro A x ⟨a,ha,k,_⟩
      exact h ⟨s.fabric.seat ((R i).point a), a,ha,k,rfl⟩
  choose f hf using det
  let X : Floor s S := ⟨fun i => (R i).S, f⟩
  have see {A} {x : S A} {a : s.Page p (s.fabric.drop A)}
      (ha : a.Small) (k : (R o).point a = s.fabric.view (e x)) (i) :
      X.see i x = (R i).point a :=
    hf i (x := x) (y := s.fabric.seat _) ⟨a,ha,k,rfl⟩
  refine ⟨S,X,⟨D.rawGraphs R fixed, ?_,?_⟩,?_⟩
  · intro n
    exact Repair.pure _ (trim _) ((D.panel _).major) (D.bridge n)

  · -- Fork bounds propagate from the generating images.
    intro i j r edge
    apply Kit.byGrading S (diag_seed (D.link R o o) e) gen
      (X.stable cost i j (edge.nonneg v.toPlace.weight_pos.le))
    rintro A x ⟨a,ha,k,_⟩ π
    erw [see ha k i,see ha k j]
    exact fixed.toll_edge cost edge a ha π
  · intro i
    refine ⟨R i, f i, fun A a ha => ?_⟩
    obtain ⟨x,k⟩ := lift (A := A) (s.fabric.seat ((R o).point a)) ⟨a,ha,rfl,rfl⟩
    exact ⟨x,see ha (by rw [k]; rfl) i⟩

end Deck

public theorem proveRouteAPI [Kit] (realize : Charts.Volume.HasRealization) : RouteAPI where
  route cost D := D.route realize cost

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
