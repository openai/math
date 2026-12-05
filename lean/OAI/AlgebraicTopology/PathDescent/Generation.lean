module

public import OAI.AlgebraicTopology.PathDescent.Descent
public import OAI.AlgebraicTopology.PathDescent.Arrows

namespace OAI

@[expose] public section

/-!
# Generation via van Kampen

Transport with values in a subgroup if true on an open cover. A convenient characterization
of when the open-cover groups and connecting arcs generate.
-/
set_option autoImplicit false

namespace AlgebraicTopology.PathDescent
open Set unitInterval
open scoped PathOrder
open Path.Homotopic.Quotient
variable {X G ι : Type*} [TopologicalSpace X] [Group G]

noncomputable section

abbrev subtypeMap (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
-- for overlaps
abbrev inclusion {U V : Set X} (h : U ⊆ V) : C(U, V) := ⟨Set.inclusion h, continuous_inclusion h⟩
@[simp] lemma inclusion_apply_coe {U V : Set X} (h : U ⊆ V) (z : U) :
    (inclusion h z : X) = z := rfl
lemma subtypeMap_inclusion {U V : Set X} (h : U ⊆ V) : (subtypeMap V).comp
    (inclusion h) = subtypeMap U := rfl
lemma pathClass_map_subtypeMap_inclusion {U V : Set X} (h : U ⊆ V) (x y : U)
    (p : PathClass x y) : (p.map (inclusion h)).map (subtypeMap V) = p.map (subtypeMap U) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

variable {U : ι → Set X}

lemma Transport.mem_of_cover (T : Transport X G) (K : Subgroup G)
    (oh : ∀ i, IsOpen (U i)) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (test : ∀ i (γ : Curve (U i)), T.read ((subtypeMap (U i)).comp γ) ∈ K)
    {x y : X} (p : PathClass x y) : T.eval p ∈ K := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  let D : LocalTransports X ι G := {
    chart := U
    opens := oh
    cover := cover
    read := fun i => T.pull (subtypeMap (U i))
    agree i j c d H := by
      change T.read _ = T.read _
      apply congrArg T.read
      ext t
      exact H t }
  let γ := p.toContinuousMap
  suffices T.read γ ∈ K from this
  obtain ⟨t, ht, mon, ⟨n, hn⟩, fits⟩ := D.subdivide γ
  suffices T.read (part γ (t 0) (t n)) ∈ K by simpa [ht, hn] using this
  clear hn
  induction n with
  | zero => simp [T.const]
  | succ n ih =>
    obtain ⟨i, hi⟩ := fits n
    rw [T.sub_split _ (mon n.zero_le) (mon n.le_succ)]
    let c : Curve (U i) := ⟨fun u => ⟨part γ (t n) (t (n+1)) u, hi u⟩, by fun_prop⟩
    exact K.mul_mem ih (test i c)

/-- A chosen system of connecting paths from a basepoint. -/
abbrev PathSystem {X : Type*} [TopologicalSpace X] (x : X) := ∀ y : X, PathClass x y

variable {x : X}

def basedTransport (P : PathSystem x) : Transport X (LoopGroup X x) :=
  .ofEval (fun {_ _} p => basedLoop (P _) (P _) p) (fun _ => basedLoop_refl ..) (fun a b => basedLoop_trans _ _ _ a b)

@[simp] theorem basedTransport_eval (P : PathSystem x) {y z : X} (a : PathClass y z) :
    (basedTransport P).eval a = basedLoop (P _) (P _) a := Transport.ofEval_eval _ _ _ _

theorem Transport.rep_basedTransport (P : PathSystem x) (a : LoopGroup X x) :
    (basedTransport P).rep x a = changeBasepoint (P x) a := basedTransport_eval _ _

/-- Subdivision version of the open-cover generation criterion for π₁. -/
theorem eq_top_of_cover (P : PathSystem x) (K : Subgroup (LoopGroup X x))
    (oh : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (test : ∀ i (y z : U i) (a : PathClass y z), basedLoop (P y) (P z) (a.map (subtypeMap _)) ∈ K) :
    K = ⊤ := by
  refine Subgroup.eq_top_iff' _ |>.2 fun g => ?_
  obtain ⟨g, rfl⟩ := changeBasepoint_surj (P x) g
  rw [← Transport.rep_basedTransport]; unfold Transport.rep
  change (basedTransport P).eval _ ∈ K
  refine (basedTransport P).mem_of_cover K oh cover ?_ _
  intro i γ
  change (basedTransport P).eval ((Path.Homotopic.Quotient.mk (asPath γ)).map (subtypeMap _)) ∈ _
  rw [basedTransport_eval]; exact test i ..

end
end AlgebraicTopology.PathDescent

end

end OAI
