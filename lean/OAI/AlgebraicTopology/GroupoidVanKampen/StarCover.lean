import Mathlib.GroupTheory.FreeGroup.Basic
import OAI.AlgebraicTopology.GroupoidVanKampen.Holonomy

/-!
For a cover with one central set and disjoint outer sets, loops from the pieces together with loops
across the overlap components generate the fundamental group.
-/

/-! ## Van Kampen for a star with non-connected overlaps -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval
open scoped PathOrder
open Path.Homotopic.Quotient
variable {X ι : Type*} {E : ι → Type*} [TopologicalSpace X]

/-- Star cover, with all path components of the overlaps marked. -/
structure StarCover (X ι : Type*) (E : ι → Type*) [TopologicalSpace X] where
  hub : Set X
  limb : ι → Set X
  cover : ∀ x : X, x ∉ hub → ∃ i, x ∈ limb i
  unique : ∀ {x i j}, x ∈ limb i → x ∈ limb j → i = j
  isOpen_hub : IsOpen hub
  isOpen_limb : ∀ i, IsOpen (limb i)
  pathConnected_hub : PathConnectedSpace hub
  pathConnected_limb : ∀ i, PathConnectedSpace (limb i)
  treeEdge : (i : ι) → E i
  basepoint : (i : ι) → E i → (hub ∩ limb i : Set X)
  covers_intersection : ∀ i (z : (hub ∩ limb i : Set X)), ∃ e, Joined (basepoint i e) z
  basepoint_injective : ∀ (i : ι) (e e' : E i), Joined (basepoint i e) (basepoint i e') → e = e'

namespace StarCover

attribute [instance] pathConnected_hub pathConnected_limb

variable (S : StarCover X ι E)
noncomputable section
abbrev Overlap (i : ι) : Type _ := (S.hub ∩ S.limb i : Set X)

abbrev toHub {i : ι} : C(S.Overlap i, S.hub) := inclusionOfSubset inter_subset_left

abbrev toLimb {i : ι} : C(S.Overlap i, S.limb i) := inclusionOfSubset inter_subset_right

abbrev treeBasepoint (i : ι) := S.basepoint i (S.treeEdge i)

abbrev limbBasepoint (i : ι) : S.limb i := S.toLimb (S.treeBasepoint i)

variable {S}

/-- The path choices in the calculation. We let these be parameters of the theorem because they
affect the basings for identifying the meridians. -/
structure ConnectingPaths (S : StarCover X ι E) (b : S.hub) where
  hubPaths : BasePaths b
  limbPaths : ∀ i, BasePaths (S.limbBasepoint i)
  limbPaths_refl : ∀ i, limbPaths i (S.limbBasepoint i) = .refl _

lemma ConnectingPaths.nonempty {b : S.hub} : Nonempty (ConnectingPaths S b) := by
  classical
  exact ⟨⟨fun z => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b z), fun i z =>
    if h : z = S.limbBasepoint i then (Path.Homotopic.Quotient.refl (S.limbBasepoint i)).cast rfl h else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _), fun _ => by simp⟩⟩

variable {b : S.hub} (L : ConnectingPaths S b)

namespace ConnectingPaths

def viaHub (z : S.hub) : PathClass (b : X) (z : X) := (L.hubPaths z).map (inclusionMap _)

def viaLimb {i : ι} (z : S.limb i) : PathClass (b : X) (z : X) :=
  L.viaHub (S.toHub (S.treeBasepoint i)) ◇> (L.limbPaths i z).map (inclusionMap _)

theorem viaLimb_at_root (i : ι) :
    L.viaLimb (S.limbBasepoint i) = L.viaHub (S.toHub (S.treeBasepoint i)) := by
  dsimp only [viaLimb]; rw [L.limbPaths_refl, pathClass_map_refl]; exact trans_refl _

def includeLimb (i : ι) : LoopGroup (S.limb i) (S.limbBasepoint i) →* LoopGroup X b :=
  basedLoopMap (inclusionMap (S.limb i)) (S.limbBasepoint i) (L.viaLimb (S.limbBasepoint i))

def overlapLoop {i : ι} (z : S.Overlap i) : LoopGroup X b := closePath (L.viaLimb (S.toLimb z))
    (L.viaHub (S.toHub z)) (refl _)

def edgeLoop (i : ι) (e : E i) : LoopGroup X b := L.overlapLoop (S.basepoint i e)

lemma edgeLoop_tree (i : ι) : L.edgeLoop i (S.treeEdge i) = 1 := by
  unfold edgeLoop overlapLoop
  rw [show L.viaLimb (S.toLimb (S.basepoint i (S.treeEdge i))) = _ from L.viaLimb_at_root i]; simp

lemma root_hub_mem (K : Subgroup (LoopGroup X (b : X)))
    (h : (loopsMap (inclusionMap S.hub) b).range ≤ K) {a d : S.hub} (p : PathClass a d) :
    closePath (L.viaHub a) (L.viaHub d) (p.map (inclusionMap _)) ∈ K := h
      ⟨closePath (L.hubPaths a) (L.hubPaths d) p, by

        apply LoopGroup.ext; rw [pathClass_loopsMap]; simp [viaHub]⟩

lemma root_limb_mem (K : Subgroup (LoopGroup X (b : X)))
    {i : ι} (h : (L.includeLimb i).range ≤ K) {a d : S.limb i} (p : PathClass a d) :
    closePath (L.viaLimb a) (L.viaLimb d) (p.map (inclusionMap _)) ∈ K := h
      ⟨closePath (L.limbPaths i a) (L.limbPaths i d) p, by
        unfold includeLimb basedLoopMap
        rw [L.viaLimb_at_root, MonoidHom.comp_apply, loopsMap_closePath]
        apply LoopGroup.ext
        simp [baseChange, viaLimb]⟩

lemma overlapLoop_mem (K : Subgroup (LoopGroup X (b : X)))
    (h : (loopsMap (inclusionMap S.hub) b).range ≤ K) {i : ι} (hl : (L.includeLimb i).range ≤ K)
    (hedge : ∀ e, e ≠ S.treeEdge i → L.edgeLoop i e ∈ K) (p : S.Overlap i) : L.overlapLoop p ∈
      K := by
  obtain ⟨e, a⟩ := S.covers_intersection i p
  let q := S.basepoint i e
  let r : PathClass (S.basepoint i e) p := Path.Homotopic.Quotient.mk a.somePath
  let lh := r.map S.toHub
  let ll := r.symm.map S.toLimb
  have e₁ : closePath (L.viaHub (S.toHub q)) (L.viaHub (S.toHub p))
      (lh.map (inclusionMap _)) ∈ K := L.root_hub_mem K h lh
  have e₂ : closePath (L.viaLimb (S.toLimb p)) (L.viaLimb (S.toLimb q))
      (ll.map (inclusionMap _)) ∈ K := L.root_limb_mem K hl ll
  have b : L.overlapLoop q ∈ K := by
    change L.edgeLoop i e ∈ K
    by_cases e' : e = S.treeEdge i
    · rw [e', L.edgeLoop_tree]; exact K.one_mem
    · exact hedge e e'
  have z := K.mul_mem (K.mul_mem e₂ b) e₁
  have e' : L.overlapLoop p = closePath (L.viaLimb (S.toLimb p)) (L.viaLimb (S.toLimb q))
      (ll.map (inclusionMap _)) * L.overlapLoop q * closePath (L.viaHub (S.toHub q)) (L.viaHub (S.toHub p))
      (lh.map (inclusionMap _)) := by
    apply LoopGroup.ext
    dsimp only [overlapLoop, ll, lh, toHub, toLimb]; simp [pathClass_map_subIncl_subInc, -pathClass_map_symm, ← pathClass_map_symm]
  rwa [e']

def basePaths (x : X) : PathClass (b : X) x := by
  classical
  exact if h : x ∈ S.hub then L.viaHub ⟨x, h⟩ else
    L.viaLimb ⟨x, Classical.choose_spec (S.cover x h)⟩

lemma basePaths_hub (p : S.hub) : L.basePaths p = L.viaHub p := by
  dsimp only [basePaths]
  rw [dite_eq_left p.property]

lemma basePaths_limb {i} (z : S.limb i) (hn : (z : X) ∉ S.hub) : L.basePaths z = L.viaLimb z := by
  dsimp only [basePaths]
  rw [dite_eq_right hn]
  have heq {x : X} {i j : ι} (hi : x ∈ S.limb i) (hj : x ∈ S.limb j) :
      L.viaLimb (⟨x, hi⟩ : S.limb i) = L.viaLimb (⟨x, hj⟩ : S.limb j) := by
    obtain rfl := S.unique hi hj; rfl
  exact heq _ _

lemma eq_top_of_contains (K : Subgroup (LoopGroup X (b : X)))
    (h : (loopsMap (inclusionMap S.hub) b).range ≤ K) (hl : ∀ i, (L.includeLimb i).range ≤ K)
    (hedge : ∀ i e, e ≠ S.treeEdge i → L.edgeLoop i e ∈ K) : K = ⊤ := by
  classical
  let U (j : Option ι) := j.elim S.hub S.limb
  have oh : ∀ i, IsOpen (U i) := fun i => by
    cases i
    exact S.isOpen_hub; exact S.isOpen_limb _
  have cover : ∀ x : X, ∃ i : Option ι, x ∈ U i := fun x => by
    by_cases h : x ∈ S.hub
    · exact ⟨none, h⟩
    · obtain ⟨j, hj⟩ := S.cover x h; exact ⟨some j, hj⟩
  refine eq_top_of_cover (fun x => L.basePaths x) K oh cover (fun i => ?_)
  cases i with
  | none =>
    change ∀ y z : S.hub, _
    intro y z a
    rw [L.basePaths_hub y, L.basePaths_hub z]
    exact L.root_hub_mem K h _
  | some i =>
    have pts (y : S.limb i) :
        closePath (L.viaLimb y) (L.basePaths y) (Path.Homotopic.Quotient.refl _) ∈ K := by
      by_cases hy : (y : X) ∈ S.hub
      · let p : S.Overlap i := ⟨y, hy, y.property⟩
        change closePath (L.viaLimb (S.toLimb p)) (L.basePaths (S.toHub p)) _ ∈ _
        rw [L.basePaths_hub]
        exact L.overlapLoop_mem K h (hl i) (hedge i) _
      rw [L.basePaths_limb y hy, closePath_refl]
      exact K.one_mem
    change ∀ (y z : S.limb i) (a : PathClass y z), closePath (L.basePaths y) (L.basePaths z)
      (a.map (inclusionMap _)) ∈ _
    intro y z a
    rw [closePath_change_basePaths _ (L.viaLimb y) _ (L.viaLimb z)]
    apply K.mul_mem _ (pts z)
    apply K.mul_mem _ (L.root_limb_mem K (hl i) a)
    simpa only [← closePath_symm, pathClass_symm_refl] using K.inv_mem (pts y)

end ConnectingPaths

end
end StarCover

end OAI.AlgebraicTopology.GroupoidVanKampen

/-! Use van Kampen descent to split free loops of the graph off the fundamental group of the
total space. -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval
open scoped PathOrder
open Path.Homotopic.Quotient
variable {X ι : Type*} {E : ι → Type*} [TopologicalSpace X]

namespace StarCover
noncomputable section

variable (S : StarCover X ι E)

abbrev NonTreeEdge := Σ i, {e : E i // e ≠ S.treeEdge i}

def edgeLetter (i : ι) (e : E i) : FreeGroup S.NonTreeEdge := by
  classical
  exact if h : e = S.treeEdge i then 1 else FreeGroup.of ⟨i, e, h⟩

@[simp] lemma edgeLetter_tree (i : ι) : S.edgeLetter i (S.treeEdge i) = 1 := by simp [edgeLetter]

@[simp] lemma edgeLetter_nonTreeEdge (i) (e : {e : E i // e ≠ S.treeEdge i}) :
    S.edgeLetter i e.val = FreeGroup.of ⟨i, e⟩ := by
  simp [edgeLetter, e.property]

def limbGauge {i : ι} (p : S.limb i) : FreeGroup S.NonTreeEdge := by
  classical
  exact if h : (p : X) ∈ S.hub then S.edgeLetter i (S.covers_intersection i
      (⟨p.val, h, p.property⟩ : S.Overlap i)).choose
        else 1

lemma limbGauge_eq {i : ι} (p : S.Overlap i) {e : E i} (he : Joined (S.basepoint i e) p) :
    S.limbGauge (S.toLimb p) = S.edgeLetter i e := by
  unfold limbGauge
  rw [dite_eq_left (show ((S.toLimb p) : X) ∈ S.hub from p.property.1)]
  apply congrArg (S.edgeLetter i)
  exact S.basepoint_injective _ _ _ ((S.covers_intersection i p).choose_spec.trans he.symm)

@[simp] lemma limbGauge_basepoint (i : ι) (e : E i) :
    S.limbGauge (S.toLimb (S.basepoint i e)) = S.edgeLetter i e :=
  S.limbGauge_eq _ (Joined.refl _)

lemma limbGauge_eq_of_joined {i : ι} {a b : S.Overlap i} (h : Joined a b) :
    S.limbGauge (S.toLimb a) = S.limbGauge (S.toLimb b) := by
  obtain ⟨e, he⟩ := S.covers_intersection i a
  rw [S.limbGauge_eq a he, S.limbGauge_eq b (he.trans h)]

private lemma same_chart (U : Set X) (T : Transport U (FreeGroup S.NonTreeEdge)) (c d : Curve U)
    (h : ∀ t, (c t : X) = (d t : X)) : T.read c = T.read d := by
  rw [ContinuousMap.ext (fun z => Subtype.ext (h z))]

private lemma agree_limb (i : ι) (c : Curve (S.limb i)) (d : Curve S.hub)
    (h : ∀ t, (c t : X) = (d t : X)) :
    (Transport.coboundary S.limbGauge).read c = (Transport.coboundary fun _ => 1).read d := by
  let e : Curve (S.Overlap i) := ⟨fun t => ⟨c t, (h t).symm ▸ (d t).property, (c t).property⟩, by
    apply Continuous.subtype_mk; exact continuous_subtype_val.comp c.continuous⟩
  have hx := S.limbGauge_eq_of_joined (a := e 0) (b := e 1) ⟨asPath e⟩
  change S.limbGauge (c 0) = S.limbGauge (c 1) at hx
  simp only [Transport.coboundary, hx, inv_mul_cancel]

def edgeDescentData : DescentData X (Option ι) (FreeGroup S.NonTreeEdge) where
  chart i := i.elim S.hub S.limb
  opens
  | none => S.isOpen_hub
  | some i => S.isOpen_limb i
  cover x := by
    by_cases h : x ∈ S.hub
    · exact ⟨none, h⟩
    · obtain ⟨i, hi⟩ := S.cover x h; exact ⟨some i, hi⟩
  read
  | none => Transport.coboundary fun _ => 1
  | some _ => Transport.coboundary S.limbGauge
  agree := by
    rintro (_|i) (_|j)
    · intro c d h; exact same_chart S S.hub _ c d h
    · exact fun c d h => (S.agree_limb j d c fun t => (h t).symm).symm
    · exact S.agree_limb i
    · intro c d h
      have e : i = j := S.unique (x := c 0) (c 0).property ((h 0).symm ▸ (d 0).property)
      subst j; exact same_chart S _ _ _ _ h

def edgeTransport : Transport X (FreeGroup S.NonTreeEdge) := S.edgeDescentData.glued

def wordMap (b : X) : LoopGroup X b →* FreeGroup S.NonTreeEdge := S.edgeTransport.rep b

private lemma eval_coboundary {K : Type*} [Group K] (T : X → K) {x y : X} (p : PathClass x y) :
    (Transport.coboundary T).eval p = (T x)⁻¹ * T y := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  change (T (p 0))⁻¹ * T (p 1) = _
  rw [p.source, p.target]

theorem eval_on_hub {x y : S.hub} (p : PathClass x y) :
    S.edgeTransport.eval (p.map (inclusionMap _)) = 1 := by
  rw [← Transport.pull_eval, show S.edgeTransport.pull (inclusionMap S.hub) =
      Transport.coboundary (fun _ => 1) from
      S.edgeDescentData.glued_patch none]
  simp only [eval_coboundary, inv_one, one_mul]

theorem eval_on_limb {i : ι} {x y : S.limb i} (p : PathClass x y) :
    S.edgeTransport.eval (p.map (inclusionMap _)) =
    (S.limbGauge x)⁻¹ * S.limbGauge y := by
  rw [← Transport.pull_eval, show S.edgeTransport.pull (inclusionMap (S.limb i)) =
      Transport.coboundary S.limbGauge from
      S.edgeDescentData.glued_patch (some i), eval_coboundary]

variable {S} {b : S.hub}

namespace ConnectingPaths
variable (L : ConnectingPaths S b)

theorem wordMap_edgeLoop (i : ι) (e : E i) : S.wordMap b (L.edgeLoop i e) = S.edgeLetter i e := by
  change S.edgeTransport.eval
    (L.viaLimb (S.toLimb _) ◇> Path.Homotopic.Quotient.refl _ ◇> (L.viaHub (S.toHub _)).symm) = _
  dsimp only [viaLimb, viaHub]; rw [trans_refl]
  rw [Transport.eval_trans, Transport.eval_trans, Transport.eval_symm, eval_on_hub, eval_on_hub,
    eval_on_limb]
  simp only [limbBasepoint, treeBasepoint, limbGauge_basepoint, edgeLetter_tree, inv_one, mul_one,
      one_mul]

def generatorsMap : FreeGroup S.NonTreeEdge →* LoopGroup X b :=
  FreeGroup.lift (fun e : S.NonTreeEdge => L.edgeLoop e.1 e.2.val)

@[simp] theorem generatorsMap_of (i e) :
    L.generatorsMap (FreeGroup.of ⟨i, e⟩) = L.edgeLoop i e.val :=
  FreeGroup.lift_apply_of ..

theorem wordMap_comp_generatorsMap : (S.wordMap b).comp L.generatorsMap = MonoidHom.id _ := by
  ext ⟨i, e⟩
  simp [L.wordMap_edgeLoop]

theorem generatorsMap_injective : Function.Injective L.generatorsMap :=
  Function.LeftInverse.injective (show Function.LeftInverse (S.wordMap b)
      L.generatorsMap from fun y =>
    DFunLike.congr_fun L.wordMap_comp_generatorsMap y)

/-- The graph-of-spaces conclusion. -/
theorem generatorsMap_bijective (h : loopsMap (inclusionMap S.hub) b = 1)
    (hh : ∀ i, L.includeLimb i = 1) :
    Function.Bijective L.generatorsMap := by
  refine ⟨L.generatorsMap_injective, MonoidHom.range_eq_top.mp (L.eq_top_of_contains _ ?_ ?_ ?_)⟩
  · exact MonoidHom.range_eq_bot_iff.mpr h ▸ bot_le
  · intro i; rw [MonoidHom.range_eq_bot_iff.mpr (hh i)]; exact bot_le
  · intro i e E
    exact ⟨FreeGroup.of ⟨i, e, E⟩, L.generatorsMap_of _ ⟨e, E⟩⟩

end ConnectingPaths
end
end StarCover

end OAI.AlgebraicTopology.GroupoidVanKampen

/-! Van Kampen with kernels. These arguments include no injectivity hypotheses. -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval
open scoped PathOrder
open Path.Homotopic.Quotient
variable {X Y ι G : Type*} {E : ι → Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
variable {S : StarCover X ι E} {b : S.hub}
noncomputable section

lemma simplyConnected_of_trivial [PathConnectedSpace X] (b : X) (triv : ∀ p : LoopGroup X b,
      p = 1) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x p => ?_⟩
  let g : PathClass b x := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b x)
  have eq := triv (baseChange g (LoopGroup.mk (Path.Homotopic.Quotient.mk p)))
  have eq' : LoopGroup.mk (Path.Homotopic.Quotient.mk p) = 1 := (baseChange g).injective (by rw [map_one]; exact eq)
  rw [← Path.Homotopic.Quotient.eq]
  simpa only [LoopGroup.pathClass_mk, LoopGroup.pathClass_one, mk_refl] using congrArg
    LoopGroup.pathClass eq'

end

end OAI.AlgebraicTopology.GroupoidVanKampen
