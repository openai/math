module

public import OAI.AlgebraicTopology.HomotopySphere.Contraction
public import OAI.AlgebraicTopology.VanKampen.UniversalProperty
public import Mathlib.Analysis.Normed.Module.Connected
public import OAI.AlgebraicTopology.NestedSubspaces

namespace OAI

@[expose] public section
/-!
# Removing a point in dimension four: simple connectivity
-/
namespace AlgebraicTopology.HomotopySphere
open Function Set Filter Topology TopologicalSpace Metric VanKampen
open scoped VanKampen Function unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {U V : Set X}
theorem isPathConnected_left [PreconnectedSpace X] [LocallyPathConnectedSpace X] (p : IsOpen U)
    (q : IsOpen V) (t : U ∪ V = univ) (h : IsPathConnected (U ∩ V)) : IsPathConnected U := by
 apply p.isConnected_iff_isPathConnected.mp; refine ⟨h.nonempty.mono inter_subset_left, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
 intro x y hx hy u r; have a {x y : Set X} (hx : IsOpen x) (hy : IsOpen y) (u : U ⊆ x ∪ y) (r : U ∩ (x ∩ y) =∅) (d : U ∩ V ⊆ x) : U ⊆ x := by
   let G := (x ∩ U) ∪ V; let H := y ∩ U; have k {a : X} (v : a ∈ x) (h : a ∈ H) : False := show a ∈ (∅: Set X) from r ▸ (show a ∈ U ∩ (x ∩ y) from ⟨h.2, v, h.1⟩); have z : Disjoint G H := disjoint_left.mpr (fun a r h => r.elim (fun v => k v.1 h) (fun v => k (d ⟨h.2, v⟩) h)); have l : (univ : Set X) ⊆ G ∪ H := fun v _ => (show v ∈ U ∪ V from t ▸ mem_univ _).elim (fun t => (u t).elim (fun p => Or.inl (.inl ⟨p, t⟩)) (fun p => Or.inr ⟨p, t⟩)) (fun v => Or.inl (.inr v)); rcases IsPreconnected.subset_or_subset ((hx.inter p).union q) (hy.inter p) z l isPreconnected_univ with l|l
   · exact fun x t => (u t).resolve_right (fun p => disjoint_left.mp z (l (mem_univ x)) ⟨p, t⟩)
   obtain ⟨x, z'⟩ := h.nonempty; exact (k (d z') (l (mem_univ x))).elim
 rcases isPreconnected_iff_subset_of_disjoint.mp h.isConnected.isPreconnected x y hx hy (inter_subset_left.trans u) (eq_empty_iff_forall_notMem.mpr fun a b => (show a ∈ (∅: Set X) from r ▸ ⟨b.1.1, b.2⟩)) with k|k; exact Or.inl (a hx hy u r k); exact Or.inr (a hy hx (union_comm x y ▸ u) (by rw [inter_comm y x, r]) k)

section
-- binary cover lemma use VanKampen.StarCover. A point x one of many. Distinct directions.
lemma simplyConnected_of_trivial_loops (x : X) [PathConnectedSpace X]
    (s : Subsingleton (Loops X x)) : SimplyConnectedSpace X := by
 rw [simply_connected_iff_paths_homotopic]; refine ⟨inferInstance, fun a b => ⟨fun p q =>?_⟩⟩; let u := Transport.normalizedPathClass x a; let v := Transport.normalizedPathClass b x; have e : u ▷ p ▷ v = u ▷ q ▷ v := congrArg toPathClass (show toLoop (u ▷ p ▷ v) = toLoop (u ▷ q ▷ v) from Subsingleton.elim ..); calc
     _ = u.symm ▷ (u ▷ p ▷ v) ▷ v.symm := by simp
     _ = _ := by rw [e]; simp
def coverData [PathConnectedSpace (↥U)] [PathConnectedSpace (↥V)]
    [PathConnectedSpace (↥(U ∩ V))] (p : IsOpen U) (q : IsOpen V) (e : U ∪ V = univ) :
    VanKampen.StarCover Unit Unit X := by
 let x := Classical.arbitrary (↥(U ∩ V)); exact {
 U := U
 openU := p
 V _ := V
 openV _ := q
 E _ _ := U ∩ V
 overlap_subset_left _ _ := inter_subset_left
 overlap_subset_right _ _ := inter_subset_right
 openE _ _ := p.inter q
 center := ⟨x.val, x.prop.1⟩
 sideBasepoint _ := ⟨x.val, x.prop.2⟩
 overlapBasepoint _ _ := x
 preferred := ()
 leftPath := fun _ _ => Transport.normalizedPathClass ..
 rightPath := fun _ _ => Transport.normalizedPathClass ..
 common h p := ⟨(), h, p⟩
 cover z := (show z ∈ U ∪ V from e ▸ mem_univ _).imp_right (fun v => ⟨(), v⟩)
 disjoint_sides _ _ h := (h (Subsingleton.elim ..)).elim
 disjoint_overlaps _ _ _ h := (h (Subsingleton.elim ..)).elim
 connU := inferInstance
 connV _ := inferInstance
 connE _ _ := inferInstance }
private lemma subsingleton_loops (Y : Type*) [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y) :
    Subsingleton (Loops Y y) := inferInstance

lemma simplyConnected_union [SimplyConnectedSpace (↥U)] [SimplyConnectedSpace (↥V)]
    (p : IsOpen U) (q : IsOpen V) (e : U ∪ V = univ) [PathConnectedSpace (↥(U ∩ V))] :
    SimplyConnectedSpace X := by
 let b := coverData p q e; have h : MonoidHom.id (Loops X b.basepoint) = (1 : Loops X b.basepoint →* Loops X b.basepoint) := by
   apply VanKampen.StarCover.unique_lift (P := b); have : Subsingleton b.CenterGroup := subsingleton_loops (↥U) _; ext z; rw [Subsingleton.elim z 1, map_one, map_one]; intro i; have : Subsingleton (b.SideGroup i) := subsingleton_loops (↥V) _; ext z; rw [Subsingleton.elim z 1, map_one, map_one]; intro i j; rw [Subsingleton.elim j b.preferred, b.stableLetter_preferred, map_one, map_one]
 let := b.connected; exact simplyConnected_of_trivial_loops _ ⟨fun x y => (show x = 1 from DFunLike.congr_fun h x).trans (show y = 1 from DFunLike.congr_fun h y).symm⟩
lemma simplyConnected_of_union [SimplyConnectedSpace X] [PathConnectedSpace (↥V)]
    [LocallyPathConnectedSpace X] (p : IsOpen U) (q : IsOpen V) (e : U ∪ V = univ)
    [SimplyConnectedSpace (↥(U ∩ V))] : SimplyConnectedSpace (↥U) := by
 let k : PathConnectedSpace (↥U) := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_left p q e (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)); let b := coverData p q e; suffices e : Subsingleton b.CenterGroup from simplyConnected_of_trivial_loops (X :=↥U) (show ↥U from b.center) e
 let l := MonoidHom.id b.CenterGroup; obtain ⟨F, v, t⟩ := VanKampen.StarCover.exists_lift (P := b) (f := l) (g := fun _ => 1) (l := fun _ _ => 1) (by refine ⟨fun _ => rfl,?_⟩; intro i j h; have : Subsingleton (Loops (b.E i j) (b.overlapBasepoint i j)) := subsingleton_loops (↥(U ∩ V)) _; rw [Subsingleton.elim h 1, map_one, map_one, map_one, map_one, map_one]; rfl); have u (x : b.CenterGroup) := DFunLike.congr_fun v x; exact ⟨fun x y => (u x).symm.trans ((congrArg F (Subsingleton.elim (b.fromU x) (b.fromU y))).trans (u y))⟩
end

-- puncture Eu^4 (here split). remove nonnegative or nonpositive half-line. Each remaining domain in ambient plane is star-convex open. Overlap connected.
abbrev fourSpace := ℝ × (Fin 3 → ℝ)
abbrev puncturedSet (p : X) : Set X := {p}ᶜ
def puncturedSpace := puncturedSet (0:fourSpace) -- type? infer: Set E
namespace puncturedSpace
local notation "G" => (Fin 3→ℝ)
local notation "O" => isOpen_compl_singleton
def right : Set fourSpace := {x | 0<x.1 ∨ x.2 ≠ 0}
lemma open_right : IsOpen right :=
    (isOpen_lt continuous_const continuous_fst).union (isOpen_ne_fun continuous_snd continuous_const)
def basepoint : fourSpace := (1, 0)
lemma basepoint_mem : basepoint ∈ right := Or.inl zero_lt_one
lemma right_subset : right ⊆ puncturedSpace := by rintro ⟨x, y⟩ h (v : (x, y) = (0 : fourSpace)); obtain rfl : x = 0 := congrArg Prod.fst v; obtain rfl : y = 0 := congrArg Prod.snd v; exact h.elim (fun p => lt_irrefl (0 : ℝ) p) (fun p => p rfl)
lemma contractible_right : ContractibleSpace (↥right) := by
 apply StarConvex.contractibleSpace (x := basepoint) _ ⟨basepoint, basepoint_mem⟩; rintro ⟨s, v⟩ p a b k e r; by_cases w : b = 0; rw [w, show a = 1 from (add_zero a) ▸ (show a+0 = 1 from w ▸ r), zero_smul, one_smul, add_zero]; exact basepoint_mem; rcases p with h|h; left; change 0<a*1+b*s; have g : 0<b := lt_of_le_of_ne e (Ne.symm w); have h' : 0<s := h; nlinarith
 right; change a • (0 : G)+ b • v ≠ 0; rw [smul_zero, zero_add]; exact smul_ne_zero w h
def reflection : fourSpace ≃ₜ fourSpace := Homeomorph.neg fourSpace
def left : Set fourSpace := reflection ⁻¹' right
def reflectionEquiv : (↥left)≃ₜ(↥right):= reflection.subtype (fun _=> Iff.rfl)
lemma left_subset : left ⊆ puncturedSpace := by intro x p a; obtain rfl : x = (0 : fourSpace) := a; exact right_subset p (show reflection 0 = (0 : fourSpace) from neg_zero)
instance pathConnected_puncture : PathConnectedSpace (puncturedSet (0 : G)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank (E := G) (by rw [← Module.finrank_eq_rank]; norm_num) _)
lemma intersection_eq : right∩ left={x:fourSpace|x.2≠0}:= by ext x; change (_∨ _)∧ (0< -x.1 ∨ -x.2≠0) ↔ x.2≠ 0; rw [neg_ne_zero]; exact ⟨fun ⟨v,q⟩=> v.elim (fun h=> q.resolve_left (fun q=> by linarith)) id, fun d=>⟨.inr d,.inr d⟩⟩ -- wrong cannot resolve.left if s>0 and y≠0; by contradiction separately
lemma pathConnected_overlap : IsPathConnected
    (right ∩ left) := by rw [intersection_eq, show {x : fourSpace|x.2 ≠ 0} = univ ×ˢ puncturedSet (0 : G) from Set.ext fun x => (and_iff_right (mem_univ (x : fourSpace).1)).symm]; exact (show IsPathConnected (univ : Set ℝ) from isPathConnected_univ).prod ( (isPathConnected_iff_pathConnectedSpace (F := puncturedSet (0 : G))).mpr inferInstance)
-- pull up into Y
lemma simplyConnected : SimplyConnectedSpace (↥puncturedSpace) := by
 let U := (fun x : puncturedSpace => x.val) ⁻¹' right; let V := (fun x : puncturedSpace => x.val) ⁻¹' left
 have : ContractibleSpace (↥U) := (nestedSubtypeHomeomorph right_subset).contractibleSpace_iff.mpr contractible_right; have : ContractibleSpace (↥V) := ((nestedSubtypeHomeomorph left_subset).trans reflectionEquiv).contractibleSpace_iff.mpr contractible_right; have oV : IsOpen left := open_right.preimage reflection.continuous
 have : PathConnectedSpace (↥(U ∩ V)) := by
   have w : U ∩ V = subtypePreimage (right ∩ left) puncturedSpace := rfl; rw [w]; have : PathConnectedSpace (↥(right ∩ left)) := isPathConnected_iff_pathConnectedSpace.mp pathConnected_overlap; let v := nestedSubtypeHomeomorph (s := right ∩ left) (t := puncturedSpace) (inter_subset_left.trans right_subset); exact v.symm.surjective.pathConnectedSpace v.symm.continuous
 refine simplyConnected_union (U := U) (V := V) (open_right.preimage continuous_subtype_val) (oV.preimage continuous_subtype_val) (eq_univ_of_forall ?_); rintro ⟨⟨x, y⟩, l⟩; by_cases a : y = 0; swap; exact Or.inl (.inr a); subst y; have t : x ≠ 0 := fun v => l (Prod.ext v rfl); rcases lt_or_gt_of_ne t with v|v; exact Or.inr (.inl (neg_pos.mpr v)); exact Or.inl (.inl v)

end puncturedSpace
end
end AlgebraicTopology.HomotopySphere

end

end OAI
