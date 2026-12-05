module

public import OAI.GeometricTopology.EmbeddedArc.Isotopy
public import OAI.DifferentialTopology.Handles.RegularSheets

/-! Homotopies with prescribed values at marked points. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable {X : Type} [TopologicalSpace X]
variable {U V S N : Set X}
abbrev clampToInterval (r : ℝ) : timeParameter := projIcc (0 : ℝ) 1 zero_le_one r
@[simp] lemma clamp_coe (x : timeParameter) : clampToInterval x.val = x := projIcc_of_mem _ x.prop
@[simp] lemma clamp_zero : clampToInterval 0 = 0 := clamp_coe 0
@[simp] lemma clamp_one : clampToInterval 1 = 1 := clamp_coe 1

lemma exists_boundaryFraming {f g : timeParameter → X} (a : InessentialIn U N) (s : N ⊆ U)
   (u : ContinuousInto f N) (v : ContinuousInto g N) (e : f 0 = g 0) (w : f 1 = g 1) :
   ∃ V, RelativePathHomotopy U f g V :=
   TransportEquivalent.exists_relative_homotopy (fun _ h => TrivialHolonomyOn.transport_eq (h.restrict s) (a _ h) u v e w) (u.mono s) (v.mono s) e w

variable {a b : ℝ} {f : ℝ → X}
lemma exists_relative_segment_homotopy (h : a<b)
    (q : InessentialIn U N) (s : N ⊆ U)
    (c : ContinuousOn f (Icc a b)) (m : MapsTo f (Icc a b) N)
    (p : JoinedIn V (f a) (f b))
    (l : V ⊆ N) :
  ∃ g : ℝ×ℝ → X,
    ContinuousOn g (parameterInterval ×ˢ Icc a b) ∧ MapsTo g (parameterInterval ×ˢ Icc a b) U ∧
    (∀ t ∈ Icc a b, g (0, t) = f t ∧ g (1, t) ∈ V) ∧
    (∀ x ∈ parameterInterval, g (x, a) = f a ∧ g (x, b) = f b) := by
 let j : timeParameter → ℝ := fun x => a+x.val*(b-a)

 have d : 0<b-a := sub_pos.mpr h
 have u : ContinuousInto (f ∘ j) N := by
   have r (x : timeParameter) : j x ∈ Icc a b := by dsimp[j]; constructor<;>nlinarith[x.prop.1, x.prop.2]
   exact ⟨c.comp_continuous (by unfold j; fun_prop) r, fun x => m (r x)⟩
 obtain ⟨k, e⟩ := p
 obtain ⟨G, g⟩ := exists_boundaryFraming q s u
    (ContinuousInto.mk k.continuous (fun x => l (e x))) (by simp[j]) (by simp[j])

 let w r := clampToInterval ((r-a)/(b-a))
 have v {r} (m : r ∈ Icc a b) : j (w r) = r := by
   have z : (r-a)/(b-a) ∈ parameterInterval := ⟨div_nonneg (sub_nonneg.mpr m.1) d.le,
      (div_le_one d).mpr (sub_le_sub_right m.2 _)⟩
   dsimp only[j, w, clampToInterval]; rw [projIcc_of_mem _ z]
   show a+(r-a)/(b-a)*(b-a) = r
   rw [div_mul_cancel₀ _ d.ne']; abel
 have t : Continuous w := by dsimp[w, clampToInterval]; exact continuous_projIcc.comp (by fun_prop)

 refine ⟨(fun z => G (clampToInterval z.1, w z.2)), (g.continuous.comp (continuous_projIcc.prodMap t)).continuousOn,
      fun _ _ => g.mapsInto _,?_,?_⟩
 · intro x p; simpa [g.left, g.right, v p] using (e (w x))
 intro x p
 simp[w, div_self d.ne', g.startFixed, g.endFixed, j]

variable {r : ℝ} {P T : Set ℝ}
abbrev initialInterval (r : ℝ) := Icc (0 : ℝ) r
def RelativePathHomotopy (U V : Set X) (f : ℝ → X) (r : ℝ) (P T : Set ℝ) : Prop :=
   ∃ g : ℝ×ℝ → X, ContinuousOn g (parameterInterval ×ˢ initialInterval r) ∧ MapsTo g (parameterInterval ×ˢ initialInterval r) U ∧
    (∀ t ∈ initialInterval r, g (0, t) = f t) ∧ (∀ x ∈ parameterInterval,∀ t ∈ P, g (x, t) = f t) ∧
    ∀ t ∈ initialInterval r, g (1, t) ∈ V ∨ (t ∉ T ∧ f t ∉ V)

lemma extend_homotopy_across_gap (h : a<b)
   (c : ContinuousOn f (Icc a b)) (m : MapsTo f (Icc a b) N)
   (p : JoinedIn V (f a) (f b))
   (l : V ⊆ N) (q : InessentialIn U N) (s : N ⊆ U)
   (d : a ∈ P) (e : b ∈ P) (u : Disjoint P (Ioo a b))
   (v : RelativePathHomotopy U V f r P T) : RelativePathHomotopy U V f r P (Ioo a b ∪ T) := by
 classical
 obtain ⟨g, w, z, z₀, z₁⟩ := exists_relative_segment_homotopy h q s c m p l
 obtain ⟨F, j, t, x₀, x₁, x₂⟩ := v
 let K := Prod.snd (α := ℝ) ⁻¹' Ioo a b
 have o : IsOpen K := isOpen_Ioo.preimage continuous_snd
 have n : closure K ⊆ Prod.snd ⁻¹' Icc a b :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self)
       (isClosed_Icc.preimage continuous_snd)

 refine ⟨K.piecewise g F,
    ContinuousOn.piecewise ?_ (w.mono fun _ v => ⟨v.1.1, n v.2⟩) (j.mono inter_subset_left),?_,?_,?_,?_⟩
 · rw [o.frontier_eq]
   rintro ⟨x, y⟩ ⟨⟨k, _⟩, b', k'⟩
   obtain rfl | rfl : y = a ∨ y = b := by
     obtain ⟨u, v⟩ := n b'
     by_contra! t; exact k' ⟨lt_of_le_of_ne u (Ne.symm t.1), lt_of_le_of_ne v t.2⟩
   · exact (z₁ x k).1.trans (x₁ _ k _ d).symm
   exact (z₁ x k).2.trans (x₁ _ k _ e).symm
 · exact fun a b => by
      by_cases e : a ∈ K
      · rw[piecewise_eq_of_mem _ _ _ e]; exact z ⟨b.1, Ioo_subset_Icc_self e⟩
      rw[piecewise_eq_of_notMem _ _ _ e]; exact t b
 · intro y y'
   by_cases r : (0, y) ∈ K
   · rw[piecewise_eq_of_mem _ _ _ r]; exact (z₀ _ (Ioo_subset_Icc_self r)).1
   rw[piecewise_eq_of_notMem _ _ _ r]; exact x₀ y y'
 · intro x r t s
   rw[piecewise_eq_of_notMem _ _ _ (show (x, t) ∉ K from disjoint_left.mp u s)]
   exact x₁ _ r _ s

 intro y s
 by_cases a : (1, y) ∈ K
 · rw[piecewise_eq_of_mem _ _ _ a]; exact Or.inl (z₀ _ (Ioo_subset_Icc_self a)).2
 rw[piecewise_eq_of_notMem _ _ _ a]
 exact (x₂ _ s).imp id fun m => ⟨fun r => m.1 (r.resolve_left a), m.2⟩

def gaps (P : Set ℝ) : Set (ℝ×ℝ) := {z|z.1<z.2 ∧ z.1 ∈ P ∧ z.2 ∈ P ∧ Disjoint P (Ioo z.1 z.2)}

lemma gaps_cover_complement (p : IsCompact P) (d : 0 ∈ P) (h : r ∈ P) :
   initialInterval r\P ⊆⋃z ∈ gaps P, Ioo z.1 z.2 := by
 rintro x ⟨⟨l, u⟩, n⟩
 obtain ⟨a, e, v⟩ := (p.inter_right (isClosed_Iic (a := x))).exists_isMaxOn ⟨0, d, l⟩
     (continuous_id (X := ℝ)).continuousOn
 obtain ⟨b, f, w⟩ := (p.inter_right (isClosed_Ici (a := x))).exists_isMinOn ⟨r, h, u⟩
     (continuous_id (X := ℝ)).continuousOn

 have s : a<x := lt_of_le_of_ne e.2 fun m => n (m ▸ e.1)
 have t : x<b := lt_of_le_of_ne f.2 fun m => n (m.symm ▸ f.1)
 refine mem_iUnion₂.mpr ⟨(a, b), ⟨s.trans t, e.1, f.1, disjoint_left.mpr ?_⟩, s, t⟩
 intro y y' z
 rcases le_total y x with q|q
 · exact z.1.not_ge (v ⟨y', q⟩)
 exact z.2.not_ge (w ⟨y', q⟩)

lemma exists_relative_homotopy_into (p : IsCompact P) (d : 0 ∈ P) (h : r ∈ P)
    (t : P ⊆ initialInterval r)
   (q : InessentialIn U N) (s : N ⊆ U)
   (c : ContinuousOn f (initialInterval r)) (m : MapsTo f (initialInterval r) N)
   (o : IsOpen V) (a : MapsTo f P V) (r': V ⊆ N) (connected :∀ x ∈ P,∀ y ∈ P, JoinedIn V (f x) (f y)) :
  ∃ F : ℝ×ℝ → X, ContinuousOn F (parameterInterval ×ˢ initialInterval r) ∧ MapsTo F (parameterInterval ×ˢ initialInterval r) U ∧
    (∀ t ∈ initialInterval r, F (0, t) = f t ∧ F (1, t) ∈ V) ∧ (∀ x ∈ parameterInterval,∀ t ∈ P, F (x, t) = f t) := by
 have k : IsCompact (initialInterval r\ (f ⁻¹' V)) := by
   apply isCompact_Icc.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed isClosed_Icc o.isClosed_compl) inter_subset_left
 obtain ⟨S, y, b, e⟩ := k.elim_finite_subcover_image
    (b := gaps P) (c := fun i => Ioo i.1 i.2) (fun _ _ => isOpen_Ioo)
    (fun _ w => gaps_cover_complement p d h ⟨w.1, mt (fun u => a u) w.2⟩)

 have u : RelativePathHomotopy U V f r P (⋃i ∈ S, Ioo i.1 i.2) := by
   clear e; induction S, b using Set.Finite.induction_on with
   | empty =>
     refine ⟨fun z => f z.2, c.comp continuous_snd.continuousOn (fun _ y => y.2), fun _ y => s (m y.2),
        fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ =>?_⟩
     simp; exact em _
   | @insert i S _ _ ih =>
     obtain ⟨w, z₁, z₂, z₃⟩ := y (mem_insert i S)
     have l : Icc i.1 i.2 ⊆ initialInterval r := Icc_subset_Icc (t z₁).1 (t z₂).2
     rw [biUnion_insert]
     exact extend_homotopy_across_gap w (c.mono l) (m.mono_left l)
        (connected _ z₁ _ z₂) r' q s z₁ z₂ z₃ (ih ((subset_insert _ _).trans y))

 obtain ⟨F, c, m, l, r', z⟩ := u
 refine ⟨_, c, m, fun x p => ⟨l _ p,?_⟩, r'⟩
 exact (z _ p).resolve_right fun u => u.1 (e ⟨p, u.2⟩)

def foldTime (x : ℝ) : ℝ := min x (2-x)
lemma foldTime_eq_self {x : ℝ} (u : x ∈ parameterInterval) : foldTime x = x :=
    min_eq_left (by linarith[u.2])
lemma foldTime_mem {x : ℝ} (u : x ∈ initialInterval 2) : foldTime x ∈ parameterInterval := by
 refine ⟨le_min u.1 (by linarith[u.2]), min_le_iff.mpr ?_⟩
 by_cases d : x ≤ 1; exact Or.inl d
 exact Or.inr (by linarith)

theorem extend_graph [T2Space X][LocallyPathConnectedSpace X]
   {K : Set X}
   (q : InessentialIn U N) (s : N ⊆ U)
   (c : ContinuousOn f parameterInterval) (m : MapsTo f parameterInterval N)
   (o : IsOpen N) (v : IsOpen V) (e : K ⊆ N ∩ V)
   (j : IsCompact K) (b : IsPreconnected K)
   (h : f 0 ∈ K) :
   ∃ F : ℝ×ℝ → X, ContinuousOn F GeometricTopology.EmbeddedArc.parameterSquare ∧ MapsTo F GeometricTopology.EmbeddedArc.parameterSquare U ∧
      EqOn F (f ∘ Prod.snd) (fixedLocus (parameterInterval ∩ f ⁻¹' K)) ∧
      MapsTo F terminalEdge V := by

 obtain ⟨W, g, l, d⟩ := exists_joined_neighborhood b (o.inter v) e
 let L := N ∩ V
 let f' := f ∘ foldTime
 have u : ContinuousOn f' (initialInterval 2) := c.comp (by unfold foldTime; fun_prop) (fun _ t => foldTime_mem t)
 have a := u.preimage_isClosed_of_isClosed isClosed_Icc j.isClosed

 obtain ⟨G, z, n, w, y⟩ := exists_relative_homotopy_into
    (isCompact_Icc.of_isClosed_subset a inter_subset_left)
    (show _ by simpa [initialInterval, f', foldTime]) (show _ by norm_num[initialInterval, f', foldTime, h])
    inter_subset_left q s u (m.comp (fun x h => foldTime_mem h)) (o.inter v)
      (fun _ u => e u.2) inter_subset_left (fun _ u _ v => d _ (l u.2) _ (l v.2))
 have R : parameterInterval ⊆ initialInterval 2 := Icc_subset_Icc le_rfl (by norm_num)
 refine ⟨G, z.mono (prod_mono_right R), n.mono_left (prod_mono_right R),?_,?_⟩
 · rintro ⟨x, t⟩ (⟨p, k⟩|⟨p, k⟩)
   · change x = 0 at p
     subst x; simpa [f', foldTime_eq_self k] using (w _ (R k)).1
   exact Eq.trans (y x p t ⟨R k.1, by simpa [f', foldTime_eq_self k.1] using k.2⟩) (by simp[f', foldTime_eq_self k.1])
 rintro ⟨x, t⟩ ⟨u, p⟩; obtain rfl : x = 1 := u
 exact (w t (R p)).2.2

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
