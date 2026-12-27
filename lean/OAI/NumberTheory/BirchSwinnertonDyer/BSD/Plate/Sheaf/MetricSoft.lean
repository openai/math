module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Flexible
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Extension properties on metrizable spaces

* Flabby implies soft on paracompact Hausdorff spaces (extension of sections
  from closed subsets to open neighborhoods, then flabbiness).
* On metrizable spaces, a flabby sheaf has surjective restriction even
  for arbitrary subsets.
* There, flabbiness and softness pass to arbitrary subsets. For softness:
  given V relatively closed in U, want to extend a section over V to U.
  By extension to a neighborhood of V, we can enlarge U to an open set
  and V to its relative closure there. Exhaust U by ambient closed
  sets. Use softness to obtain a sequence of global sections agreeing
  with the given section and stabilizing on increasingly large pieces.
  This gives a section on U (cutting to finitely many degrees as needed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf

open Topology Filter Function Set TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Sheaf X} {U V : Set X}

/-! ## Proof of soft extension -/
section

variable (soft : A.Soft)
include soft

private lemma patch_aux (hu : IsClosed U) (hv : IsClosed V)
    (s t : A.Γ) (e : ∀ x ∈ U ∩ V, s x = t x) :
    ∃ w : A.Γ, (∀ x ∈ U, w x = s x) ∧ ∀ x ∈ V, w x = t x := by
  classical
  let r (x : ↥(U ∪ V)) : (A.restrict (U ∪ V)).stalk x :=
    if x.val ∈ U then s x.val else t x.val
  have g x : (A.restrict (U ∪ V)).Good x r := by
    rw [restrict_good]
    by_cases h : x.val ∈ U
    · refine ⟨s,s.good _,?_⟩
      by_cases k : x.val ∈ V
      · filter_upwards [(s.good _).eq (t.good _) (e _ ⟨h,k⟩)] with y ey m
        unfold r
        split
        · rfl
        · exact ey
      · filter_upwards [hv.isOpen_compl.mem_nhds k] with y hy m
        exact (_root_.ite_eq_left (Or.resolve_right m hy)).symm
    · exact ⟨t,t.good _,mem_of_superset (hu.isOpen_compl.mem_nhds h) fun _ hy _ => (_root_.ite_eq_right hy).symm⟩
  have j : DG.Joint _ r := by
    obtain ⟨a,ha⟩ := DG.joint_iff.mp s.joint
    obtain ⟨b,hb⟩ := DG.joint_iff.mp t.joint
    refine DG.joint_iff.mpr ⟨a ∪ b, fun i hi x => ?_⟩
    rw [Finset.mem_union,not_or] at hi
    unfold r
    split
    · exact ha _ hi.1 _
    · exact hb _ hi.2 _
  obtain ⟨w,k⟩ := soft (hu.union hv) (Γ.mk _ g j)
  have p x (h : x ∈ U ∪ V) : w x = r ⟨x,h⟩ :=
    congrArg (· ⟨x,h⟩) k
  refine ⟨w, fun x h => (p x (.inl h)).trans (_root_.ite_eq_left h), ?_⟩
  intro x h
  rw [p x (.inr h)]
  unfold r
  split
  · exact e _ ⟨‹_›,h⟩
  · rfl

variable [MetrizableSpace X]

omit soft in
private lemma exhaust_aux (o : IsOpen U) :
    ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsClosed (K n)) ∧
      (∀ n, K n ⊆ U) ∧ ∀ x ∈ U, ∃ n, K n ∈ 𝓝 x := by
  let := metrizableSpaceMetric X
  obtain ⟨r,m,p,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ⟨fun n => {x | ∀ y ∈ Uᶜ, r n ≤ dist y x},
    fun _ _ h _ hx _ k => (m.antitone h).trans (hx _ k), ?_, ?_, ?_⟩
  · intro n
    simpa only [_root_.Set.ofPred_forall] using
      (isClosed_biInter (s := Uᶜ) (f := fun y => {x | r n ≤ dist y x}) fun _ _ =>
        isClosed_le continuous_const (continuous_const.dist continuous_id))
  · intro n x h
    by_contra k
    exact ((dist_self x) ▸ (p n).trans_le (h x k) : (0:ℝ) < 0).false
  · intro x hx
    obtain ⟨d,p,h⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
    obtain ⟨n,k⟩ := (l.eventually (gt_mem_nhds p)).exists
    refine ⟨n, mem_of_superset (Metric.ball_mem_nhds x (sub_pos.mpr k)) ?_⟩
    intro z hz y hy
    by_contra! e
    exact hy (h ((dist_triangle _ _ _).trans_lt ((add_lt_add e hz).trans_eq
      (add_sub_cancel _ _))))

lemma Soft.resOn_metric {D : Set X} (cl : IsClosed D) (e : U ∩ D = V)
    (i : V ⊆ U) : Surjective (A.resOn i) := by
  intro s
  obtain ⟨W,o,j,t,rfl⟩ := s.extend_open
  obtain ⟨K,m,c,l,v⟩ := exhaust_aux (o.union cl.isOpen_compl)
  let P (n : ℕ) := {a : A.Γ // ∀ x ∈ K n ∩ D, a x = t.pad x}
  have p n : Nonempty (P n) := by
    have sub : K n ∩ D ⊆ W := fun _ hx =>
      (l n hx.1).resolve_right (fun h => h hx.2)
    obtain ⟨a,h⟩ := soft ((c n).inter cl) (A.resOn sub t)
    exact ⟨⟨a, fun x hx => by rw [t.pad_of_mem (sub hx)]; exact congrArg (· ⟨x,hx⟩) h⟩⟩
  have step n (a : P n) : ∃ b : P (n+1), ∀ x ∈ K n, b.val x = a.val x := by
    obtain ⟨b⟩ := p (n+1)
    obtain ⟨w,h,k⟩ := patch_aux soft (c n) ((c _).inter cl) a.val b.val
      fun _ hx => (a.2 _ ⟨hx.1,hx.2.2⟩).trans (b.2 _ hx.2).symm
    exact ⟨⟨w, fun _ hx => (k _ hx).trans (b.2 _ hx)⟩,h⟩
  choose f hf using step
  let u : ∀ n, P n := Nat.rec (p 0).some f
  have stab {n x} (hx : x ∈ K n) :
      ∀ᶠ k in atTop, (u n).val x = (u k).val x := by
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (hf k (u k) _ (m hk hx)).symm
  have val (x : X) : ∃ z, ∀ n, x ∈ K n → (u n).val x = z := by
    by_cases h : ∃ n, x ∈ K n
    · obtain ⟨k,h⟩ := h
      refine ⟨(u k).val x, fun n hx => ?_⟩
      obtain ⟨_,a,b⟩ := ((stab hx).and (stab h)).exists
      exact a.trans b.symm
    · exact ⟨0, fun n hx => (h ⟨n,hx⟩).elim⟩
  choose g hg using val
  refine (A.resOn j t).exists_of_good i (f := g) ?_ ?_
  · intro x hx
    have h : x ∈ W ∪ Dᶜ := or_iff_not_imp_right.mpr fun k =>
      j (e ▸ (show x ∈ U ∩ D from ⟨hx,not_not.mp k⟩))
    obtain ⟨n,k⟩ := v x h
    exact ((u n).val.good x).congr (mem_of_superset k fun _ hz => hg _ _ hz)
  · intro x
    have h : x.val ∈ U ∩ D := by rw [e]; exact x.property
    obtain ⟨n,k⟩ := v x (.inl (j x.2))
    have hx := mem_of_mem_nhds k
    have z := (u n).property x ⟨hx,h.2⟩
    exact (hg _ _ hx).symm.trans (z.trans (t.pad_of_mem (j x.2)))

end

lemma Flabby.res_extends (h : A.Flabby) (e : A.Extends U) :
    Surjective (A.res U) := by
  intro s
  obtain ⟨V,o,i,t,rfl⟩ := e s
  obtain ⟨z,rfl⟩ := h o t
  exact ⟨z,rfl⟩

lemma Flabby.soft [T2Space X] [ParacompactSpace X] (h : A.Flabby) : A.Soft :=
  fun _ k => h.res_extends (A.extends_closed k)

variable [MetrizableSpace X]

lemma Flabby.res_any (h : A.Flabby) (U : Set X) : Surjective (A.res U) :=
  h.res_extends (A.extends_metrizable U)

lemma Flabby.resOn_any (h : A.Flabby) (i : V ⊆ U) : Surjective (A.resOn i) := by
  intro s
  obtain ⟨z,rfl⟩ := h.res_any _ s
  exact ⟨A.res U z,rfl⟩

lemma Flabby.pull_metric (h : A.Flabby) (f : CMap Y X) (hf : IsInducing f) :
    (A.pull f).Flabby :=
  have k : A.Flexible (fun _ => True) := fun _ _ => h.res_any _
  k.pull f hf (fun _ _ => trivial)

lemma Flabby.restrict_metric (h : A.Flabby) (U : Set X) : (A.restrict U).Flabby :=
  h.pull_metric _ .subtypeVal

lemma Soft.pull_metric (h : A.Soft) (f : CMap Y X) (hf : IsInducing f) :
    (A.pull f).Soft := by
  intro V cl t
  obtain ⟨D,d,rfl⟩ := hf.isClosed_iff.mp cl
  have m : MapsTo f (f ⁻¹' D) (range f ∩ D) := fun y hy => ⟨⟨y,rfl⟩,hy⟩
  have r : SurjOn f (f ⁻¹' D) (range f ∩ D) := by
    rintro _ ⟨⟨y,rfl⟩,k⟩
    exact ⟨y,k,rfl⟩
  obtain ⟨s,rfl⟩ := (A.toPull_ΓOn_bijective f hf m r).2 t
  obtain ⟨z,rfl⟩ := h.resOn_metric d rfl inter_subset_left s
  have u : MapsTo f univ (range f) := fun y _ => ⟨y,rfl⟩
  obtain ⟨a,e⟩ := (A.pull f).res_univ_bijective.2 ((A.toPull f).ΓOn u z)
  exact ⟨a, congrArg ((A.pull f).resOn (subset_univ _)) e⟩

lemma Soft.restrict_metric (h : A.Soft) (U : Set X) : (A.restrict U).Soft :=
  h.pull_metric _ .subtypeVal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf
