module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Rinse


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical
universe v u
variable {I : Type}

namespace Mesh
open Shape FM
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable {M : Mesh I L}
variable {q : Shape I} {P : I → Band}
variable {e d : Edge I} {i j z : I} {b : ℝ}
variable {f g : L ⟶ L} {u : El L}
variable {S T U : Finset I}

namespace Cutting

variable (r : Cutting M) {N : Subobject L}

/-! ## Comparing low intervals -/

/-- All low except possibly j ⇒ specifically on the tail.
Ignore part on Z. -/
lemma collect (j : I) {Z : Zone I} (hu : u ∈ r.Q)
    (k : ∀ i ∈ r.S, i ≠ j → u ∈ r.low i ⊔ M.paint Z) :
    u ∈ r.comb r.S ⊔ M.paint Z := by
  have all : ∀ᶠ x in M.cuts.supp u,
      ∀ i ∈ r.S, i ≠ j → x i ∈ r.P i ∨ x ∈ Z := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro hi
    rw [Filter.eventually_all]
    intro d
    have h := k i hi d
    rw [low, ← paint_sup, ← M.supp] at h
    exact h.mono fun _ h => h.imp_left fun l => mem_stripe.mp l.2
  rw [comb, ← paint_sup, ← M.supp]
  refine (all.and (M.supp_box.mpr hu)).mono fun x h => ?_
  by_cases hx : x ∈ Z
  · exact .inr hx
  refine .inl ⟨h.2,mem_tail.mpr ?_⟩
  intro i hi k hk d
  by_cases l : i = j
  · subst i
    exact .inr ((h.1 k hk d.symm).resolve_right hx)
  · exact .inl ((h.1 i hi l).resolve_right hx)

/-- Change one interval, at j. Suppose u was on old tail; reduce at
pair ij. Then outside 'low i' we're already on the new tail, because
'low i or low z' was preserved for z off that pair. -/
lemma finish_pair
    (same : ∀ i, i ≠ e.j → P i = r.P i)
    (he : e ∈ edges r.S) (hf : r.Sweeps {e.i,e.j} f)
    (hu : u ∈ r.Q) (old : u ∈ M.paint (tail P r.S)) :
    ap f u ∈ r.comb r.S ⊔ r.low e.i := by
  apply r.collect e.i (hf.box hu)
  intro z hz d
  rw [sup_comm]
  change ap f u ∈ r.low e.i ⊔ r.low z
  by_cases l : z = e.j
  · rw [l, ← r.comb_pair]
    exact hf.lands hu
  · have hi := (mem_edges.mp he).1
    apply (hf.keeps hi).sup (hf.keeps hz)
    rw [low,low, ← M.paint_sup, ← inf_sup_left, ← M.supp]
    refine ((M.supp_box.mpr hu).and (M.supp.mpr old)).mono fun x h => ⟨h.1,?_⟩
    change x ∈ stripe r.P e.i ⊔ stripe r.P z
    rw [Zone.mem_sup,mem_stripe,mem_stripe, ← same _ e.ne, ← same z l]
    exact mem_tail.mp h.2 _ hi z hz d.symm

/-- Suppose we can detect tail classes, i.e. if zero (mem N) then
actually high. Thus: if already on tail outside 'low i', and zero,
then high outside 'low i'. -/
lemma detect_modulo
    (kill : r.null r.S ≤ N) (detect : r.comb r.S ⊓ N ≤ M.highPart b)
    (hi : i ∈ r.S) (zero : u ∈ N) (hu : u ∈ r.comb r.S ⊔ r.low i) :
    u ∈ r.low i ⊔ M.highPart b := by
  obtain ⟨g,hg⟩ := r.sweep Finset.Subset.rfl
  have hq := mem_of_le (sup_le r.comb_le r.low_le) hu
  have gn : ap g u ∈ N := by
    rw [← sub_sub_cancel u (ap g u)]
    exact N.sub_mem zero (mem_of_le kill (hg.neutral hq))
  have high := mem_of_le detect (mem_inf.mpr ⟨hg.lands hq,gn⟩)
  refine mem_sup.mpr ⟨u - ap g u,?_,_,high,sub_add_cancel ..⟩
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hu
  rw [map_add,hg.fix hv,add_sub_add_left_eq_sub]
  exact (r.low i).sub_mem hw (hg.keeps hi hw)

lemma with_error {α : Type*} [Lattice α] [IsModularLattice α] {A B E : α}
    (le : E ≤ B) (d : A ⊓ B ≤ E) :
    (A ⊔ E) ⊓ B ≤ E := by
  rw [sup_comm, sup_inf_assoc_of_le _ le]
  exact sup_le le_rfl d

/-- Detection with one interval changed. -/
lemma change_one
    (kill : r.null r.S ≤ N) (cut : M.highPart b ≤ N)
    (detect : r.comb r.S ⊓ N ≤ M.highPart b)
    (hj : j ∈ r.S) (same : ∀ i, i ≠ j → P i = r.P i)
    (width : widths P = widths r.P)
    (hu : u ∈ r.Q) (old : u ∈ M.paint (tail P r.S)) (zero : u ∈ N) :
    u ∈ M.highPart b := by
  apply mem_of_le (with_error cut detect)
  refine mem_inf.mpr ⟨r.collect j hu ?_,zero⟩
  intro i hi d
  let e : Edge I := ⟨i,j,d⟩
  have he : e ∈ edges r.S := mem_edges.mpr ⟨hi,hj⟩
  obtain ⟨f,hf⟩ := r.pair he
  have diff := hf.neutral hu
  have fn : ap f u ∈ N := by
    rw [← sub_sub_cancel u (ap f u)]
    exact N.sub_mem zero (mem_of_le ((r.null_mono (edge_in he)).trans kill) diff)

  -- New detection shows f u low at i (mod high).
  have out : ap f u ∈ r.low i ⊔ M.highPart b :=
    r.detect_modulo kill detect hi fn (r.finish_pair (e := e) same he hf hu old)

  -- So it is even on the old pair tail. By strict pair uniqueness,
  -- the reduction changed nothing (still mod high).
  let V := M.paint (tail P {e.i,e.j})
  have vu : u ∈ V := mem_of_le (M.paint_mono (fun _ h => mem_tail.mpr fun a ha c hc =>
    mem_tail.mp h a (edge_in he ha) c (edge_in he hc))) old
  have vl : r.low i ≤ V := by
    unfold V low
    rw [tail_pair]
    have k : stripe P e.i = stripe r.P i := by unfold stripe; rw [same e.i d]
    rw [k]
    exact M.paint_mono (inf_le_right.trans le_sup_left)
  have dv : u - ap f u ∈ V ⊔ M.highPart b :=
    Subobject.sub_mem _ (mem_of_le le_sup_left vu)
      (mem_of_le (sup_le_sup vl le_rfl) out)
  have dh : u - ap f u ∈ M.highPart b := by
    obtain ⟨z,hz⟩ := r.pair_spare e
    apply mem_of_le (with_error le_sup_right (M.tail_injects r.inj hz P b))
    rw [width]
    exact mem_inf.mpr ⟨dv,mem_of_le (M.rel_clique.trans le_sup_left) diff⟩

  rw [← sub_add_cancel u (ap f u)]
  exact Subobject.add_mem _ (mem_of_le le_sup_right dh) out

/-! ## Lowering starts and assembling -/

/-- Detection for witnesses inside larger quadrant, by lowering
starts on one vertex of S at a time. -/
lemma lower {y : I → ℝ} (l : r.q ≤ rays y) (sub : T ⊆ r.S)
    (rest : ∀ i ∈ r.S, i ∉ T → y i = (r.P i).lo) :
    r.comb r.S ⊓ (M.rel (widths r.P) r.S (M.box (rays y)) ⊔ M.highPart b) ≤
      M.highPart b := by
  induction T using Finset.induction generalizing r with
  | empty =>
    let s : Cutting M :=
      { r with q := rays y
               align := fun i hi => by simp [rest i hi] }
    have v : r.comb r.S ≤ s.comb s.S :=
      M.paint_mono (inf_le_inf (zone_mono l) le_rfl)
    exact (inf_le_inf v le_rfl).trans s.local_injects
  | @insert j T _ ih =>
    let q' := r.q.set j (.ray (y j))
    have qq : r.q ≤ q' := le_set (l j)
    have qy : q' ≤ rays y := set_le_iff.mpr ⟨le_rfl,fun i _ => l i⟩
    let P' := Function.update r.P j ((r.P j).move (y j))
    have same : ∀ i, i ≠ j → r.P i = P' i := fun i d => by simp [P',d]
    have width : widths r.P = widths P' := by
      funext i
      by_cases d : i = j
      · simp [d,P',widths,Band.move]
      · rw [widths,widths,same _ d]
    have align : ∀ i ∈ r.S, i ∈ q'.active ∧ q'.lo i = (P' i).lo := by
      intro i hi
      have k := r.align i hi
      refine ⟨active_mono qq k.1,?_⟩
      by_cases d : i = j
      · simp [d,lo,q',P',Band.move]
      · rw [← same _ d]
        simpa [lo,q',d] using k.2
    let s : Cutting M := { r with q := q', P := P', align }
    have start : ∀ i ∈ r.S, i ∉ T → y i = (P' i).lo := by
      intro i hi ni
      by_cases d : i = j
      · simp [d,P',Band.move]
      · rw [← same _ d]
        exact rest i hi (by simp [d,ni])
    have detect := ih s qy ((Finset.subset_insert ..).trans sub) start
    rw [width]
    refine FM.le_iff.mpr fun {u} hu => ?_
    obtain ⟨t,k⟩ := mem_inf.mp hu
    refine s.change_one ?_ le_sup_right detect (sub (Finset.mem_insert_self ..)) same width
      (mem_of_le (r.comb_le.trans (M.mono qq)) t) (mem_of_le r.comb_tail t) k
    exact (M.rel_mono Finset.Subset.rfl (fun _ _ => le_rfl) (M.mono qy)).trans le_sup_left

lemma global_injects :
    r.comb r.S ⊓ (M.clique (widths r.P) r.S ⊔ M.highPart b) ≤ M.highPart b := by
  let x := r.q.lo
  let V (n) := M.rel (widths r.P) r.S (M.whole x n) ⊔ M.highPart b
  have vm : Monotone V := fun _ _ h =>
    sup_le_sup (M.rel_mono Finset.Subset.rfl (fun _ _ => le_rfl) (M.whole_mono h)) le_rfl
  have v : M.clique (widths r.P) r.S ⊔ M.highPart b ≤ ⨆ n, V n := by
    refine sup_le (Finset.sup_le ?_) (le_sup_right.trans (le_iSup V 0))
    intro e he
    rw [← M.iSup_inf_whole (M.K e _) x]
    apply iSup_mono
    intro n
    rw [inf_comm]
    obtain ⟨hi,hj⟩ := mem_edges.mp he
    exact (M.to_rel e hi hj).trans le_sup_left
  refine (inf_le_inf le_rfl v).trans ?_
  rw [Subobject.inf_iSup_of_monotone vm]
  refine iSup_le fun n => r.lower (y := Shape.shift x n) ?_ Finset.Subset.rfl ?_
  · exact le_rays.mpr shift_le
  · exact fun _ hi ni => (ni hi).elim

end Cutting

variable (M)

/-- The quadrant tail injects even in the global clique quotient,
strictly for total filtration. -/
theorem tail_box_injects (h : M.steps.Injects) (card : 7 ≤ Fintype.card I)
    (k : ∀ i ∈ S, i ∈ q.active ∧ q.lo i = (P i).lo) :
    M.paint (q.zone ⊓ tail P S) ⊓ (M.clique (widths P) S ⊔ M.highPart b) ≤ M.highPart b :=
  Cutting.global_injects (M := M) ⟨q,P,S,h,card,k⟩

theorem tail_box_disjoint (h : M.steps.Injects) (card : 7 ≤ Fintype.card I)
    (k : ∀ i ∈ S, i ∈ q.active ∧ q.lo i = (P i).lo) :
    Disjoint (M.paint (q.zone ⊓ tail P S)) (M.clique (widths P) S) :=
  disjoint_iff_inf_le.mpr ((le_iInf fun _ =>
    (inf_le_inf le_rfl le_sup_left).trans (M.tail_box_injects h card k)).trans
    (M.high_sep 0).le)

/-- Tail representatives above a total threshold, modulo relations
generated there. Together with `tail_box_injects` this works also in
a finite total window. -/
theorem tail_box_above (h : M.steps.Injects) (card : 7 ≤ Fintype.card I)
    (k : ∀ i ∈ S, i ∈ q.active ∧ q.lo i = (P i).lo) (b : ℝ) :
    Parts (M.box q ⊓ M.highPart b)
      (M.paint (q.zone ⊓ tail P S) ⊓ M.highPart b)
      (M.rel (widths P) S (M.box q ⊓ M.highPart b)) :=
  let r : Cutting M := ⟨q,P,S,h,card,k⟩
  Parts.mk' (inf_le_inf (r.comb_le (T := r.S)) le_rfl) M.rel_le r.span
    ((M.tail_box_disjoint h card k).mono inf_le_left M.rel_clique)

/-- Tail representatives give a complement to relations within
quadrant. -/
theorem tail_box (h : M.steps.Injects) (card : 7 ≤ Fintype.card I)
    (k : ∀ i ∈ S, i ∈ q.active ∧ q.lo i = (P i).lo) :
    Parts (M.box q) (M.paint (q.zone ⊓ tail P S)) (M.rel (widths P) S (M.box q)) := by
  let r : Cutting M := ⟨q,P,S,h,card,k⟩
  have l : M.box q ≤ M.highPart (total q.lo) := r.Q_height
  have v : M.paint (q.zone ⊓ tail P S) ≤ M.highPart (total q.lo) :=
    (r.comb_le (T := r.S)).trans l
  simpa only [inf_eq_left.mpr l,inf_eq_left.mpr v] using
    M.tail_box_above h card k (total q.lo)

/-- Trace of the clique kernel. -/
lemma tail_box_trace (h : M.steps.Injects) (card : 7 ≤ Fintype.card I)
    (ok : ∀ i ∈ S, i ∈ q.active ∧ q.lo i = (P i).lo) :
    M.box q ⊓ M.clique (widths P) S = M.rel (widths P) S (M.box q) := by
  conv_lhs => lhs; rw [← (M.tail_box h card ok).sup_eq]
  rw [sup_comm,sup_inf_assoc_of_le _ M.rel_clique,(M.tail_box_disjoint h card ok).eq_bot,
    sup_bot_eq]

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
