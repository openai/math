module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Cell

/-!
# Assembling across components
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

open Atom

/-- Sum over irreducible components. -/
def total (v : Values O) (f : X ⟶ O) (ls : List H.lineR) :
    H.lineR →ₗ[ℝ] ECy X m →ₗ[ℚ] ℝ where
  toFun x := ∑ p ∈ tops X m,
    (cell v (inc p ≫ f) (lines (Atom.map H p) ls)
      (linePull (Atom.map H p) x)).comp (ECy.part (inc p))
  map_add' := by intros; simp only [map_add,LinearMap.add_comp,Finset.sum_add_distrib]
  map_smul' := by
    intros; simp only [map_smul, LinearMap.smul_comp, RingHom.id_apply,Finset.smul_sum]

lemma total_apply (x : H.lineR) (z : ECy X m) :
    total v f ls x z = ∑ p ∈ tops X m, cell v (inc p ≫ f) (lines (Atom.map H p) ls)
      (linePull (Atom.map H p) x) (ECy.part (inc p) z) := by simp [total]

variable [Kit k] {x y : H.lineR}

lemma Visit.top (hx : Visit G H f m) {p : X.Pt} (hp : HasDim p m) :
    Leg (Atom.map H p) m :=
  ⟨charted hx.charted p,Atom.dim hx.charted hx.dim p,
    .of_closedImm (charted hx.charted p) hx.charted (closed hx.charted p),
    Atom.cart hx.charted hx.dim hx.fresh hp⟩

lemma total_top (hx : Visit G H f m) (p : X.Pt) (z : ECy (obj p) m) :
    total v f ls x (ECy.push (inc p) z) =
      cell v (inc p ≫ f) (lines (Atom.map H p) ls) (linePull (Atom.map H p) x) z := by
  have c := charted hx.charted p
  have i := closed hx.charted p
  by_cases hp : HasDim p m
  · rw [total_apply,Finset.sum_eq_single_of_mem p ((mem_tops hx.charted hx.dim).mpr hp),
        ECy.part_push hx.charted c i hx.dim]
    intro y hy hne
    rw [part_push_other hx.charted hx.dim hp _ _ ((mem_tops hx.charted hx.dim).mp hy) hne,
        map_zero]
  have := hx.charted.t0
  have : z = 0 := by
    apply ECy.ext_coeff c (Atom.dim hx.charted hx.dim p)
    intro a ha
    have l : p ≤ ptMap (inc p) a := pt_le_iff.mpr ((range_red _).le ⟨a,rfl⟩)
    have d := (c.hasDim_immersion hx.charted i.immersion _).mpr ha
    exact (hp ((l.antisymm (top_min hx.dim d l)) ▸ d)).elim
  simp [this]

namespace State

variable (h : State μ ν v) (hx : Visit G H f m)
include h hx

lemma total_perm (px : x ∈ port H) (hl : Ports ls)
    {ls'} (p : ls.Perm ls') (z : ECy X m) :
    total v f ls x z = total v f ls' x z := by
  rw [total_apply,total_apply]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ht := (mem_tops hx.charted hx.dim).mp ha
  rw [h.cell_perm (hx.next (hx.top ht)) (whole_red hx.charted ht)
    (port_pull px _) (hl.pull _) (p.map _)]

lemma total_swap (px : x ∈ port H) (py : y ∈ port H) (hl : Ports ls) (z : ECy X m) :
    total v f (y :: ls) x z = total v f (x :: ls) y z := by
  rw [total_apply,total_apply]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ht := (mem_tops hx.charted hx.dim).mp ha
  simp only [lines,List.map_cons]
  rw [h.cell_swap (hx.next (hx.top ht)) (whole_red hx.charted ht)
    (port_pull px _) (port_pull py _) (hl.pull _)]

lemma total_nonneg (wx : ∀ p : X.Pt, HasDim p m → x ∈ H.weakAt p)
    (hl : Ports ls) (hw : Weaks ls) {z : ECy X m} (hz : z.Effective) :
    0 ≤ total v f ls x z := by
  rw [total_apply]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have ht := (mem_tops hx.charted hx.dim).mp hp
  have l := hx.top ht
  have i := closed hx.charted p
  refine h.cell_nonneg (hx.next l) (whole_red hx.charted ht) ?_ (hl.pull _) (hw.pull _)
    (hz.part hx.charted l.charted i hx.dim)
  intro q hq
  exact weakAt_pull _ _ (wx _ ((l.charted.hasDim_immersion hx.charted i.immersion _).mpr hq))

lemma total_stroke (hl : Ports ls) {D : Stroke H}
    (sm : Slim D.zeros (m-1)) (z : ECy X m) :
    total v f ls D.cl z = price v f ls D z := by
  refine Atom.inductionOn hx.charted hx.dim z
    (P := fun z ↦ total v f ls D.cl z = price v f ls D z) (by simp)
    (fun _ _ i j ↦ by rw [map_add,map_add,i,j]) ?_
  intro p hp z
  have l := hx.top hp
  have s := slim_closed hx l (closed hx.charted p) sm
  rw [total_top hx, h.price_push hx hl l sm s, ← D.cl_pull,
    h.cell_stroke (hx.next l) (whole_red hx.charted hp) (hl.pull _) s]

private lemma cell_push (px : x ∈ port H) (hl : Ports ls)
    (l : Leg F m) {p : Y.Pt} (dp : HasDim p m) (hp : Dense ({p} : Set Y.Pt))
    (hd : Dense ({ptMap g p} : Set X.Pt)) (z : ECy Y m) :
    cell v f ls x (ECy.push g z) = cell v (g ≫ f) (lines F ls) (linePull F x) z := by
  refine port_induction hx.charted hd px
    (P := fun x ↦ cell v f ls x (ECy.push g z) = cell v (g ≫ f) (lines F ls) (linePull F x) z)
    (by simp) (fun _ _ _ _ i j _ ↦ by simp [i,j]) ?_
  intro D _ t
  have sm : Slim D.zeros (m-1) :=
    .of_dense hx.charted (by simpa using hx.dim) D.closed t
  have sy : Slim (D.pull F).zeros (m-1) := by
    apply Slim.of_dense l.charted (by simpa using l.dim) (D.pull _).closed
    rw [D.zeros_pull]
    have : Nonempty X.Pt := ⟨ptMap g p⟩
    obtain ⟨_,a,rfl⟩ := hd.inter_open_nonempty _ D.closed.isOpen_compl t.nonempty
    apply Dense.mono _ hp
    exact Set.singleton_subset_iff.mpr a
  rw [← D.cl_pull,h.cell_stroke (hx.next l) ⟨p,dp,hp⟩ (hl.pull _) sy,
      ← h.price_push hx hl l sm sy]
  by_cases w : Whole X m
  · rw [h.cell_stroke hx w hl sm]
  have := hx.charted.t0
  have : ECy.push g z = 0 := by
    apply ECy.ext_coeff hx.charted hx.dim
    intro q dq
    have u : ptMap g p ≤ q := pt_le_iff.mpr (hd q)
    obtain rfl := u.antisymm (top_min hx.dim dq u)
    exact (w ⟨_,dq,hd⟩).elim
  simp [this]

private lemma top_push (px : x ∈ port H) (hl : Ports ls)
    (l : Leg F m) (w : Whole Y m) (z : ECy Y m) :
    total v f ls x (ECy.push g z) = cell v (g ≫ f) (lines F ls) (linePull F x) z := by
  obtain ⟨p,dp,hp⟩ := w
  let q := ptMap g p
  have r : closure ({q} : Set X.Pt) = Set.range (ptMap g) := by
    refine Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr ⟨p,rfl⟩)
      l.proper.universallyClosed.isClosed_range) ?_
    rintro _ ⟨a,rfl⟩
    exact (continuous_ptMap g).closure_preimage_subset {q}
      (hp.mono (s₂ := ptMap g ⁻¹' {ptMap g p}) (Set.singleton_subset_iff.mpr rfl) a)
  have b : Leg (Atom.map H q) m :=
    hx.leg isClosed_closure (r.symm ▸ l.cart.stable) (.of_dim hx.dim _)
  have i := closed hx.charted q
  have ri : Set.range (ptMap (inc q)) = Set.range (ptMap g) := (range_red _).trans r
  obtain ⟨j,A,c,e⟩ := l.cart.closed_factor b.cart l.charted i ri.ge
  have a : Leg A m :=
    ⟨l.charted,l.dim,proper_of_factor l.proper i.mono e.obj,c⟩
  have hd : Dense ({ptMap j p} : Set (obj q).Pt) := by
    intro u
    obtain ⟨t,ht⟩ := ri.le (Set.mem_range_self u)
    have : ptMap j t = u := i.pt.injective (by rw [← ptMap_comp,e.obj]; exact ht)
    subst u
    exact (continuous_ptMap j).closure_preimage_subset {ptMap j p}
      (hp.mono (s₂ := ptMap j ⁻¹' {ptMap j p}) (Set.singleton_subset_iff.mpr rfl) t)
  have eq : ECy.push g z = ECy.push (inc q) (ECy.push j z) := by
    rw [← ECy.push_comp a.proper b.proper,e.obj]
  rw [eq,total_top hx,
    h.cell_push (hx.next b) (port_pull px _) (hl.pull _) a dp hp hd,
    ← Category.assoc, e.obj,e.line_trans]
  simp only [lines,e.list]

lemma total_push (px : x ∈ port H) (hl : Ports ls)
    (l : Leg F m) (z : ECy Y m) :
    total v f ls x (ECy.push g z) = total v (g ≫ f) (lines F ls) (linePull F x) z := by
  refine Atom.inductionOn l.charted l.dim z (P := fun z ↦ total v f ls x (ECy.push g z) =
    total v (g ≫ f) (lines F ls) (linePull F x) z)
    (by simp) (fun _ _ i j ↦ by rw [map_add,map_add,map_add,i,j]) ?_
  intro p dp z
  have b := (hx.next l).top dp
  have a : Leg ((Atom.map I p).trans F) m :=
    ⟨b.charted,b.dim,b.proper.comp l.proper,b.cart.trans l.cart⟩
  rw [← ECy.push_comp b.proper l.proper,
    h.top_push hx px hl a (whole_red l.charted dp),
    total_top (hx.next l),Category.assoc,linePull_trans]
  simp only [lines]
  rw [Agree.list (F := Atom.map I p) (J := F)
    (U := (Atom.map I p).trans F) ⟨rfl,rfl⟩]

end State

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
