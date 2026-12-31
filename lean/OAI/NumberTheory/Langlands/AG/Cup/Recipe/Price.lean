module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Start
public import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Recursive divisor costs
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

/-- Inductive hypothesis. -/
structure State (μ ν : Degree G d) (v : Values O) : Prop extends
    Covariant G v, Swap G v, Normalized μ v where
  fresh : G.Fresh
  extendsDegree : μ.Extends ν
  nil {X : Space k} (H : GD X) (f : X ⟶ O) : v.app H f [] = ν.mass f

/-- The prospective cost of the class of D against a list, using v for
intersections on the zero locus. -/
def price (v : Values O) (f : X ⟶ O) (ls : List H.lineR) (D : Stroke H) :
    ECy X m →ₗ[ℚ] ℝ :=
  (v.app (red H D.zeros) ((X.red D.zeros).ι ≫ f) (lines (redMap H D.zeros) ls)).comp
    (ECy.cap (eulerAt D.s (X.red D.zeros).ι) (m-1))

variable {D E : Stroke H}

lemma price_add (x y : H.lineR) (z : ECy X m) :
    price v f ((x+y) :: ls) D z =
    price v f (x :: ls) D z + price v f (y :: ls) D z := by
  simp only [price,lines,List.map_cons,map_add,LinearMap.comp_apply,Values.add]

lemma price_smul (x : H.lineR) (r : ℝ) (z : ECy X m) :
    price v f ((r • x) :: ls) D z = r • price v f (x :: ls) D z := by
  simp only [price,lines,List.map_cons,map_smul,LinearMap.comp_apply,Values.smul]

lemma price_zero (z : ECy X m) : price v f (0 :: ls) D z = 0 := by
  simpa using price_smul (v := v) (f := f) (ls := ls) (D := D) 0 0 z

lemma price_perm {ls'} (p : ls.Perm ls') (z : ECy X m) :
    price v f ls D z = price v f ls' D z :=
  v.perm _ (p.map _) _

namespace State
variable [Kit k]
variable (h : State μ ν v)
include h

omit [Kit k] in
lemma app_push (hx : Visit G H f m) (hF : Leg F m) (hl : Ports ls) (z : ECy Y m) :
    v.app H f ls (ECy.push g z) = v.app I (g ≫ f) (lines F ls) z :=
  h.push hx.toStage hx.dim hF.charted hF.dim hF.proper F hF.cart hl z

lemma price_at (hx : Visit G H f m) (hl : Ports ls)
    (hF : Leg F n) (hm : m = n+1) (hD : Holds D g) (z : ECy X m) :
    price v f ls D z = v.app I (g ≫ f) (lines F ls) (ECy.cap (eulerAt D.s g) n z) := by
  obtain rfl : n = m-1 := by omega
  have sm := (Slim.range hF.charted hx.charted hF.dim g).subset hD.sub
  have r := hx.leg D.closed D.stable sm
  have a : Holds D (X.red D.zeros).ι := ⟨hx.charted.red_closed D.closed,(range_red _).ge⟩
  obtain ⟨j,B,b,e⟩ := r.cart.closed_factor hF.cart r.charted hD.closed
    ((range_red _).le.trans hD.sub)
  have l : Leg B (m-1) :=
    ⟨r.charted,r.dim,proper_of_factor r.proper hD.closed.mono e.obj,b⟩
  rw [hD.cap_eq hx.charted hF.charted hF.dim hm (hD.enlarge a hx.charted hF.charted r.charted
      (a.graph hx.charted r.charted r.dim hm z) e.obj),
    h.app_push (hx.next hF) l (hl.pull F), ← Category.assoc,e.obj]
  simp only [lines,e.list]
  rfl

lemma price_push (hx : Visit G H f m) (hl : Ports ls)
    (hF : Leg F m) (sm : Slim D.zeros (m-1))
    (sy : Slim (D.pull F).zeros (m-1)) (z : ECy Y m) :
    price v f ls D (ECy.push g z) = price v (g ≫ f) (lines F ls) (D.pull F) z := by
  let A := D.pull F
  have r := hx.leg D.closed D.stable sm
  have s := (hx.next hF).leg A.closed A.stable sy
  have a : Holds D (X.red D.zeros).ι := ⟨hx.charted.red_closed D.closed,(range_red _).ge⟩
  have b : Holds A (Y.red A.zeros).ι := ⟨hF.charted.red_closed A.closed,(range_red _).ge⟩
  obtain ⟨j,B,c,e⟩ := (s.cart.trans hF.cart).closed_factor r.cart s.charted a.closed (by
    rintro _ ⟨p,rfl⟩
    rw [ptMap_comp,range_red]
    exact (D.zeros_pull F).le ((range_red A.zeros).le ⟨p,rfl⟩))
  have l : Leg B (m-1) :=
    ⟨s.charted,s.dim,proper_of_factor (s.proper.comp hF.proper) a.closed.mono e.obj,c⟩
  have hm : m = (m-1)+1 := by simp
  rw [h.price_at hx hl r hm a, h.price_at (hx.next hF) (hl.pull F) s hm b,
    a.cap_eq hx.charted r.charted r.dim hm (a.graph_push b hx.charted r.charted
      hF.charted s.charted hF.proper e.obj (b.graph hF.charted s.charted s.dim hm z)),
    h.app_push (hx.next r) l (hl.pull _), ← Category.assoc,e.obj,Category.assoc]
  simp only [lines,e.list]
  rw [Agree.list (F := redMap I A.zeros) (J := F)
    (U := (redMap I A.zeros).trans F) ⟨rfl,rfl⟩]

lemma price_nonneg (hx : Visit G H f m) (hl : Ports ls) (hw : Weaks ls)
    (sm : Slim D.zeros (m-1)) {z : ECy X m} (hz : z.Effective) :
    0 ≤ price v f ls D z := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨_,(sub_add_cancel m 1).symm⟩
  rw [add_sub_cancel_right] at sm
  have r := hx.leg D.closed D.stable sm
  have a : Holds D (X.red D.zeros).ι := ⟨hx.charted.red_closed D.closed,(range_red _).ge⟩
  rw [h.price_at hx hl r rfl a]
  exact h.nonneg (hx.next r).toStage r.dim (hl.pull _) (hw.pull _)
    (hz.cap_eulerAt hx.charted r.charted hx.dim r.dim a.closed D.L.isLine D.s a.sub)

omit h in
lemma joint (hx : Visit G H f m) (sm : Slim D.zeros n) (se : Slim E.zeros n) :
    ∃ (Y : Space k) (I : GD Y) (g : Y ⟶ X) (F : Map I H g),
      Leg F n ∧ Holds D g ∧ Holds E g := by
  have c := D.closed.union E.closed
  have s : H.Stable (D.zeros ∪ E.zeros) := fun p ↦ or_congr (D.stable p) (E.stable p)
  refine ⟨_,_,_,_,hx.leg c s (sm.union se), ⟨hx.charted.red_closed c, ?_⟩,
    hx.charted.red_closed c,?_⟩ <;> rw [range_red]
  · exact Set.subset_union_left
  · exact Set.subset_union_right

lemma price_mul (hx : Visit G H f m) (hl : Ports ls)
    (sm : Slim D.zeros (m-1)) (se : Slim E.zeros (m-1)) (z : ECy X m) :
    price v f ls (D.mul E) z = price v f ls D z + price v f ls E z := by
  obtain ⟨_,_,_,_,l,a,b⟩ := joint hx sm se
  have hm : m = (m-1)+1 := by simp
  rw [h.price_at hx hl l hm (a.mul b), h.price_at hx hl l hm a, h.price_at hx hl l hm b,
      a.add b hx.charted l.charted l.dim hm,map_add]

lemma price_iso (hx : Visit G H f m) (hl : Ports ls)
    (he : D.Same E) (se : Slim E.zeros (m-1)) (z : ECy X m) :
    price v f ls D z = price v f ls E z := by
  obtain ⟨_,_,_,_,l,a,b⟩ := joint hx (D := D) (by rw [he.zeros_eq]; exact se) se
  have hm : m = (m-1)+1 := by simp
  rw [h.price_at hx hl l hm a, h.price_at hx hl l hm b,a.iso he]

lemma price_swap (hx : Visit G H f m) (w : Whole X m) (hl : Ports ls)
    (p : D.cl ∈ port H) (q : E.cl ∈ port H)
    (sm : Slim D.zeros (m-1)) (se : Slim E.zeros (m-1)) (z : ECy X m) :
    price v f (E.cl :: ls) D z = price v f (D.cl :: ls) E z := by
  obtain ⟨_,_,_,F,l,a,b⟩ := joint hx sm se
  have hm : m = (m-1)+1 := by simp
  rw [h.price_at hx (hl.cons q) l hm a, h.price_at hx (hl.cons p) l hm b]
  exact h.vertical (hx.next l).toStage l.dim hx.charted hx.dim hm hx.fresh.toAiry a.closed
    ((show Whole X ((m-1)+1) by simpa).dense (Slim.range l.charted hx.charted l.dim _))
    F D E a.sub b.sub (port_pull p _) (port_pull q _) (hl.pull _) z

private lemma disjoint_whole (hx : Visit G H f m) (w : Whole X m) (hl : Ports ls)
    (sm : Slim D.zeros (m-1)) (se : Slim E.zeros (m-1))
    (hne : Disjoint D.zeros E.zeros) (he : D.L.cls = E.L.cls) (z : ECy X m) :
    price v f ls D z = price v f ls E z := by
  cases ls with
  | nil =>
    obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨_,(sub_add_cancel m 1).symm⟩
    rw [add_sub_cancel_right] at sm se
    obtain ⟨_,_,_,_,l,a,b⟩ := joint hx sm se
    rw [h.price_at hx hl l rfl a,h.price_at hx hl l rfl b]
    rw [lines,List.map_nil]
    by_cases hn : n = d
    · subst n
      rw [h.nil]
      exact h.extendsDegree.pencil hx.toStage hx.dim w.irred l.stage l.dim a.closed
        (w.dense (.range l.charted hx.charted l.dim _)) D E a.sub b.sub hne he z
    · rw [h.off hn,h.off hn]
  | cons x ls =>
    have e : D.cl = E.cl := congrArg RealCoeff.of he
    have p := D.mem_port E (by rw [e,sub_self]; exact Submodule.zero_mem _) hne
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp hl
    refine hx.port (P := fun x ↦ price v f (x :: ls) D z = price v f (x :: ls) E z) w a
       (by rw [price_zero,price_zero])
      (fun _ _ _ _ _ i j ↦ by rw [price_add,price_add,price_smul,price_smul,i,j]) ?_
    intro A pa sa
    rw [h.price_swap hx w b p pa sm sa,
      h.price_swap hx w b (show E.cl ∈ port H from e ▸ p) pa se sa,e]

omit h in
lemma slim_closed (hx : Visit G H f m) (l : Leg F m) (hg : ClosedImm g)
    (sm : Slim D.zeros (m-1)) : Slim (D.pull F).zeros (m-1) := by
  rw [D.zeros_pull]
  apply Slim.of_miss (by simpa using l.dim)
  intro x ha hx'
  exact sm.miss ((l.charted.hasDim_immersion hx.charted hg.immersion _).mpr hx') ha

private lemma price_disjoint (hx : Visit G H f m) (hl : Ports ls)
    (sm : Slim D.zeros (m-1)) (se : Slim E.zeros (m-1))
    (hne : Disjoint D.zeros E.zeros) (he : D.L.cls = E.L.cls) (z : ECy X m) :
    price v f ls D z = price v f ls E z := by
  refine Atom.whole_induction hx.charted hx.dim hx.fresh z
    (P := fun z ↦ price v f ls D z = price v f ls E z) (by simp)
    (fun _ _ i j ↦ by rw [map_add,map_add,i,j]) ?_
  intro Y I g hy dy w hg F c z
  have l : Leg F m := ⟨hy,dy,.of_closedImm hy hx.charted hg,c⟩
  have s := slim_closed hx l hg sm
  have t := slim_closed hx l hg se
  rw [h.price_push hx hl l sm s,h.price_push hx hl l se t]
  apply h.disjoint_whole (hx.next l) w (hl.pull _) s t _
    (congrArg (EPic.pull F) he)
  rw [D.zeros_pull,E.zeros_pull]
  exact hne.preimage _

lemma price_eq (hx : Visit G H f m) (w : Whole X m) (hl : Ports ls)
    (sm : Slim D.zeros (m-1)) (se : Slim E.zeros (m-1))
    (he : D.L.cls = E.L.cls) (z : ECy X m) :
    price v f ls D z = price v f ls E z := by
  let U := (D.zeros ∪ E.zeros)ᶜ
  have hd : Dense U :=
    (show Whole X ((m-1)+1) by simpa).dense (sm.union se)
  have ho : IsOpen U := (D.closed.union E.closed).isOpen_compl
  obtain ⟨Y,g,P,A,B,C,hy,hg,hi,hden,a,b,hne⟩ :=
    SplitAPI.split hx.charted hx.fresh.toAiry U ho hd D E
      (Set.disjoint_left.mpr fun _ i j ↦ i (.inl j))
      (Set.disjoint_left.mpr fun _ i j ↦ i (.inr j))
  obtain ⟨dy,y,rfl⟩ := modification hx.charted hx.dim ho hd hy hg hi hden z
  have l : Leg P.map m := ⟨hy,dy,hg,.action P⟩
  have s : Slim (D.pull P.map).zeros (m-1) :=
    .of_dense hy (by simpa) (D.pull _).closed (by
      rw [D.zeros_pull]; apply Dense.mono _ hden; exact fun _ i j ↦ i (.inl j))
  have t : Slim (E.pull P.map).zeros (m-1) :=
    .of_dense hy (by simpa) (E.pull _).closed (by
      rw [E.zeros_pull]; apply Dense.mono _ hden; exact fun _ i j ↦ i (.inr j))
  have hy' := hx.next l
  have hl' := hl.pull P.map
  rw [h.price_push hx hl l sm s,h.price_push hx hl l se t,
    ← h.price_iso hy' hl' a s, ← h.price_iso hy' hl' b t]
  rw [← a.zeros_eq,Stroke.zeros_mul] at s
  rw [← b.zeros_eq,Stroke.zeros_mul] at t
  have sa := s.subset Set.subset_union_left
  have sb := t.subset Set.subset_union_left
  have sc := s.subset Set.subset_union_right
  have e : (A.mul C).L.cls = (B.mul C).L.cls := by
    rw [a.cls_eq,b.cls_eq]; exact congrArg (EPic.pull P.map) he
  rw [h.price_mul hy' hl' sa sc,h.price_mul hy' hl' sb sc,
    h.price_disjoint hy' hl' sa sb hne (add_right_cancel (b := C.L.cls) e)]

end State

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
