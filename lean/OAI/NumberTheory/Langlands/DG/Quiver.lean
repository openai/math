module

public import OAI.NumberTheory.Langlands.DG.Shape

/-!
# Free quiver shapes

Quivers with no relations. There are only points and primitive edges:
diagram data thus reduce to closed maps for the edges, with no compatibility conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

structure Graph where
  Obj : Type
  edge : Obj → Obj → Type

namespace Graph

variable (Q : Graph)

inductive Cell : Q.Obj → Q.Obj → Type
  | pt (i) : Cell i i
  | edge {i j} : Q.edge i j → Cell i j

def Cell.degree {Q : Graph} : {i j : Q.Obj} → Q.Cell i j → ℤ
  | _, _, .pt _ => 0
  | _, _, .edge _ => -1

abbrev line {i j} (c : Q.Cell i j) := Gr.pure c.degree ℚ

def free (i j : Q.Obj) : Ch := (Gr.coproduct (@line Q i j)).triv

variable {i j : Q.Obj}

def cell (c : Q.Cell i j) : Q.free i j := Gr.inj Q.line c (1 : ℚ)

theorem deg_cell (c : Q.Cell i j) : Deg c.degree (Q.cell c) :=
  Gr.inj_deg Q.line c (x := (1 : ℚ)) rfl

section Linear
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def lift (f : Q.Cell i j → V) : Q.free i j →ₗ[ℚ] V :=
  Gr.desc (G := Q.line) fun c => LinearMap.toSpanSingleton ℚ V (f c)

@[simp] theorem lift_cell (f : Q.Cell i j → V) (c : Q.Cell i j) :
    Q.lift f (Q.cell c) = f c :=
  (Gr.desc_inj (G := Q.line) (fun d => LinearMap.toSpanSingleton ℚ V (f d)) c _).trans
    (one_smul ℚ _)

@[elab_as_elim] theorem induction {Q : Graph} {i j : Q.Obj}
    {motive : Q.free i j → Prop} (x : Q.free i j) (zero : motive 0)
    (cell : ∀ c, motive (Q.cell c))
    (smul : ∀ (r : ℚ) y, motive y → motive (r • y))
    (add : ∀ y z, motive y → motive z → motive (y + z)) : motive x := by
  refine Gr.coproduct_induction (G := Q.line) (motive := motive) x zero ?_ add
  intro c y
  let r : ℚ := y
  have h : Gr.inj Q.line c y = (r • Q.cell c : Q.free _ _) :=
    (congrArg (Gr.inj Q.line c) (mul_one r).symm).trans
      (map_smul (Gr.inj Q.line c) r (1 : ℚ))
  exact h.symm ▸ smul r _ (cell c)

theorem agree (f g : Q.free i j →ₗ[ℚ] V)
    (h : ∀ c, f (Q.cell c) = g (Q.cell c)) (x : Q.free i j) : f x = g x := by
  induction x using induction with
  | zero => rw [map_zero, map_zero]
  | cell => apply h
  | smul _ _ ih => rw [map_smul, map_smul, ih]
  | add _ _ ih k => rw [map_add, map_add, ih, k]

end Linear

theorem ofDeg {V : Gr} {n} (f : Q.free i j →ₗ[ℚ] V)
    (h : ∀ c, Deg (n + c.degree) (f (Q.cell c))) : OfDeg n f := by
  rw [ofDeg_iff]
  refine Q.agree (V.wt ∘ₗ f) ((n : ℚ) • f + f ∘ₗ (Q.free i j).wt) ?_
  intro c
  rw [LinearMap.comp_apply, h, LinearMap.add_apply, LinearMap.comp_apply, Q.deg_cell,
    map_smul, Int.cast_add, add_smul]
  rfl

/-- Specify a chain map on the isolated cells. -/
def chain {V : Ch} (f : Q.Cell i j → V)
    (g : ∀ c, Deg c.degree (f c)) (d : ∀ c, V.d (f c) = 0) :
    Chain (Q.free i j) V where
  val := Q.lift f
  deg := by
    intro n x hx
    rw [← zero_add n]
    exact Q.ofDeg _ (by simpa only [zero_add, lift_cell]) hx
  d x :=
    (Q.agree (V.d ∘ₗ Q.lift f) 0
      (by simpa only [LinearMap.comp_apply, lift_cell, LinearMap.zero_apply]) x).trans
      (map_zero _).symm

abbrev duo (i j : Q.Obj) := Ch.duo (fun k => Q.free k j) (Q.free i)

def pairCell {k} (c : Q.Cell k j) (b : Q.Cell i k) : Q.duo i j :=
  Ch.joinDuo (fun k => Q.free k j) (Q.free i) k (Q.cell c) (Q.cell b)

theorem deg_pairCell {k} (c : Q.Cell k j) (b : Q.Cell i k) :
    Deg (c.degree + b.degree) (Q.pairCell c b) :=
  Gr.deg_joinDuo k (Q.deg_cell c) (Q.deg_cell b)

theorem d_free (x : Q.free i j) : (Q.free i j).d x = 0 := rfl

theorem d_pairCell {k} (c : Q.Cell k j) (b : Q.Cell i k) :
    (Q.duo i j).d (Q.pairCell c b) = 0 := by
  refine (Ch.d_joinDuo (fun k => Q.free k j) (Q.free i) k (Q.deg_cell c) _).trans ?_
  rw [d_free, d_free, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

def cellDelta : {i j : Q.Obj} → Q.Cell i j → Q.duo i j
  | _, _, .pt i => Q.pairCell (.pt i) (.pt i)
  | i, j, .edge e => Q.pairCell (.pt j) (.edge e) + Q.pairCell (.edge e) (.pt i)

theorem deg_cellDelta (c : Q.Cell i j) : Deg c.degree (Q.cellDelta c) := by
  cases c with
  | pt => exact Q.deg_pairCell (.pt _) (.pt _)
  | edge e =>
    exact Deg.add (Q.deg_pairCell (.pt _) (.edge e)) (Q.deg_pairCell (.edge e) (.pt _))

theorem d_cellDelta (c : Q.Cell i j) : (Q.duo i j).d (Q.cellDelta c) = 0 := by
  cases c
  · exact Q.d_pairCell (.pt _) (.pt _)
  · rw [cellDelta, map_add, d_pairCell, d_pairCell, add_zero]

def Cell.eps {Q : Graph} : {i j : Q.Obj} → Q.Cell i j → ℚ
  | _, _, .pt _ => 1
  | _, _, .edge _ => 0

abbrev pre : PreShape where
  Obj := Q.Obj
  edge := Q.free
  point i := Q.cell (.pt i)
  eps := Q.lift Cell.eps
  delta := Q.chain Q.cellDelta Q.deg_cellDelta Q.d_cellDelta

theorem eps_cell (c : Q.Cell i j) : Q.pre.eps (Q.cell c) = c.eps :=
  Q.lift_cell Cell.eps c

theorem delta_pt (i : Q.Obj) :
    Q.pre.delta (Q.cell (.pt i)) = Q.pre.join (Q.cell (.pt i)) (Q.cell (.pt i)) :=
  Q.lift_cell Q.cellDelta (.pt i)

theorem arrow_edge (e : Q.edge i j) : Q.pre.Arrow (Q.cell (.edge e)) :=
  ⟨Q.deg_cell (.edge e), rfl, Q.eps_cell (.edge e), Q.lift_cell Q.cellDelta (.edge e)⟩

theorem eps_off (h : i ≠ j) (x : Q.free i j) : Q.pre.eps x = 0 := by
  refine Q.agree Q.pre.eps 0 ?_ x
  intro c
  cases c with
  | pt => exact (h rfl).elim
  | edge => exact Q.eps_cell (.edge _)

theorem eps_deg {n : ℤ} (h : n ≠ 0) {x : Q.free i j} (hx : Deg n x) :
    Q.pre.eps x = 0 := by
  have H : Q.pre.eps ((Q.free i j).wt x) = 0 := by
    refine Q.agree (Q.pre.eps ∘ₗ (Q.free i j).wt) 0 ?_ x
    intro c
    rw [LinearMap.comp_apply, Q.deg_cell c, map_smul, Q.eps_cell, LinearMap.zero_apply]
    cases c
    · rw [Cell.degree, Int.cast_zero, zero_smul]
    · rw [Cell.eps, smul_zero]
  rw [hx, map_smul, smul_eq_mul] at H
  exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast h)

theorem coassoc : Q.pre.Coassoc := by
  intro i l V _ _ u v g h hu hv gh
  refine Q.agree (u ∘ₗ Q.pre.delta.val) (v ∘ₗ Q.pre.delta.val) ?_
  intro c
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  cases c with
  | pt => rw [delta_pt, hu, hv, delta_pt, gh]
  | edge e =>
    have dp (k : Q.Obj) : Q.pre.delta (Q.pre.point k) = Q.pre.join (Q.pre.point k) (Q.pre.point k) :=
      Q.delta_pt k
    rw [(Q.arrow_edge e).delta, map_add, map_add, hu, hu, hv, hv,
      dp, dp, (Q.arrow_edge e).delta, map_add, LinearMap.add_apply, map_add,
      gh, gh, gh, add_assoc]

open Classical in
theorem mem_of_eps (S : Submodule ℚ (Q.free i j))
    (h : ∀ e, Q.cell (.edge e) ∈ S) {x} (hx : Q.pre.eps x = 0) : x ∈ S := by
  let u : Q.free i j := if e : i = j then e ▸ Q.cell (.pt i) else 0
  have H (y : Q.free i j) : y - Q.pre.eps y • u ∈ S := by
    induction y using induction with
    | zero => rw [map_zero, zero_smul, sub_zero]; exact S.zero_mem
    | add _ _ h k => rw [map_add, add_smul, add_sub_add_comm]; exact S.add_mem h k
    | smul _ _ h => rw [map_smul, smul_assoc, ← smul_sub]; exact S.smul_mem _ h
    | cell c =>
      rw [eps_cell]
      cases c
      · rw [Cell.eps, one_smul, show u = Q.cell (.pt _) from dite_eq_left rfl, sub_self]
        exact S.zero_mem
      · rw [Cell.eps, zero_smul, sub_zero]
        apply h
  specialize H x
  rwa [hx, zero_smul, sub_zero] at H

theorem conil : Q.pre.Conil := by
  intro S h i j x hx
  refine Q.mem_of_eps _ (fun e => ?_) hx
  have a := Q.arrow_edge e
  apply h _ _ _ _ a.deg a.eps
  rw [PreShape.reduced, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    a.delta, add_sub_cancel_left, sub_self]
  exact Submodule.zero_mem _

/-- The unmarked shape freely generated by the graph. -/
abbrev shape : Shape where
  toPreShape := Q.pre
  deg_point i := Q.deg_cell (.pt i)
  d_point _ := rfl
  eps_point i := Q.eps_cell (.pt i)
  delta_point := Q.delta_pt
  eps_off := Q.eps_off
  eps_deg := Q.eps_deg
  eps_d _ := map_zero _
  coassoc := Q.coassoc
  conil := Q.conil
  marked _ := False
  arrow := False.elim

/-- The arrow in the shape corresponding to a generating edge. -/
def gen (e : Q.edge i j) : Q.shape.edge i j := Q.cell (.edge e)

theorem arrow_gen (e : Q.edge i j) : Q.shape.Arrow (Q.gen e) := Q.arrow_edge _

end Graph

inductive ArrowEdge : Bool → Bool → Type
  | gen : ArrowEdge false true

abbrev arrowGraph : Graph := ⟨Bool, ArrowEdge⟩

/-- Shape for an arrow. Source `false`, target `true`. -/
abbrev arrow : Shape := arrowGraph.shape

abbrev arrow.gen : arrow.edge false true := arrowGraph.gen ArrowEdge.gen

theorem arrow.arrow_gen : arrow.Arrow arrow.gen := arrowGraph.arrow_gen _

end OAI.NumberTheory.Langlands.DG
