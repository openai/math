module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Snap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Recovering from all precisions

`A.zoom` samples simultaneously at precision `n+1` (log-weight
`-(n+1)`), with budget increased logarithmically in `n`.
Then `A.expand.p` is faithful from exact matrices to this precision
category; when the original budget is light and supports closed,
a morphism is in its image iff it is fixed by `A.advance.p`. Thus
building compatible precision matrices suffices to build an exact
matrix. In particular isomorphisms are reflected.

All bounds are on the whole family simultaneously.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Vol.Arch
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology

variable {I J : Type}

/-- Absolute size plus logarithmic size of the precision index. -/
abbrev zoomSize (u : I → ℝ) (x : I × ℕ) := |u x.1| + ell x.2

abbrev nextIndex (x : I × ℕ) := (x.1, x.2 + 1)

/-- Precision (positive integer). -/
abbrev zoomN (x : I × ℕ) : ℝ := x.2 + 1

end BSD.P3.Vol.Arch

namespace BSD.Log.Budget
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol.Arch

variable {I J : Type} (b : Budget I)

/-- Increase the budget for all precisions. -/
abbrev zoom : Budget (I × ℕ) := basic (zoomSize b.u)
theorem light_zoom : b.zoom.Light := light_basic _

theorem zoom_lin : (b.comp Prod.fst).LinLe b.zoom :=
  b.light_zoom.linLe_iff.mpr
    (b.zoom.v_lin.of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _))

theorem zoom_snd : ExpLin b.zoom.u (fun x => (x.2 : ℝ)) :=
  b.zoom.v_lin.of_le' fun x => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem zoom_N : ExpLin b.zoom.u zoomN :=
  b.zoom_snd.add (ExpLin.const ..)

/-- Functoriality for pullback to another light budget when
the precision index is controlled. -/
theorem linLe_zoom {c : Budget J} (s : J → I × ℕ)
    (hc : c.Light) (h : Lin c.u (fun j => b.u (s j).1))
    (hn : ExpLin c.u (fun j => (s j).2)) :
    (b.zoom.comp s).LinLe c := by
  refine hc.linLe_iff.mpr (((Lin.const _ 1).add (h.abs.add hn.ell).abs).congr ?_)
  exact fun j => (basic_u (zoomSize b.u) (s j)).symm

theorem zoom_next : (b.zoom.comp nextIndex).LinLe b.zoom := by
  refine b.linLe_zoom _ b.light_zoom b.zoom_lin.lin ?_
  simpa only [nextIndex, Nat.cast_add, Nat.cast_one] using b.zoom_N

variable {b}

theorem Light.zoom_slice (hb : b.Light) (n : ℕ) :
    (b.zoom.comp (fun i => (i,n))).LinLe b :=
  b.linLe_zoom _ hb (Lin.refl _) (.const _ n)

end BSD.Log.Budget

namespace BSD.P3.Vol.Arch
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology

variable {C : Type*} [Category C] [Preadditive C] {W : C} {I J : Type}

variable (A : Arch W I)
/-- All precisions simultaneously. Ignores any precision on A. -/
@[instance_reducible] def zoom : Arch W (I × ℕ) where
  u := zoomSize A.budget.u
  S x := A.S x.1
  strict := false
  prec := zoomN

theorem zoom_budget : A.zoom.budget = A.budget.zoom := rfl
theorem zoom_prec : A.zoom.prec = zoomN := rfl

variable [CostCat C]

theorem expand : A.exact.Pass Prod.fst A.zoom :=
  pass_of_prec A.budget.zoom_lin.le (fun _ => le_rfl) (by simp)

theorem advance : A.zoom.Pass nextIndex A.zoom :=
  pass_of_prec A.budget.zoom_next.le (fun _ => le_rfl) (fun _ => ⟨rfl, fun x => by
    simp only [zoom_prec, zoomN, nextIndex, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_right zero_le_one⟩)

theorem expand_p_advance {P Q : A.exact.Cat} (f : P ⟶ Q) :
    A.advance.p.map (A.expand.p.map f) = A.expand.p.map f :=
  A.expand.p_map_map A.advance f
section Analytic

variable {u : I → ℝ} {f : I → ℕ → (W ⟶ W)}

private theorem zoom_summable
    (hf : Weight (zoomSize u) (fun x => -zoomN x) (fun x => f x.1 x.2)) :
    ∀ i, Summable (f i) := by
  apply Weight.summable (w := fun _ => -1) (Grading.nat u)
  apply (hf.reindex fun p : Σ _ : I, ℕ => (p.1,p.2)).of_le
  intro p
  change -(p.2 + (1:ℝ)) ≤ -1 - p.2
  linarith

private theorem zoom_zero {f : I → (W ⟶ W)}
    (hf : Weight (zoomSize u) (fun x => -zoomN x) (fun x => f x.1)) (i : I) : f i = 0 :=
  tendsto_nhds_unique tendsto_const_nhds
    (zoom_summable (f := fun i _ => f i) hf i).tendsto_atTop_zero
private theorem zoom_limit
    (hf : Weight (zoomSize u) (fun x => -zoomN x)
      (fun x => f x.1 (x.2+1) - f x.1 x.2)) :
    ∃ g : I → (W ⟶ W), (∀ i, Tendsto (f i) atTop (𝓝 (g i))) ∧
      Weight (zoomSize u) (fun x => -zoomN x) (fun x => g x.1 - f x.1 x.2) := by
  let d i n := f i (n+1) - f i n
  have hs := zoom_summable (f := d) hf
  let g i := (∑' n, d i n) + f i 0
  refine ⟨g, fun i => ?_, ?_⟩
  · simpa only [d, Finset.sum_range_sub, sub_add_cancel] using
      (hs i).hasSum.tendsto_sum_nat.add_const (f i 0)
  · have : (fun x : I × ℕ => g x.1 - f x.1 x.2) = (fun x => ∑' n, d x.1 (n+x.2)) := by
      funext x
      unfold g
      rw [← (hs _).sum_add_tsum_nat_add x.2]
      simp only [d, Finset.sum_range_sub]
      abel
    rw [this]
    apply Weight.tsum (Grading.nat _)
    apply ((hf.reindex fun p : Σ _ : I × ℕ, ℕ => (p.1.1, p.2+p.1.2)).mono ?_).of_le
    · intro p
      change -(((p.2 + p.1.2 : ℕ) : ℝ) + 1) ≤ -(p.1.2 + (1:ℝ)) - p.2
      push_cast
      linarith
    · change Poly (fun p : Σ _ : I × ℕ, ℕ => |zoomSize u p.1| + ell p.2) _
      unfold zoomSize
      push_cast
      growth_bound

end Analytic
variable {m n : I → Shape}

theorem eq_of_expand {f g : MF (fun _ => End W) m n}
    (h : A.zoom.ctrl.Rel (MF.pull Prod.fst f) (MF.pull Prod.fst g)) :
    f = g := by
  have hb := Small.wt (A := A.zoom) h
  have z (p : Σ i, m i × n i) : End.asHom (f p.1 p.2.1 p.2.2 - g p.1 p.2.1 p.2.2) = 0 :=
    zoom_zero (u := fun p : Σ i, m i × n i => A.budget.u p.1)
      (f := fun p => End.asHom (f p.1 p.2.1 p.2.2 - g p.1 p.2.1 p.2.2))
      (ScaledWeight.reindex hb fun x : (Σ i, m i × n i) × ℕ => ⟨(x.1.1,x.2), x.1.2⟩) p
  exact MF.ext fun i => Matrix.ext fun x y => sub_eq_zero.mp (z ⟨i,x,y⟩)

/-- Conditions used for recovery from all precisions. -/
structure Recoverable : Prop where
  light : A.budget.Light
  closed : ∀ i, IsClosed (A.S i : Set (End W))
variable {A}

theorem Recoverable.expand_good_iff (ha : A.Recoverable)
    {f : MF (fun _ => End W) m n} :
    A.zoom.Good (MF.pull Prod.fst f) ↔ A.Good f :=
  ⟨fun hf => (A.zoom.changeBudget A _ (ha.light.zoom_slice 0).le (fun _ => le_rfl)).good hf,
   fun hf => A.expand.reindex.good hf⟩

theorem Recoverable.matrix (ha : A.Recoverable)
    {f : MF (fun _ : I × ℕ => End W) (fun x => m x.1) (fun x => n x.1)}
    (hf : A.zoom.Good f)
    (h : A.zoom.ctrl.Rel (MF.pull nextIndex f) f) :
    ∃ g : MF (fun _ => End W) m n,
      A.Good g ∧ A.zoom.ctrl.Rel (MF.pull Prod.fst g) f := by
  have hb := Small.wt (A := A.zoom) h
  obtain ⟨k,hk,hk'⟩ :=
    zoom_limit (u := fun p : Σ i, m i × n i => A.budget.u p.1)
      (f := fun p j => End.asHom (f (p.1,j) p.2.1 p.2.2))
      (ScaledWeight.reindex hb fun x : (Σ i, m i × n i) × ℕ => ⟨(x.1.1,x.2), x.1.2⟩)
  let g : MF (fun _ => End W) m n :=
    fun i => Matrix.of fun x y => End.of (k ⟨i,x,y⟩)
  have hg (i x y) : g i x y ∈ A.S i := by
    have ht : Tendsto (fun j => f (i,j) x y) atTop (𝓝 (g i x y)) := hk ⟨i,x,y⟩
    exact (ha.closed i).mem_of_tendsto ht (.of_forall fun j => hf.mem (i,j) x y)
  have hw : MWeight A.zoom.u (fun x => -zoomN x) (MF.pull Prod.fst g - f) :=
    hk'.reindex fun x : Σ x : I × ℕ, m x.1 × n x.1 => (⟨x.1.1,x.2⟩, x.1.2)
  have he : A.zoom.Good (MF.pull Prod.fst g - f) :=
    ⟨hf.row, hf.col, fun x i j => (A.S x.1).sub_mem (hg ..) (hf.mem x i j),
      ScaledWeight.of_le hw (fun p => neg_nonpos.mpr
        (show 0 ≤ zoomN p.1 from add_nonneg (Nat.cast_nonneg _) zero_le_one))⟩
  refine ⟨g, ha.expand_good_iff.mp ?_, ⟨he, hw, by simp [zoom]⟩⟩
  have h' := A.zoom.ctrl.good_sub (A.zoom.ctrl.good_of_small
    (A.zoom.ctrl.small_zero hf.row hf.col)) he
  simpa using A.zoom.ctrl.good_sub hf h'
variable (A)
open Log.Proj

theorem expand_faithful : A.expand.p.Faithful where
  map_injective {P Q f g} h := by
    rw [Hom.eq_iff] at h
    exact Hom.ext (A.eq_of_expand <|
      ((A.expand.reindex.rel_mat_map f).symm.trans h).trans
        (A.expand.reindex.rel_mat_map g))

theorem expand_injective {P Q : A.exact.Cat} {f g : P ⟶ Q}
    (h : A.expand.p.map f = A.expand.p.map g) : f = g :=
  have := A.expand_faithful
  A.expand.p.map_injective h

variable {A} {P Q : A.exact.Cat}

/-- Descent of a morphism from compatible precision data. -/
theorem Recoverable.hom (ha : A.Recoverable)
    (f : A.expand.p.obj P ⟶ A.expand.p.obj Q)
    (hf : A.advance.p.map f = f) :
    ∃ g : P ⟶ Q, A.expand.p.map g = f := by
  obtain ⟨g,hg,hg'⟩ := ha.matrix (m := Q.n) (n := P.n) f.good
    ((A.advance.reindex.rel_mat_map f).symm.trans ((Hom.eq_iff ..).mp hf))
  refine ⟨P.project Q g hg, (Hom.eq_iff ..).mpr ?_⟩
  refine (A.expand.reindex.rel_mat_map _).trans ?_
  rw [mat_project]
  have h1 := A.expand.reindex.good P.good
  have h2 := A.expand.reindex.good Q.good
  exact (((hg'.mul_left h2).trans f.left).mul_right h1).trans f.right

theorem Recoverable.reflect (ha : A.Recoverable) {f : P ⟶ Q}
    (hf : IsIso (A.expand.p.map f)) : IsIso f := by
  obtain ⟨g,hg⟩ := ha.hom (inv (A.expand.p.map f)) (by
    have h := congrArg A.advance.p.map (IsIso.hom_inv_id (A.expand.p.map f))
    rw [A.advance.p.map_comp, A.advance.p.map_id, A.expand_p_advance] at h
    exact IsIso.eq_inv_of_hom_inv_id (f := A.expand.p.map f) h)
  refine ⟨g, A.expand_injective ?_, A.expand_injective ?_⟩ <;> simp [hg]

theorem Recoverable.reflectsIsomorphisms (ha : A.Recoverable) :
    A.expand.p.ReflectsIsomorphisms where
  reflects _ h := ha.reflect h

section Virtual
variable {X Y : A.Virtual}

theorem Snap.expand_send (x : A.exact.Snap X P) (y : A.exact.Snap Y Q) (f : X ⟶ Y) :
    A.expand.p.map (x.send y f) =
      (x.pull A.expand).rep (y.pull A.expand) (A.expand.v.map f) := by
  erw [← pull_rep]
  rfl

/-- Joint precision detects equality on virtual arrows. -/
theorem expand_detect {f g : X ⟶ Y}
    (h : A.zoom.build.map (A.expand.v.map f) = A.zoom.build.map (A.expand.v.map g)) :
    f = g := by
  apply ((A.exact.snap X).send_bijective (A.exact.snap Y)).injective
  apply A.expand_injective
  rw [Snap.expand_send, Snap.expand_send]
  exact (Snap.rep_eq_iff ..).mpr h

/-- Virtual descent. Here `f` is a representative (before reduction). -/
theorem Recoverable.virtual (ha : A.Recoverable)
    (f : A.expand.v.obj X ⟶ A.expand.v.obj Y)
    (hf : A.zoom.build.map (A.advance.v.map f) = A.zoom.build.map f) :
    ∃ g : X ⟶ Y, A.zoom.build.map (A.expand.v.map g) = A.zoom.build.map f := by
  let x := A.exact.snap X
  let y := A.exact.snap Y
  have step :
      A.advance.p.map ((x.pull A.expand).rep (y.pull A.expand) f) =
        (x.pull A.expand).rep (y.pull A.expand) f := by
    rw [Snap.pull_rep A.advance]
    exact ((x.pull A.expand).rep_eq_iff (y.pull A.expand) ..).mpr hf
  obtain ⟨g,hg⟩ := ha.hom _ step
  obtain ⟨g,rfl⟩ := (x.send_bijective y).surjective g
  rw [Snap.expand_send] at hg
  exact ⟨g, (Snap.rep_eq_iff ..).mp hg⟩

end Virtual

end BSD.P3.Vol.Arch

end OAI.NumberTheory.BirchSwinnertonDyer
