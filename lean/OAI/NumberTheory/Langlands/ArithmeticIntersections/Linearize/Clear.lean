module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Portrait
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.JLamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Lattice operations of reference forms in a portrait

Diagonal fees detect the degree of the form corresponding to the meet
reference. Thus on forms we have monotonicity and preservation of
pairwise meets and joins.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Arith LMS
open scoped Ac

namespace Ref

variable {C : Ac.{0}} [Tensor C] [Rows C] {ι : Type} {L : ι → LMS C} {A : Row C}

instance : PartialOrder (Ref L A) :=
  .lift val (fun _ _ e => ext (congrFun e))

theorem le_def {x y : Ref L A} : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

instance : Lattice (Ref L A) where
  sup x y := ⟨fun i => x i ⊔ y i, fun i => (x.bound i).sup (y.bound i)⟩
  inf x y := ⟨fun i => x i ⊓ y i, fun i => (x.bound i).inf (y.bound i)⟩
  le_sup_left x _ i := le_sup_left (a := x i)
  le_sup_right _ y i := le_sup_right (b := y i)
  sup_le _ _ _ hx hy i := sup_le (hx i) (hy i)
  inf_le_left x _ i := inf_le_left (a := x i)
  inf_le_right _ y i := inf_le_right (b := y i)
  le_inf _ _ _ hx hy i := le_inf (hx i) (hy i)

@[simp] theorem sup_apply (x y : Ref L A) (i) : (x ⊔ y) i = x i ⊔ y i := rfl
@[simp] theorem inf_apply (x y : Ref L A) (i) : (x ⊓ y) i = x i ⊓ y i := rfl

end Ref

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [∀ A, LampOK (G A)]
  {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} {m : Tuner H} {E : Arith} (P : Portrait m E) {A B : Row C}

section

omit [Fintype ι] [∀ A, LampOK (G A)] in
theorem d_diagonal (H : G.Height n L R) (A) :
    H.d (diagonal G A).val ≠ ⊥ := by
  rw [diagonal, val_lampAct, val_lampSum, Lamp.val_top, Lamp.val_bot, H.d_act]
  intro h
  have e := H.d_sum (.refl A) (shift 0 1) 0
  rw [h, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (Row.dim_pos _)), H.d_shift,
    H.d_zero, zero_add, mul_zero, add_zero, ← EReal.coe_mul] at e
  exact EReal.coe_ne_bot _ e.symm

theorem Atlas.cut_diagonal {W : WireSys C} (T : Atlas G W) (A) :
    T.cut (diagonal G A) = W.map (bip.lift (aid _) (aid _)) ⊤ := by
  rw [diagonal, T.cut_act, T.cut_sum, T.cut_top, T.cut_bot, W.prod_bot, ← W.map_seq]
  suffices bip.inl ≫ₐ (bip.shear (aid A.obj)).hom = bip.lift (aid _) (aid _) by rw [← this]; rfl
  rw [bip.inl_shear_hom, Mor.aid_seq]
  apply bip.ext_in <;> simp [Mor.add_seq]

end

namespace Portrait

theorem form_deg (x : Ref L A) : (P.form x).deg = A.dim * H.adjTop .univ x := by
  exact EReal.coe_eq_coe_iff.mp ((Form.d_top _).symm.trans (P.form_top x))

theorem form_deg_modular (x y : Ref L A) :
    (P.form (x ⊔ y)).deg + (P.form (x ⊓ y)).deg = (P.form x).deg + (P.form y).deg := by
  simp only [form_deg, Height.adjTop, Ref.sup_apply, Ref.inf_apply]
  rw [← mul_add, ← mul_add]
  congr 1
  rw [add_add_add_comm, add_add_add_comm (H.top A) (∑ i, n i * rk (x i)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← mul_add, rk_sup_add_rk_inf]

theorem form_sum_graph (x y : Ref L A) :
    (P.form (x.sum .rfl y)).d (P.atlas.cut (diagonal G A)) =
      ((P.form x).bip (P.form y)).d (aid _).graph := by
  let F := P.F.seq E.genT
  let e := F.bipIso A.obj A.obj
  have g : e.hom.push (P.atlas.cut (diagonal G A)) = (aid _).graph := by
    rw [P.atlas.cut_diagonal]
    change e.hom.push ((F.map _).push ⊤) = _
    rw [Mor.push_top, ← Mor.range_seq, AF.bipIso_lift, AF.map_aid,
      bip.range_graph]
  have c : e.symm.hom.push (aid _).graph = P.atlas.cut (diagonal G A) := by
    rw [← g, ← Mor.seq_push]
    simp
  rw [P.form_sum, ← c]
  exact Form.d_reframe_push _ e.symm _

theorem form_graph_meet [G.Cone] [JTheory.{0}] (j : ∀ i, JLamp (R i)) (x y : Ref L A) :
    ((P.form x).bip (P.form y)).d (aid _).graph =
      ((P.form (x ⊓ y)).bip (P.form (x ⊓ y))).d (aid _).graph := by
  rw [← P.form_sum_graph, ← P.form_sum_graph, P.change _ _ (d_diagonal H A),
    P.change _ _ (d_diagonal H A)]
  suffices Ready.charge n R (x.sum .rfl y) (diagonal G A).val =
      Ready.charge n R ((x ⊓ y).sum .rfl (x ⊓ y)) (diagonal G A).val by rw [this]
  unfold Ready.charge
  refine Finset.sum_congr rfl (fun i _ => congrArg (n i * ·) ?_)
  simp only [Ref.sum_apply]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [JLamp.J_diagonal (j i) (x.bound _) (y.bound _),
    JLamp.J_diagonal (j i) ((x ⊓ y).bound _) ((x ⊓ y).bound _), inf_idem, Ref.inf_apply]

structure Clear : Prop where
  pos (i) : 0 < n i
  mono {A : Row C} : Monotone (P.form (A := A))
  glb {A : Row C} (x y : Ref L A) : IsGLB {P.form x, P.form y} (P.form (x ⊓ y))
  lub {A : Row C} (x y : Ref L A) : IsLUB {P.form x, P.form y} (P.form (x ⊔ y))

def GraphTest (E : Arith) : Prop :=
  ∀ {X : E.G} (L M : Form X), L ≤ M ↔ (L.bip M).d (aid _).graph = L.deg

theorem clear [G.Cone] [JTheory.{0}] (pos : ∀ i, 0 < n i)
    (j : ∀ i, JLamp (R i)) (t : GraphTest E) : P.Clear := by
  have diag {A : Row C} (x y : Ref L A) :
      ((P.form x).bip (P.form y)).d (aid _).graph = (P.form (x ⊓ y)).deg :=
    (P.form_graph_meet j x y).trans ((t _ _).mp le_rfl)
  have mono {A : Row C} : Monotone (P.form (A := A)) := by
    intro x y h
    rw [t, diag, inf_eq_left.mpr h]
  have glb {A : Row C} (x y : Ref L A) : IsGLB {P.form x, P.form y} (P.form (x ⊓ y)) := by
    obtain ⟨f, hf⟩ := Form.exists_glb (mono (le_sup_left (a := x) (b := y))) (mono le_sup_right)
    have fx : f ≤ P.form x := hf.1 (by simp)
    have fy : f ≤ P.form y := hf.1 (by simp)
    have le : P.form (x ⊓ y) ≤ f := by
      apply hf.2
      rintro _ (rfl | rfl)
      · exact mono inf_le_left
      · exact mono inf_le_right
    have g := Form.d_mono (Form.bip_mono fx fy) (aid _).graph
    rw [(t _ _).mp le_rfl, diag, EReal.coe_le_coe_iff] at g
    have eq : P.form (x ⊓ y) = f := by
      by_contra h
      exact (Form.deg_strictMono (le.lt_of_ne h)).not_ge g
    rw [eq]
    exact hf
  refine ⟨pos, @mono, glb, ?_⟩
  intro A x y
  have lx : P.form x ≤ P.form (x ⊔ y) := mono le_sup_left
  have ly : P.form y ≤ P.form (x ⊔ y) := mono le_sup_right
  obtain ⟨f, hf⟩ := Form.exists_lub lx ly
  have le : f ≤ P.form (x ⊔ y) := hf.2 (by simpa [upperBounds] using And.intro lx ly)
  have d := Form.deg_lub_add_deg_glb hf (glb x y)
  rw [← P.form_deg_modular x y, add_left_inj] at d
  have eq : f = P.form (x ⊔ y) := by
    by_contra h
    exact (Form.deg_strictMono (le.lt_of_ne h)).ne d
  rw [← eq]
  exact hf

end Portrait
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
