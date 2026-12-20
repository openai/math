module

public import OAI.NumberTheory.BSD.C10.Stage.ExpansionExists
public import OAI.NumberTheory.BSD.C10.Stage.RankTr
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.Loss.Weigh
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Var
open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius Quaternion

variable {I : Idx} {Ω : Sample} {s t : XStage I Ω}

/-- The query has prescribed link and width after elimination,
even when the covariance varies. -/
structure Launch (a : ℝ) (x v : QCol I) (b : ℝ)
    (g : s.Emb t) (q : Shot.At t.A) (d : ℝ) : Prop where
  pos : 0 < d
  fresh : g.emb.Fresh q.emb
  link Z ω : ((t.varX Z ω).m * q.col).submatrix g.anc id = s.B * (x + Z.m * v)
  width Z ω : a * (d - (t.varX Z ω).eval q.col) = b - a * Z.eval v

private def ones : QCol I := Matrix.of fun _ _ => 1

def diag (x : QCol I) := Matrix.diagonal fun i => x i ()

private theorem diag_mul (x : QCol I) : diag x * ones = x := by
  ext i j : 1
  simp [diag,ones]

theorem eventually_launch [Nonempty I] {a : ℝ} (ha : 0 < a)
    (x v : QCol I) (b l : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ f : s.Expansion I (diag x) (diag v)ᴴ r,
      ∃ q d, l ≤ a*d ∧ Launch a x v b f.emb q d := by
  have hn : (ones : QCol I) ≠ 0 :=
    fun e => one_ne_zero (congrArg (fun m => m (Classical.arbitrary _) ()) e)
  have ht := tendsto_atTop_add_const_left atTop (b/a)
    (tendsto_id.atTop_mul_const (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (ht.const_mul_atTop ha).eventually (eventually_ge_atTop l)] with r hr hl f
  refine ⟨(Shot.of ones).place f.fresh, _, hl, hr, f.clean, ?_, ?_⟩
  · intro Z ω
    rw [Shot.link_place, f.varX_cross, Shot.col_of, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_assoc, diag_mul, diag_mul]
  · intro Z ω
    rw [Shot.eval_place, f.varX_diag, Shot.col_of, QHerm.eval_add, QHerm.eval_smul,
      QHerm.eval_one, QHerm.eval_cong, Matrix.conjTranspose_conjTranspose, diag_mul,
      id_eq, ← sub_sub, add_sub_cancel_right, mul_sub, mul_div_cancel₀ _ ha.ne']

open ShaFiniteness.Stage
open ShaFiniteness.Stage.Transport.External
open scoped NNReal
variable {e : Engine} {E : e.P.External}

private theorem cyl_mono {c : Cfg} (F : e.P.External) :
    Monotone (Formula.cyl (e := e) (c := c) (E := E) F) := by
  intro u v h
  rw [← Formula.grow_left, ← Formula.grow_left]
  exact Formula.grow_mono _ h

abbrev exit (e : Engine) {A : Idx} (q : Shot.At A) (d : ℝ) (l : ℝ≥0) :=
  e.out (q.s.exit d (.front l))

variable {x v : QCol I} {b : ℝ}
variable {g : s.Emb t} {q : Shot.At t.A} {d : ℝ}

private theorem bits {L M : Type*} [Preorder L] [Lattice M] {i : L → M}
    (hi : Monotone i) (P : M) (A : L) :
    Monotone (fun C => i A ⊔ (P ⊓ i C)) ∧ (∀ C, A ≤ C → i A ⊔ (P ⊓ i C) ≤ i C) ∧
      (∀ C, A ≤ C → i A ⊓ (P ⊓ i C) = P ⊓ i A) :=
  ⟨fun _ _ h => sup_le_sup le_rfl (inf_le_inf le_rfl (hi h)),
    fun _ h => sup_le (hi h) inf_le_right,
    fun _ h => by rw [inf_left_comm, inf_of_le_left (hi h)]⟩

variable [QueryAPI] [e.Good] [e.N.Master] [e.Queryable]

theorem Launch.image (h : Launch e.a x v b g q d)
    (p : Penalty (Formula e s.cfg E)) (l : ℝ≥0) (A : Formula e s.cfg E) :
    ∃ f : Formula e s.cfg E → Formula e t.cfg (E ⊗ₓ exit e q d l),
      Monotone f ∧
      (∀ C, A ≤ C → f C ≤ (C.tr g.hom).cyl _) ∧
      ∀ (C) (_ : A ≤ C) (Z) (_ : 0 ≤ Z),
        let w := s.W Z (x + Z.m * v) (b - e.a * Z.eval v)
        t.rho Z (f C) - t.rho Z ((A.tr g.hom).cyl (exit e q d l)) =
          w (Penalty.one l C + p) - w (Penalty.one l A + p) := by
  let i : Formula e s.cfg E → _ := fun U => (U.tr g.hom).cyl (exit e q d l)
  have hi : Monotone i := (cyl_mono _).comp (Formula.tr_mono _)
  let P := project t.cfg q d (p.push (·.tr g.hom)) l
  obtain ⟨mono,le,inf⟩ := bits hi P A
  refine ⟨_, mono, le, ?_⟩
  intro C hC Z hZ w
  have eq U : t.rho Z (P ⊓ i U) = w (Penalty.one l U + p) - w (Penalty.one l ⊥ + p) := by
    unfold w
    rw [XStage.W, XStage.W, ← Sample.mean_sub]
    exact Ω.mean_congr fun ω => by
      have H := project_rank_inf g.emb q h.fresh (t.legal_of_nonneg hZ ω) h.pos p l U
      rw [g.varX, h.link, h.width] at H
      exact H
  have key := t.rho_val Z (i A) (P ⊓ i C)
  rw [inf C hC, eq, eq] at key
  change t.rho Z (i A ⊔ (P ⊓ i C)) - t.rho Z (i A) = _
  linear_combination key

/-- Step projections realized at a higher selection.
One map for all targets; its rank formula holds throughout the PSD cone,
with no dependence on the point planned for taking shadows. -/
theorem launch_capture [DSL] (X : XSystem e Ω) [Nonempty I] (i : X.Sel)
    (x v : QCol I) (b : ℝ) (p : Penalty (X.Tpl i I E)) (l : ℝ) (A : X.Tpl i I E)
    (hl : 0 < l) :
    ∃ (j : X.Sel) (h : i ≤ j) (f : X.Tpl i I E → X.Tpl j I E),
      Monotone f ∧ ∀ C, A ≤ C → f C ≤ X.lift h C ∧ ∀ Z, 0 ≤ Z →
        let W := (X.space i I).W Z (x + Z.m * v) (b - e.a * Z.eval v)
        (X.space j I).rho Z (f C) = (X.space i I).rho Z A +
          (W (Penalty.one l C + p) - W (Penalty.one l A + p))/l := by
  have ha : 0 < (e.a : ℝ) := by exact_mod_cast e.N.pos
  obtain ⟨_,⟨f,loc,s,t,_⟩,h⟩ := (Filter.Eventually.and
    ((X.split_space i I).eventually_expansion I (diag x) (diag v)ᴴ _
      (.diagonal _) (.conjTranspose (.diagonal _)))
    (eventually_launch ha x v b l)).exists
  obtain ⟨q,d,hld,L⟩ := h f
  let F := exit e q d ⟨l,hl.le⟩
  have vol : F.lim.vol = l :=
    (e.out_lim_vol (q.s.exit_fits (p := .front ⟨l,hl.le⟩) L.pos hld)).trans (q.s.exit_weight ..)
  obtain ⟨w⟩ := X.widen f.emb loc s t F (X.supply.out _) (vol.symm ▸ hl)
  obtain ⟨g,mg,hg,r⟩ := L.image p ⟨l,hl.le⟩ A
  have cw := OrderHomClass.monotone (w.capture (E := E))
  refine ⟨_,w.le,_,cw.comp mg,fun C hC =>
    ⟨(cw (hg C hC)).trans_eq (w.capture_under C), ?_⟩⟩
  intro Z hZ W
  have hz := (X.space w.j I).legal_of_nonneg hZ
  rw [Function.comp_apply, ← sub_eq_iff_eq_add', ← X.rho_lift w.le hz A,
    ← w.capture_under, w.rho_capture hz, w.rho_capture hz, ← sub_div, vol,
    r C hC Z hZ]
  rfl

end OAI.NumberTheory.BSD.C10.Var
