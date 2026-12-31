module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Stage

/-!
# Camera snaps

One reel grid per width. Center biases may vary. Choose a quantized
point per code, quiet even on unused cells; the tone only depends on
the coarse camera snap. The fine camera of the grid is redundant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter _root_.MeasureTheory TimeGroup

variable (μ : Mission)

lemma arch (r) : (μ.P.τ r).Arch := (μ.valid.tint r).toArch

lemma view_res (k : ℕ) : EE 0.84 k ∈ Set.Icc 1 (Real.exp (2*k)) := by
  refine ⟨one_le_EE .., Real.exp_le_exp.mpr ?_⟩
  rcases k with _ | k
  · norm_num
  · exact (Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.succ_pos _) (by norm_num)).trans
      (by linarith)

lemma view_choice (k) :
    ∃ g : μ.C.Grid k, g.Ready μ.P.τ ∧
      μ.C.Focus μ.P.τ k g.coarse (μ.C.frame k) (EE 0.84 k) :=
  let ⟨g,a,b,_⟩ := Reel.exists_ready k (arch μ) (view_res k) (view_res k)
  ⟨g,a,b⟩

def view (k) := (view_choice μ k).choose

lemma view_ready (k) : (view μ k).Ready μ.P.τ := (view_choice μ k).choose_spec.1
lemma tiles (k) : (view μ k).Tiles := μ.budget.tiles _ (arch μ) k _ (view_ready μ k)

lemma focus (k) : μ.C.Focus μ.P.τ k (view μ k).coarse (μ.C.frame k) (EE 0.84 k) :=
  (view_choice μ k).choose_spec.2

abbrev Code (k) := (view μ k).Code
abbrev Screen (k) := Fin (view μ k).coarse.n

variable {k : ℕ}

instance : Nonempty (Code μ k) := ⟨(view μ k).code 1⟩

abbrev shoot := (view μ k).code
abbrev coarse (d : Code μ k) : Screen μ k := d.2.1
abbrev snap (z : Step μ k) := coarse μ (shoot μ z)

lemma shoot_meas (d : Code μ k) : MeasurableSet {z | shoot μ z = d} := by
  obtain ⟨_,_,h⟩ := (view_ready μ k).2
  have e : IsClosed {z | μ.C.record k z = d.1} :=
    isClosed_eq (μ.C.continuous_record k) continuous_const
  refine (e.measurableSet.inter (((focus μ k).measurable.prodMk h.measurable)
    (measurableSet_singleton d.2))).congr ?_
  exact Set.ext fun z => by
    change _ ↔ shoot μ z = d
    rw [Prod.ext_iff]
    rfl

abbrev pitch (z : Step μ k) := z.1.toAdd

structure Visible (b : ℤ) (z : Step μ k) : Prop where
  mask : Masked μ z
  frame : |pitch μ z| ≤ k
  quiet : |slide μ b z| ≤ wave 0.5 k

open scoped Classical in
def tap (b : ℤ) (c : Screen μ k) : Tone μ :=
  if h : ∃ z, Visible μ b z ∧ snap μ z = c then (read μ b h.choose).2 else 1

def spot (b : ℤ) (d : Code μ k) : Point μ k :=
  (stamp μ b d.1, tap μ b (coarse μ d))

lemma spot_quiet (b) (d : ∀ k, Code μ k) :
    Muted (fun k => spot μ b (d k)) := by
  refine Chaste.small (show (0.5:ℝ) < 0.813 by norm_num) (.of_forall fun k => ?_)
  change |(tap μ b (coarse μ (d k))).1.toAdd| ≤ _
  rw [tap]
  split
  case isTrue h => exact h.choose_spec.1.quiet
  case isFalse => change |(0:ℝ)| ≤ _; rw [abs_zero]; exact Real.rpow_nonneg (by positivity) _

variable {μ} {b : ℤ} {x y : Step μ k}

lemma snap_rub (h : Visible μ b x) (g : Visible μ b y) (s : snap μ x = snap μ y) :
    Rubbing ((read μ b y).1,(read μ b x).2) (read μ b y) := by
  have e := (focus μ k).fine s
    (Reel.scene_le (arch μ) (h.frame.trans (by linarith)))
    (Reel.scene_le (arch μ) (g.frame.trans (by linarith)))
  rw [one_div] at e
  have p : 0 ≤ (EE 0.84 k)⁻¹ := inv_nonneg.mpr (by linarith [one_le_EE 0.84 k])
  refine ⟨rfl,?_,?_⟩
  · have hx : |x.1.toAdd - y.1.toAdd| ≤ _ := e none
    change |slide μ b x - slide μ b y| ≤ _
    rw [slide, slide,add_sub_add_right_eq_sub, ← neg_sub', abs_neg]
    unfold smudge; linarith
  · rintro (_|r) v i j
    · rw [wash]
      simpa [smudge] using p
    let T := μ.P.τ r
    let X := (μ.C.blur k x).2⁻¹
    let Y := (μ.C.blur k y).2⁻¹
    have near (i j) : ‖T.T X i j - T.T Y i j‖ ≤ smudge k :=
      (Complex.norm_le_abs_re_add_abs_im ..).trans
        ((add_le_add (e (some (⟨r,i,j⟩,false))) (e (some (⟨r,i,j⟩,true)))).trans
          (by unfold smudge; linarith))
    change ‖T.T (v.flip (timbre (read μ b x))) i j - _‖ ≤ _
    rw [read_timbre h.mask, read_timbre g.mask]
    cases v with
    | face => exact near i j
    | back =>
      change ‖T.T X⁻¹ i j - T.T Y⁻¹ i j‖ ≤ _
      rw [(arch μ r).T_inv X,(arch μ r).T_inv Y,Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, ← star_sub,norm_star]
      exact near j i

lemma spot_rub (h : Visible μ b x) :
    Rubbing (spot μ b (shoot μ x)) (read μ b x) := by
  change Rubbing ((read μ b x).1,tap μ b (snap μ x)) _
  rw [tap]
  split
  case isTrue e => exact snap_rub e.choose_spec.1 h e.choose_spec.2
  case isFalse n => exact (n ⟨x,h,rfl⟩).elim


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
