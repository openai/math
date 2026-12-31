module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdBuild.LocalDegree
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunLayer
import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Change of ordinary potential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Langlands

open _root_.MeasureTheory

private theorem change_lovasz {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
    [Scope.RoomAPI] (R : Scope L W) (u : W) (hu : R.Sees u)
    (c : ℝ) (hv : c ≠ 0 → R.Valid)
    (D E : Degree L) (hD : D.hn.L2)
    (h : ∀ x, E x = D x + ↑(c * R.J (.ind x) (R.pt u)))
    (X : Score2 L) :
    E.lovasz X = D.lovasz X + ↑(c * R.J X (R.pt u)) := by
  by_cases hc : c = 0
  · simp [hc] at h ⊢
    have e : E = D := by ext; exact h _
    rw [e]
  let v := hv hc
  obtain ⟨a,b,ha,hb⟩ := v.bounded hu
  rw [← v.pt_le_iff (v.sees_base _) hu, v.fm.pt_base] at ha
  rw [← v.pt_le_iff hu (v.sees_base _), v.fm.pt_base] at hb
  let f t := R.J (.ind (X.ge t)) (R.pt u) - if t ≤ 0 then R.J (.ind ⊤) (R.pt u) else 0
  obtain ⟨fi,e⟩ : Integrable f ∧ R.J X (R.pt u) = ∫ t, f t := v.J_layer X ha hb
  have li := fi.const_mul c
  rw [e, ← integral_const_mul, ← eIntegral_coe li, Degree.lovasz, Degree.lovasz,
    ← eIntegral_add (D.admissible_of_l2 hD X.l2) li.upperIntegrable]
  congr 1
  ext t
  dsimp only [Pi.add_apply, Degree.layer, f]
  split
  · rw [h, h, ← Degree.coe_total, mul_sub, EReal.coe_sub, ← EReal.coe_add,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      ← EReal.coe_neg, neg_add, EReal.coe_add, EReal.coe_neg, EReal.coe_neg]
    ac_rfl
  · rw [h, sub_zero, sub_zero, sub_zero]

namespace Fam
namespace OrdBuild

variable {D : DivSys} {F : Fam D} [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
  [Degree.EnergyAPI.{0}] [Scope.RoomAPI] [Scope.SunAPI]
  {d : D} {o M : F.Model}

private theorem lovasz_J (hd : 0 ≤ d) (h : Near d o M) (i) (X : Score2 F.Generic) :
    (M.axis i).lovasz X.toScore = (o.axis i).lovasz X.toScore +
      ↑(D.deg d i * (F.axisScope d o i).J X ((F.axisScope d o i).pt M)) :=
  change_lovasz (F.axisScope d o i) M h _ (fun hc =>
      valid_axis hd o (lt_of_le_of_ne (D.deg_nonneg hd i) hc.symm))
    _ _ (o.axis_l2 i) (axis_J hd h i) X

variable [Degree.GridAPI.{0}]

private theorem pot_dom_free (M : F.Model) (i) :
    (M.pot i).dom = (F.free.pot i).dom := by
  obtain ⟨d,hd,l,u⟩ := M.bounds
  have h : Near (d : D) F.free M := by
    refine ⟨⟨1, zero_le_one, ?_⟩, ⟨1, zero_le_one, ?_⟩⟩
    · rwa [one_smul, le_twist_iff, ← line_zero, F.basic.twist_line, add_zero]
    · rwa [one_smul, ← line_zero, F.basic.twist_line, add_zero]
  ext X
  rw [Model.pot, Model.pot,
    ((M.axis i).pf (M.axis_l2 i)).mem_dom,
    ((F.free.axis i).pf (F.free.axis_l2 i)).mem_dom,
    lovasz_J hd h i X]
  simp [-EReal.coe_mul]

private theorem pot_dom (M N : F.Model) (i) : (M.pot i).dom = (N.pot i).dom :=
  (pot_dom_free M i).trans (pot_dom_free N i).symm

private theorem pot_J (hd : 0 ≤ d) (h : Near d o M)
    {i X} (hx : X ∈ (o.pot i).dom) :
    M.pot i X = o.pot i X + D.deg d i * (F.axisScope d o i).J X ((F.axisScope d o i).pt M) := by
  have hx' : X ∈ (M.pot i).dom := pot_dom o M i ▸ hx
  rw [Model.pot, Model.pot, ← EReal.coe_eq_coe_iff,
    ← ((M.axis i).pf (M.axis_l2 i)).lovasz_eq hx',
    lovasz_J hd h i X,
    ((o.axis i).pf (o.axis_l2 i)).lovasz_eq hx, EReal.coe_add]

private theorem pot_glue {e} (hde : d ⊓ e = 0) {M N P Q : F.Model}
    (hmn : Near d M N) (hmp : Near e M P) (hg : Glue d e N P Q)
    {i X} (hx : X ∈ (M.pot i).dom) :
    Q.pot i X + M.pot i X = N.pot i X + P.pot i X := by
  have hm (A : F.Model) : X ∈ (A.pot i).dom := pot_dom M A i ▸ hx
  have add (A B : F.Model) := ((A.axis i).pf (A.axis_l2 i)).plus_val (B.axis_l2 i) ⟨hm A, hm B⟩
  unfold Model.pot
  rw [← add, ← add, degree_glue hde hmn hmp hg]

private theorem concave (hd : 0 ≤ d) (o : F.Model) (i) (p : (F.axisScope d o i).Room) :
    GeoConcaveOn (o.pot i).dom (fun X => o.pot i X + D.deg d i * (F.axisScope d o i).J X p) := by
  rcases (show 0 ≤ D.deg d i from D.deg_nonneg hd i).eq_or_lt with h|h
  · simp only [← h, zero_mul, add_zero]
    exact (o.pot i).concave
  refine ⟨(o.pot i).concave.1, ?_⟩
  intro X hx Y hy t h0 h1
  dsimp only
  have v := valid_axis hd o h
  have cont (Z : Score2 F.Generic) : Continuous (fun q =>
      o.pot i Z + D.deg d i * (F.axisScope d o i).J Z q) :=
    continuous_const.add (continuous_const.mul (v.sf.lip_J_right Z).continuous)
  refine closure_minimal ?_
    (isClosed_le (((continuous_const (y := 1-t)).mul (cont X)).add
      ((continuous_const (y := t)).mul (cont Y))) (cont (interp X Y t)))
    (v.fm.dense_pt p)
  rintro _ ⟨M, hM, rfl⟩
  change Near d o M at hM
  dsimp only [Pi.add_apply, Pi.mul_apply]
  simp only [Set.mem_ofPred]
  rw [← pot_J hd hM hx, ← pot_J hd hM hy, ← pot_J hd hM ((o.pot i).concave.1 hx hy h0 h1)]
  rw [pot_dom o M i] at hx hy
  exact (M.pot i).concave.2 hx hy h0 h1

end OrdBuild

open OrdBuild

theorem ordinaryAPI [BasicAPI] [AxisAPI] [RRAPI] [Degree.EnergyAPI.{0}]
    [Scope.RoomAPI] [Scope.SunAPI] [Degree.GridAPI.{0}] : OrdinaryAPI where
  ord _ := {
    spec_twist := spec_twist
    spec_top := spec_top
    spec_le _ := Model.spec_mono le_rfl le_rfl
    spec_charges := spec_charges
    valid := OrdBuild.valid
    valid_total := valid_total
    isHeight := isHeight
    pot_dom := pot_dom
    pot_J h := pot_J h
    axis_J h := axis_J h
    pot_glue := pot_glue
    charges_glue h := charges_glue h
    concave := concave
  }

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
