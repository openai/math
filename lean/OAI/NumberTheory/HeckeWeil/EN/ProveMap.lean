module
public import OAI.NumberTheory.HeckeWeil.EN.Lace
public import OAI.NumberTheory.HeckeWeil.EN.Rectify
public import OAI.NumberTheory.HeckeWeil.EN.MapAPI
public import OAI.NumberTheory.HeckeWeil.EN.ProveImage

/-!
# Assembly of MapAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale} {A B C : Reg s}

lemma proveOnto (G : Geo s) (p : Value A B) [EA G] : OntoResults G p where
  project_iff h := ENProof.project_iff h
  emit_project h := ENProof.emit_project h
  push_eq h := ENProof.push_eq h
  push_eq_project h := ENProof.push_eq_project h
  project_anchor h := ENProof.project_anchor h
  project_shift h := ENProof.project_shift h
  project_mono h := ENProof.project_mono h
  project_cap h := ENProof.project_cap h
  project_inf h := ENProof.project_inf h
  project_comp h := ENProof.project_comp h
  gap_project h := ENProof.gap_project h
  dist_project h := ENProof.dist_project h
  continuous_project h := ENProof.continuous_project h
  project_pull h := ENProof.project_pull h
  pull_inf_project h := ENProof.pull_inf_project h
  len_inflate h := ENProof.len_inflate h
  len_inflate_zero h := ENProof.len_inflate_zero h
  gap_inflate h := ENProof.gap_inflate h
  dist_inflate h := ENProof.dist_inflate h
  inflate_le h := ENProof.inflate_le h
  inflate_inj h := ENProof.inflate_inj h
  inflate_inf h := ENProof.inflate_inf h
  inflate_inf_anchor h := ENProof.inflate_inf_anchor h
  inflate_clip h := ENProof.inflate_clip h
  pull_project h := ENProof.pull_project h

lemma proveMonoMap (G : Geo s) (i : Value A B) [EA G] : MonoMapResults G i where
  restrict_iff h := ENProof.restrict_iff h
  restrict_emit h := ENProof.restrict_emit h
  pull_eq h := ENProof.pull_eq_r h
  pull_eq_restrict h := ENProof.pull_eq_restrict h
  restrict_anchor h := ENProof.restrict_anchor h
  restrict_shift h := ENProof.restrict_shift h
  restrict_mono h := ENProof.restrict_mono h
  restrict_cap h := ENProof.restrict_cap h
  restrict_sup h := ENProof.restrict_sup h
  restrict_comp h := ENProof.restrict_comp h
  gap_restrict h := ENProof.gap_restrict h
  dist_restrict h := ENProof.dist_restrict h
  continuous_restrict h := ENProof.continuous_restrict h
  restrict_push h := ENProof.restrict_push h
  push_sup_restrict h := ENProof.push_sup_restrict h
  restrict_pull h := ENProof.restrict_pull h

lemma proveExact (G : Geo s) (i : Value A B) (p : Value B C) [EA G] : ExactResults G i p where
  kernel h := ENProof.kernel h
  graded_len h := ENProof.graded_len h
  graded_gap h := ENProof.graded_gap h
  graded_dist h := ENProof.graded_dist h
  restrict_inflate h := ENProof.restrict_inflate h
  project_preimage h := ENProof.project_preimage h
  peel h := ENProof.peel h
  descend h := ENProof.descend h
  descend_iff h := ENProof.descend_iff h
  project_inflate h := ENProof.project_inflate h

lemma proveLace (G : Geo s) [EA G] : LaceResults G where
  laced h := ENProof.laced h
  val_inflate h := ENProof.val_inflate h
  precision_descend h := ENProof.precision_descend h
  project_fst h := ENProof.project_fst h
  restrict_inr h := ENProof.restrict_inr h
  rectify h := ENProof.rectify h
  lower_rectify h := ENProof.lower_rectify h

/-- MapAPI, including ImageAPI. -/
theorem mapAPI : MapAPI where
  toImageAPI := imageAPI
  onto G _ _ p _ _ := proveOnto G p
  monoMap G _ _ i _ _ := proveMonoMap G i
  exact G _ _ _ i p _ _ := proveExact G i p
  lace G _ _ := proveLace G

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
