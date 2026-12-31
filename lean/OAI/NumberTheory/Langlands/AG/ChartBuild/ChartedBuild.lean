module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.Cover
public import OAI.NumberTheory.Langlands.AG.ChartBuild.Retraction
public import OAI.NumberTheory.Langlands.AG.ChartBuild.Sheaf
public import OAI.NumberTheory.Langlands.AG.StageQP
public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
public import OAI.NumberTheory.Langlands.AG.PerfectEmbedAPI.PerfectEmbed
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.EtaleModelAPI.EtaleModel
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-! # Perfect-QP and charted geometry -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Langlands

open Space

variable {k : Type} [Field k] {X Y : Space k}

section Etale

variable [TargetLocal (k := k) Affine] [PerfectAmpleAPI] [AffineSpreadLaw]
variable [AmpleAPI] [Covers k]

lemma etale_model {f : X ⟶ Y} (hf : Etale f) (hy : PerfectQP Y)
    {L : QC.Line X} (ha : Ample L) :
    PerfectQP X ∧ ∃ (A B : Space k) (a : X ⟶ A) (b : Y ⟶ B) (g : A ⟶ B),
      IsPullback a f g b ∧ QP A ∧ QP B ∧ Etale g := by
  obtain ⟨p, hp, hc, hk⟩ := char hy
  obtain ⟨Z, hz, ⟨e⟩⟩ := hy.exists_model p
  have := perfect p hy
  have := ha.qcSepScheme
  have := etale_perfect p hf
  have h := (perfection.isAffineLimit p Z).preIso e
  have := h.law.qcqs
  obtain ⟨n, A, a, g, sq, fp, hg⟩ :=
    AffineSpreadLaw.descend h (etale_fp hf) AffineSpreadLaw.etale hf
  have he := ((PerfectEquiv.of_isIso p e.hom).comp (.π p Z n)).base sq.flip
  let i := perfection.homLift p a
  have hz' : QP ((Z.rootSystem p).obj n) := QP.rootStage p Z n
  have := fp.qcqsMap.scheme
  have : IsIso i := (PerfectEquiv.of_comp_right (f := i)
    (by rw [perfection.homLift_proj]; exact he) (.proj p A)).isIso
  have hA := PerfectAmpleAPI.qp p (fp.finiteType.comp (QP.finiteType _)) _
    (ha.pull_affine (Affine.of_isIso (inv i)))
  exact ⟨PerfectQP.of_iso (asIso i) (hA.perfection p), _, _, _, _, _, sq, hA, hz', hg⟩

lemma extra : ChartedExtra k where
  PerfectQP_etale_affine hy hf hx := (etale_model hf hy (hx.ample (.one _))).1
  Charted_of_charts p := of_charts p

lemma etale [Basics k] : EtaleModelAPI k where
  model hx hy _ hf :=
    let ⟨_, ha⟩ := ample hx
    (etale_model hf hy ha).2

end Etale

variable [AmpleAPI] [EmbeddingAPI]

lemma projective (n : ℕ) : QP (ProjSpace (pt k) (Fin n)) :=
  (ProjMap.of_closedImm (ClosedImm.of_isIso (𝟙 _))).qp

variable [Basics k]

omit [Basics k] in
lemma projective_perf (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hy : PerfectQP Y) (n : ℕ) : PerfectQP ((ProjSpace Y (Fin n)).perfection p) := by
  have := perfect p hy
  have := perfect_pt p (k := k)
  have sq := (Grass.isPullback (toPt Y) (QC.free _ (Fin n)) 1).perfection p
  exact prodPB ((projective n).perfection p)
    (a := ((Grass.pullback (toPt Y) (QC.free _ (Fin n)) 1).perfection p))
    (b := ((ProjSpace.π Y (Fin n)).perfection p))
    (PerfectQP.of_iso (asIso (perfection.proj p Y)) hy)
    (sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (perfection.proj p _))
      rfl rfl rfl rfl)

variable [Covers k] [AffineSpreadLaw] [PerfectEmbedAPI]

lemma perfectQP (hx : Charted X) {L : QC.Line X} (ha : Ample L) : PerfectQP X := by
  obtain ⟨p, hp, hc, hk⟩ := charC hx
  have := perfectC p hx
  obtain ⟨n, _, hi⟩ := PerfectEmbedAPI.embed p ha (fun A _ h => pfg A p (openC hx h))
  exact of_immersion p ((projective n).perfection p) hi

section

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma perfection_projective {f : X ⟶ Y} (hy : PerfectQP Y) (hf : ProjMap f) :
    PerfectQP (X.perfection p) := by
  obtain ⟨_, hy'⟩ := ample hy
  obtain ⟨_, ha⟩ := hf.exists_relAmple
  obtain ⟨_, ha⟩ := (ha.eventually_ample hy').exists
  have := ha.qcSepScheme
  have ha' := ha.pull_affine (Basics.affine p X)
  have := ha'.qcSepScheme
  refine perfectQP (of_charts p inferInstance QcSepScheme.separated.diagonal.immersion
    inferInstance ?_) ha'
  intro x
  have := hy'.qcSepScheme
  obtain ⟨c, hc⟩ := Chart.cover (ptMap f (ptMap (perfection.proj p X) x))
  have h := c.openImm.base (pb.isPullback f c.ι).flip
  obtain ⟨n, _, hi, -⟩ := (hf.pb_snd c.ι).exists_closedImm (.spec _)
  refine ⟨_, _, ⟨?_, (h.perfection p).etale⟩, ?_⟩
  · exact of_immersion p (projective_perf p (openP hy c.openImm) n)
      (Basics.closed p hi).immersion
  · rw [(h.cartesian p).range_ptMap, (pb.isPullback ..).range_ptMap, c.range_ptMap]
    exact hc

lemma proj_rep {f : X ⟶ Y} (hf : ProjMap f) : PQPRep (f.perfection p) := by
  intro _ Z _ _ b sq hz
  have := perfect p hz
  let i := b ≫ perfection.proj p Y
  exact PerfectQP.of_iso (sq.isoIsPullback _ _ (pbPerf p b (pb.isPullback f i)))
    (perfection_projective p hz (hf.pb_snd i))

end

variable (k) in
class Preserve : Prop where
  sep (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y} (h : Separated f) : Separated (f.perfection p)
  uc (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y} (h : UniversallyClosed f) : UniversallyClosed (f.perfection p)

lemma api [Preserve k] [TargetLocal (k := k) ClosedImm] : ChartedAPI k where
  etale_isIso f := (OpenImm.of_isIso f).etale
  etale_comp := Locally.comp
  etale_of_comp := Locally.etale_cancel
  etale_base hf sq := Locally.base hf sq
  closed_base hf sq := ClosedImm.base hf sq
  PerfectQP_qcSepScheme := scheme
  PerfectQP_charted := charted
  PerfectQP_pt p := ptP p
  PerfectQP_prod := prodP
  PerfectQP_rep := rep
  PerfectQP_openImm h := openP h
  PerfectQP_red h := redP h
  Charted_of_iso := of_iso
  Charted_isPerfect h p := perfectC p h
  Charted_reduced := reducedC
  Charted_prod := prodC
  Charted_pullback := pullC
  Charted_openImm := openC
  Charted_red h := redC h
  Charted_red_immersion h := Covers.red h
  Charted_red_closed h S hs :=
    (Covers.red h hs.isLocallyClosed).closedImm (by rwa [range_red])
  PQPRep_of_immersion := rep_immersion
  PQPRep_charted := of_rep
  PQPProper_of_isIso := pqpp_isIso
  PQPProper_of_closedImm := pqpp_closed
  PQPProper_comp := pqpp_comp
  PQPProper_base := pqpp_base
  PerfectQP_exists_ample := ample
  Charted_perfectQP h := perfectQP h
  ProjMap_pqpProper p _ _ _ hf :=
    ⟨proj_rep p hf, Preserve.sep p hf.proper.separated, Preserve.uc p hf.proper.universallyClosed⟩
  ProjMap_charted p _ _ _ hf hy :=
    have := hy.fpqcSheaf
    of_rep (proj_rep p hf) hy (Preserve.sep p hf.proper.separated)
      (fpqc_rel p hf.finiteType.locallyFiniteType.representable.relFpqc)

end OAI.NumberTheory.Langlands.AG.ChartBuild
