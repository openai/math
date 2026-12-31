module

public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
public import OAI.NumberTheory.Langlands.AG.SectionExtension
public import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Clearing denominators: closure
-/

public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space QC

variable {k : Type} [CommRing k] {X : Space k}

lemma QuasiSeparated.compactOverlaps (h : QuasiSeparated (toPt X)) : CompactOverlaps X := by
  intro a b
  have hb : QuasiCompact b.ι := QuasiCompact.of_comp (QcSepScheme.quasiCompact _) h
  have := ((hb.pb_fst a.ι).isQuasiCompact (IsAffine.spec _).isQuasiCompact).compact
  have ha := (isCompact_range (continuous_ptMap (pb.fst a.ι b.ι))).image (continuous_ptMap a.ι)
  rwa [(pb.isPullback _ _).range_ptMap, Set.image_preimage_eq_inter_range,
    Set.inter_comm, Chart.range_ptMap, Chart.range_ptMap] at ha

lemma QC.Line.powSec_powers (L : Line X) (s : L.sheaf.Sec) :
    Powers s (L.powSec s) where
  first := ⟨𝟙 _, (L.powSec_one s).symm⟩
  add m n := ⟨_, (L.powSec_add s m n).symm⟩

lemma QC.Sec.powers (s : (unit X).Sec) :
    Powers (L := Line.one X) s (fun n => s ^ n) where
  first := ⟨𝟙 _, (pow_one s).symm⟩
  add m n := by
    refine ⟨(tensorLid (unit X)).hom, ?_⟩
    rw [pow_add]
    exact Sec.ext fun _ x => tensorLid_hom_tmul _ _

lemma QuasiSeparated.sectionExtension [IsScheme X] [CompactSpace X.Pt]
    (h : QuasiSeparated (toPt X)) : SectionExtension X := by
  intro Y j L hj hc
  obtain ⟨s, hs⟩ := Pic.cut_cls.mp hc
  exact clearing_of_powers h.compactOverlaps hj hs.symm (L.powSec_powers s)
    fun _ hn => L.nonvanishing_powSec s hn

lemma sectionExtension (X : Space k) [QcSepScheme X] : SectionExtension X :=
  (QcSepScheme.sep X).quasiSeparated.sectionExtension

theorem extensionAPI : ExtensionAPI where
  kill s hj hr _ hv := (Line.powSec_powers _ s).kill hj hr _ hv
  extend s hj hr u := (Line.powSec_powers _ s).extend hj hr
    QcqsScheme.quasiSeparated.compactOverlaps u
  kill_function := by
    intro k _ X Y _ _ j M s hj hr v hv
    refine (s.powers.kill hj hr v hv).mono fun n hn => Sec.ext fun A x => ?_
    change ((s ^ n).eval x : A) • v.eval x = 0
    rw [← tensorRid_hom_tmul]
    change M.tensorRid.hom.app x ((v.tensor _).eval x) = 0
    rw [hn, Sec.eval_zero, QC.Hom.app_zero]
  extend_function := by
    intro k _ X Y _ j M s hj hr u
    refine (s.powers.extend hj hr QcqsScheme.quasiSeparated.compactOverlaps u).mono ?_
    rintro n ⟨v, hv⟩
    refine ⟨v.map M.tensorRid.hom, ?_⟩
    rw [Sec.pull_map, hv]
    exact Sec.ext fun A x => tensorRid_hom_tmul (M := M) (x := j.app x) _ _

end OAI.NumberTheory.Langlands.AG
