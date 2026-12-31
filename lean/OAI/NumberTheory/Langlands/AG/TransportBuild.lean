module

public import OAI.NumberTheory.Langlands.AG.HeightModel
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ValuativeDefs
import OAI.NumberTheory.Langlands.AG.Ideal
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ValuativeFpqc

/-! # Transport for charted modifications -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] [ChartedAPI k]
variable {X Y : Space k} {f : Y ⟶ X}

lemma PQPProper.charted_valuative (hf : PQPProper f)
    (hx : Charted X) (hy : Charted Y) : ValuativeExistence f := by
  have := hx.fpqcSheaf
  have := hy.fpqcSheaf
  apply hf.universallyClosed.valuativeExistence_fpqc hf.separated (relFpqc f)
  obtain ⟨U, a, h, surj⟩ := hx.atlas
  have hj : FpqcJoint (fun _ : Unit => a) :=
    .of_flat_lfp (fun _ => h.etale.smooth.flat)
      (fun _ => h.etale.smooth.locallyFinitePresentation) (fun x => ⟨(), surj x⟩)
  have := h.domain.qcSepScheme
  have := (hf.rep (pb.isPullback f a) h.domain).qcSepScheme
  refine fun _ x => (hj x).mono ?_
  rintro _ φ ⟨_, z, e⟩
  exact BaseStable.pb_factor _ (representable (pb.snd f a))
    (ofPoint z) (by rw [ofPoint_comp, e])

variable (k)

theorem heightTransportAPI : HeightTransportAPI k where
  transport {X Y} _ {t f} hf hy hx hi A x hx' := by
    obtain ⟨z, ez, uz⟩ := hi (X.map (toFrac A.R) x) (by
      intro p
      rw [Subsingleton.elim p ⊥, Set.mem_compl_iff, Parameter.point_zeroSet, ← t.map]
      exact (map_ne_zero_iff (toFrac A.R).hom (IsFractionRing.injective A.R _)).mpr hx')
    obtain ⟨y, rfl, rfl⟩ := hf.charted_valuative hx hy _ _ ez
    refine ⟨y, rfl, fun w ew => hf.separated.eq_of_injective
      (g := toFrac A.R) (IsFractionRing.injective A.R _) ew (uz _ ?_)⟩
    change f.app w = _ at ew
    rw [f.naturality, ew]

end OAI.NumberTheory.Langlands.AG
