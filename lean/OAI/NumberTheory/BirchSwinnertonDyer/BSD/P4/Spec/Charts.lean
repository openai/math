module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Charts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Substitution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Charts.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.RestrictedUnique
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Extras
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SD.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Swift.Swift

/-!
# Bridge to the chart statement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace BSDSpec Ports

namespace WaterProof

open Ports.Disk Probe P3 Vol Depth

variable (C : Context)

section

variable (i : Disk.Index) {d : Closed} {U : Opens ℂ} {g : ℂ → ℂ}
    (hg : Substitution d U g)

abbrev substitutedLane :=
  Charts.lane (P := C.R.P.up) (substitution hg) (prec i) (disc d) hg.contains

abbrev current : Current (storm C) i d U g where
  lane := substitutedLane C i hg
  same _ := Iso.refl _
  acts p hp X Y f := by
    erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    exact acts_after C.R.q.up i hg.contains hg.hol p hp _ (expands_entire C.R.q.up f)
  union := growth (substitutedLane C i hg)
  enter := growthι (substitutedLane C i hg)
  cone X _ _ h := growthι_raise (substitutedLane C i hg) X h
  colimit X Z a ha := by
    have h := growthι_desc (substitutedLane C i hg) X a (fun e => ha _ _ e)
    exact ⟨_, h, fun b hb => growth_ext _ fun s => (hb s).trans (h s).symm⟩
  promotes f s := by
    refine (MatSystem.Hom.eventually_acts f s).mono ?_
    rintro t ⟨k,hk⟩
    exact ⟨k, levels C hk, hk.naturality _⟩

end

abbrev currents : Currents (dock C) where
  toStorm := storm C
  atSubstitution i _ _ _ hg := current C i hg

private theorem map_shift {D : Type*} [Category D] [Abelian D] {X Y : ℤ → D}
    (f : ∀ j, X j ⟶ Y j) (i j k : ℤ) (h : j = i) :
    eqToHom (congrArg (fun j => X j ⊞ X k) h.symm) ≫
      biprod.map (f j) (f k) ≫
      eqToHom (congrArg (fun j => Y j ⊞ Y k) h) = biprod.map (f i) (f k) := by
  subst j
  simp

private theorem liftReading {A B D : Type 1}
    [LargeCategory A] [Preadditive A] [LargeCategory B] [Preadditive B]
    [LargeCategory D] [Abelian D]
    (a : BPair A) (b : BPair B) (L : A ⥤ D) [L.Additive] (U : B ⥤ D) [U.Additive]
    (f : (recoverB a).map L ⟶ (recoverB b).map U) (hf : Lv.HE f)
    (j : ∀ n, L.obj (a.R n) ⟶ U.obj (b.R n)) (e : ∀ n, j n = f.f n) :
    ∃ (k : a.Reading L) (c : b.Reading U) (E : HomotopyEquiv k.chain c.chain),
      ∀ n, (k.chart n).inv ≫ E.hom.f (n+1) ≫ (c.chart n).hom =
        biprod.map (j n) (j (n+1)) := by
  obtain ⟨E, hE⟩ := hf
  refine ⟨readingB _ _, readingB _ _, E, fun n => ?_⟩
  rw [e, e, hE, Paired.Pair.complexFunctor_map_f]
  exact map_shift f.f n _ _ (add_sub_cancel_right n 1)

open SD

section
variable (Q : Pair (dock C)) (h : Fold.Strict Ban.rank (recover Q))

private abbrev mass₀ := Jensen.potMass (lanePivot C (recover Q))

include h

private theorem massive : Potential.HasCurvature Q.potential (mass₀ C Q) := by
  change Potential.HasCurvature (promote _ (recover Q)).potential _
  rw [potential_eq C _ h]
  exact (h.rapidBounds paceOne).hyp.bounds.curvature_entire

private theorem mass_fixed {q} (M : Lift (recover Q) q) :
    Jensen.potMass M.blocks.p = mass₀ C Q := by
  have ld (n) : Jensen.ld (M.blocks.p n) = Jensen.ld (lanePivot C (recover Q) n) :=
    (funext ((M.fixed h).log_det n)).trans (det_eq C _ h n)
  simp_rw [mass₀, Jensen.potMass, ld]

variable (i : Disk.Index) {d : Closed} {U : Opens ℂ} {g : ℂ → ℂ}
    (hg : Substitution d U g)

private theorem relay {q} (M : Lift (recover Q) q) (w : Fold.RapidBounds M.pair)
    (he : Lv.Recount g (disc d) M.pair (M.pair.map (substitutedLane C i hg))
      ((recover Q).map (growth (substitutedLane C i hg)))) :
    Reads (lens C.R.q.up i) M.port (substitutedLane C i hg)
      ((mass (massive C Q h)).integral (countZeros g d)) := by
  have e := (he (.of_hyp w.hyp)).1
  erw [mass_fixed C Q h M] at e
  exact reads _ M.port _ e

private theorem computes {m} (hm : ∀ s, Link.Active m s → Ready (recover Q) s ∧
      ∀ M : Lift (recover Q) (Lin s), Fold.RapidBounds M.pair) :
    Computes (current C i hg) Q (mass (massive C Q h)) m := by
  let L := substitutedLane C i hg
  have e : L = Lv.substitution (substitution hg) (prec i) (disc d) hg.contains :=
    Lv.flow_eq (substitution hg) ..
  refine ⟨counts hg _, fun v A hx => ?_, fun s hs hi A hx => ?_⟩
  · let M := sqLift h v
    obtain rfl := hx.unique (M.fixed h)
    obtain ⟨_, k⟩ := h.exists_plan
    obtain ⟨a, ha, he, re⟩ := (h.picture v).bridgeUp _ _ _ _ e (h.plan _ _) k
    refine ⟨relay C Q h i hg M (h.rapidBounds v) re,
      liftReading M.port Q.toBPair L (growth L) a he _ (fun n => ?_)⟩
    change L.map (𝟙 _) ≫ growthι L ((recover Q).R n) v = a.f n
    rw [ha, L.map_id, Category.id_comp]
  · obtain ⟨r, w⟩ := hm s ⟨hs, hi⟩
    obtain ⟨M⟩ := linLift h r
    obtain rfl := hx.unique (M.fixed h)
    obtain ⟨a, ha, he, re⟩ :=
      (M.picture h.nonneg r).bridgeDown _ _ _ _ e (r.plan h.nonneg)
    obtain ⟨c, k, E, hE⟩ := liftReading Q.toBPair M.port (growth L) L a he _ (fun _ => rfl)
    refine ⟨relay C Q h i hg M (w M) re, k, c, E, _, hE, fun n v => ?_⟩
    obtain ⟨b, hb, heq⟩ := ha n v
    rw [Lv.Shows, Lv.geo_half, r.radius h.nonneg] at hb
    exact ⟨b, Lift.gauged hb, heq⟩

end

theorem charted : Charted (currents C) := by
  refine ⟨records C, extras C, recenter C, restrictedLevels C, fun Q hQ => ?_⟩
  have h := jumps_strict C Q hQ
  obtain ⟨m, hm⟩ := (Link.linear ((JumpBridge.jumps_iff C Q).mp hQ)).exists
  exact ⟨⟨_, fixedLevels C Q hQ⟩, _, m, curvature (massive C Q h),
    fun i _ _ _ hg => computes C Q h i hg hm⟩

end WaterProof

theorem chartResult (C : Context) : ChartResult (dock C) :=
  ⟨_, WaterProof.charted C⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
