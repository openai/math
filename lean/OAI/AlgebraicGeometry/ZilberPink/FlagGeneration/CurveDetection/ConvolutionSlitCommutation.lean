module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionGroupCriterion
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionDiskLoops
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionRepresentation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble

/-!
# Opposite slit commutation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

variable {s : Set ℂ} (w : TwoPointConfig s)

abbrev PuncturedPlane (s : Set ℂ) := sᶜ

def shorter (y : PuncturedPlane s) : Set ℂ := {x | x ∉ s ∧ x ≠ y}

abbrev height := configFst _ w

def horizontal (s : Set ℂ) : C(TwoPointConfig s, PuncturedPlane s) :=
  ⟨fun w => ⟨w.val.2,w.property.2.1⟩,continuous_subtype_val.snd.subtype_mk _⟩

abbrev time := horizontal _ w

def hBase : shorter (time w) :=
  ⟨_,w.property.1,w.property.2.2⟩
def tBase : shorter (height w) :=
  ⟨_,w.property.2.1,w.property.2.2.symm⟩

def zLine (t : PuncturedPlane s) : C(shorter t,TwoPointConfig s) :=
  ⟨fun z => ⟨(z.val,t),z.property.1,t.property,z.property.2⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
def tLine (z : PuncturedPlane s) : C(shorter z,TwoPointConfig s) :=
  ⟨fun t => ⟨(z.val,t.val),z.property,t.property.1,t.property.2.symm⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

def zMap : GroupAt (hBase w) →* GroupAt w := FundamentalGroup.map (zLine _) _
def tMap : GroupAt (tBase w) →* GroupAt w := FundamentalGroup.map (tLine _) _
def tProj : GroupAt w →* GroupAt (time w) := FundamentalGroup.map (horizontal _) _

lemma vert (g) : tProj w (zMap w g) = 1 := by
  obtain ⟨p,rfl⟩ := all_loops g
  rfl

lemma normal [CocycleExtension] (h : s.Finite) : (tMap w).range.Normal := by
  have eq : (tMap w).range = (FundamentalGroup.map (configFst _) w).ker := by
    apply le_antisymm
    · rintro _ ⟨g,rfl⟩
      obtain ⟨p,rfl⟩ := all_loops g
      exact Eq.refl _
    · intro k hk
      obtain ⟨p,rfl⟩ := all_loops k
      obtain ⟨q,hq,v⟩ := CocycleExtension.wheels h w p (Path.Homotopic.Quotient.eq.mp hk)
      have l i : (q i).val.1 = w.val.1 := congrArg Subtype.val (v i)
      let r : Path (tBase w) (tBase w) := {
        toFun i := ⟨(q i).val.2,(q i).property.2.1,
          fun e => (q i).property.2.2 ((l i).trans e.symm)⟩
        continuous_toFun := ((continuous_subtype_val.comp q.continuous).snd).subtype_mk _
        source' := Subtype.ext (congrArg (fun a : TwoPointConfig s => a.val.2) q.source)
        target' := Subtype.ext (congrArg (fun a : TwoPointConfig s => a.val.2) q.target) }
      have er : q = r.map (tLine _).continuous :=
        Path.ext (funext fun i => Subtype.ext (Prod.ext (l i) rfl))
      rw [er] at hq
      exact ⟨loop r, Path.Homotopic.Quotient.eq.mpr hq.symm⟩
  rw [eq]; infer_instance

lemma comm (p : Path (hBase w) (hBase w)) (q : Path (tBase w) (tBase w))
    (ne : ∀ i j, (p i).val ≠ (q j).val) :
    Commute (zMap w (loop p)) (tMap w (loop q)) := by
  let F : C(I × I,TwoPointConfig s) := {
    toFun x := ⟨((p x.2).val,(q x.1).val),(p x.2).property.1,(q x.1).property.1,ne _ _⟩
    continuous_toFun := ((continuous_subtype_val.comp (p.continuous.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (q.continuous.comp continuous_fst))).subtype_mk _ }
  let P : Path w w := p.map (zLine _).continuous
  let Q : Path w w := q.map (tLine _).continuous
  exact OAI.NumberTheory.Transcendence.MumfordTate.M.path_square P P Q Q F
    (fun _ => Subtype.ext (Prod.ext rfl (congrArg Subtype.val q.source)))
    (fun _ => Subtype.ext (Prod.ext rfl (congrArg Subtype.val q.target)))
    (fun _ => Subtype.ext (Prod.ext (congrArg Subtype.val p.source) rfl))
    (fun _ => Subtype.ext (Prod.ext (congrArg Subtype.val p.target) rfl))

variable {c : ℂ} {x : GroupAt (hBase w)} {y : GroupAt (tBase w)}
  (hx : Fork.Seed (hBase w) c (time w) x)
  (hy : Fork.Seed (tBase w) c (height w) y)
include hx hy

lemma sweepZ : Sweep (zMap w).range (zMap w x) (tMap w y) := by
  rintro H h k _ ⟨g,rfl⟩
  refine hx.generates (H.comap (zMap w)) h ?_ g
  intro p hp
  obtain ⟨q,e,kq⟩ := hy.avoids
    (isCompact_range (continuous_subtype_val.comp p.continuous)).isClosed
    (by rintro _ r ⟨i,rfl⟩; exact hp i r)
  exact k _ ⟨loop p,rfl⟩ (e ▸ comm w p q fun i j eq => kq j ⟨i,eq⟩)

lemma sweepT : Sweep (tMap w).range (tMap w y) (zMap w x) := by
  rintro H h k _ ⟨g,rfl⟩
  refine hy.generates (H.comap (tMap w)) h ?_ g
  intro q hq
  obtain ⟨p,e,kp⟩ := hx.avoids
    (isCompact_range (continuous_subtype_val.comp q.continuous)).isClosed
    (by rintro _ r ⟨i,rfl⟩; exact hq i r)
  exact k _ ⟨loop q,rfl⟩ (e ▸ (comm w p q fun i j eq => kp i ⟨j,eq.symm⟩).symm)
