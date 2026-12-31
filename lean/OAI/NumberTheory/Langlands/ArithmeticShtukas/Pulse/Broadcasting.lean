module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Brush
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Gig.Dialogue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.HitAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Perform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Premises
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Tent
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.Study.StudyWittModule
import OAI.NumberTheory.Langlands.Digit.MovesGenerators
import OAI.NumberTheory.Langlands.Fr.Bridge
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Separate

/-!
# Putting the tape argument together
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticGeometry.Langlands

open Real EN ArithmeticIntersections Arith Meters Mixed Dub Rack

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {N : Sky finiteKit B.R}
variable {M : Sky.Screen B N (Physical.script T)}
variable {G : GLift N} {X : Spindle B.R} {F : Flow B X} {w : ℝ} {E : GField}

omit [HaveSun] in
private lemma minorLaw [N.Good] (H : House B N E) : H.D.MinorLaw where
  law V := by
    let f (i : V) := pl B i.val.2.val
    have cop : Pairwise fun i j => (f i).Coprime (f j) := by
      have sur (j : Post E) : post j.2.val = j := by
        obtain ⟨p,u,h⟩ := j; subst p; rfl
      refine fun i j ne => Base.Regular.coprime _ fun e => ne (Subtype.ext ?_)
      rw [← sur i.val, ← sur j.val]
      exact congrArg post (Place.finite.inj e)
    exact (Sky.Good.good_world (N := N) f cop).toWorldLaw

variable [G.Good]

private lemma airline (valid : M.Valid Set.univ Physical.rate w) {m : Marking B} (sub : M.mark G Physical.stencil ≤ m) :
    Roll.Airline G (hall M E w) m := by
  intro p _ D e W _ U h
  have s : (M.run G 1).mark Physical.stencil ≤ m :=
    le_trans (le_iSup (fun t => (M.run G t).mark Physical.stencil) 1) sub
  apply D.marked m e
    (x := fun z => G.fiber 1 e (((hall M E w).meter p e).read W (U z)))
  have eq : (fun z => G.fiber 1 e (((hall M E w).meter p e).read W (U z))) =
      (fun z => (M.run G 1).eval e (show Physical.samples.Name p from ⟨W,U z⟩)) := by
    funext z
    exact (G.eval _ _ _ (valid.reg trivial _)).symm
  rw [eq]
  exact s _ _ _ _ _ (Stencil.Gen.mk (d := Physical.stencil) (U := D.onAir)
    (S := Study.line _) (f := (G.regs 1).row)
    (T := e.system) (sample := (M.run G 1).eval e) (A := W.lab)
    (fun z => .mk (σ := Physical.samples) ⟨W,U z⟩)
    (Physical.Motion.mk W U h))

theorem broadcast
    [GroupingKit B.R] [SystemGrouping B.R] [EvalRank] [Panel]
    [BoxBranchAPI] [MarkGeoAPI.{0,0}] [DeleteAPI.{0,0}] [NatTransferWorks.{0,0}]
    [Roll.Roller] [∀ p, IsAlgClosed (Roll.field p)]
    [HaveMinimize] [LMS.JTheory.{0}] [BT.AptAPI.{0}] [GLift.CueAPI]
    (chambers : Beta.Chambers) (line : ∀ p, Roll.lineOK p)
    (flow : F.Good T)
    (valid : M.Valid Set.univ Physical.rate w)
    (joint : Marking.Joint (F.marking T ⊔ M.mark G Physical.stencil))
    (prem : Premises M E w)
    (piece : PieceAPI B N E T (meter M) w)
    (spun : Spun B X E) (store : StoreAPI B E) (loops : LoopAPI B E)
    (ambient : Ambient B.R) :
    Matinee M E w := by
  have := G.blue
  have := prem.lit.good
  have := minorLaw (hall M E w)
  have setup : Roll.StageSet F G (hall M E w) (F.marking T ⊔ M.mark G Physical.stencil) :=
    ⟨joint,le_sup_left,flow,prem.lit,airline valid le_sup_right,
      fun v => B.subsector_prime v.property,chambers,fun p _ => line p⟩
  have harmony : (hall M E w).D.HarmonyAPI := by
    apply Gig.harmony loops store ambient prem.acoustic G
    intro _ _ _ _ _ u n hi
    have := spun.deck n (by exact_mod_cast (show 1 ≤ n by omega))
    exact ⟨_,this,rfl,Roll.pinpoint u setup⟩
  apply prem.output
  intro _ _ _ _ _ e
  exact harmony.stage e (prem.initial piece e) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Trace through chart motion
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr

namespace Roll

variable {p : ℕ} [Fact p.Prime]
local notation "R" => FrameC p
local notation "A" => AinfC p
local notation "P" => logP p
local notation "K" => Tilt p (Cp p)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {σ : Study (Tilt p (Cp p))} {V} {B : Brush p κ} {d}
    (b : Wet σ V B d)
    (S : Sheet ι κ) (θ : Equiv.Perm ι)
    {U : Fr p ι} {g} (f : FrSplit U g)

open Matrix

include b f

lemma shows [Fr.ShapeAPI p] [ShellAPI] (a) {T : ℝ} (ht : 0 ≤ T) :
    ShowsOn σ V (fun z => path g a (traceLeg S θ U g B z) T) 0 T := by
  obtain ⟨W,wx,wy⟩ := f.charts
  choose n lift using (show SubAt (T*Real.exp P) W (rat g) from span_le.mp (wx _).ge)
  let C u (z : K) := Matrix.of fun i j => n i j * curve p S θ (B.ink z) u j
  have step : StepOn C (slit p) :=
    (curve_step S θ B.ink).map fun x z => Matrix.of fun i j => n i j * x z j
  refine .columns _ (step.map fun m z j => present g a ((m z).col j)) ?_ ht ?_
  · intro u _ j
    apply Study.MRegOn.map
    exact Study.mRegOn_pi fun i =>
      ((Study.wRegOn_const (n i j)).mul (b.ink u j)).mRegOn
  intro z hz u hu
  rw [path,traceLeg,raw,wy,← raw,raw_lift g a (by positivity) (C u z)]
  · rw [range_mulVecLin,Submodule.map_span,← Set.range_comp,sup_comm]
    rfl
  · intro i j
    have y := curve_wrap (S := S) (θ := θ) (b.wrap z hz) u j
    dsimp only [C,Matrix.of_apply]
    rw [← mul_assoc,Units.val_mul,val_gdiag,mul_diagonal,map_mul,y,← sub_mul]
    exact ideal_anti (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le.mp hu.1.le)) ht)
      (Ideal.mul_mem_right _ _ (lift i j))

omit b f

theorem roller [ShellAPI] (api : ∀ p : ℕ, ∀ [Fact p.Prime], Fr.API p) : Roller where
  moves := by
    intro p' _ _ _ _ _ _ _ _ _ _ _ _ op _ b S θ U' g' f T' t
    let := api
    obtain ⟨a,bd⟩ := b.bounds (S := S) (θ := θ) f T'
    refine ⟨_,bd,⟨_,_,shows b S θ f a t.le⟩,?_⟩

    obtain ⟨c,l⟩ := get_lead p' S
    apply (BLine.harmOn_const (T' * rate g' (S.path p' θ U' g'))).congr
    intro x hx
    filter_upwards [x.tendsto_pt_cn.eventually (op.mem_nhds hx)] with z hz
    have m := bd z hz
    have e := b.touch (θ := θ) f l hz (min_le_left ..) (min_le_right ..)
    have hp := lt_min (mul_pos b.damp l.1) l.1
    have st := S.step_path θ U' g'
    rw [(path_ray m).cost ⟨t.le,le_rfl⟩,rate,rate,
      le_antisymm (e.1.height_le hp m.step st) (e.2.height_le hp st m.step)]

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
