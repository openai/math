module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Movement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Reels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Narrow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Gate

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

open Filter

variable {L : Ac.{0}} [Tensor L] [Abel L] [Measured L] {l : TFun N L}

variable [Abel N] [Measured N] [Abel M] [Measured M]

structure Ramp (c : Corner R m) (l : TFun N L) where
  low : WireSquare l m
  rat : Arm l c.rat
  code {X Y : N} (f : Mor (l X) (l Y)) :
    R.ratClass.gen.map (rat.cast f) = c.code (low.arm.cast f)
  fuel (g : Gate l) : 0 < len N g.V →
    ∀ δ, 0 < δ → ∃ k : Kit c (low.arm.cast g.arrow), k.Burns δ

namespace Ramp

variable [Abel I] [Measured I] (r : Ramp c l) (x : WireSquare i c.wire)

abbrev mid : Arena i l R.RatCat :=
  ⟨c.rat,(x.arm.seq (.post _ R.nObjT)).seq (.post _ R.toRatT),r.rat⟩

abbrev cue (g : Gate l) : Cue c i g.U g.V :=
  ⟨x.arm,_,_,r.code g.arrow⟩

omit [Abel N] [Measured N] [Abel I] [Measured I] in
private theorem prog_ext {D : Ac.{0}} {w : N → D} (a b : Program i U V w)
    (h : ∀ {X Y} (f : Mor (i X) (i Y)), a.act f = b.act f) (k : a.gate = b.gate) :
    a = b := by
  cases a; cases b
  exact Program.mk.injEq .. |>.mpr ⟨by funext; apply h,k⟩

theorem mid_prog (g : Gate l) :
    (r.mid x).program g = (r.cue x g).prog := by
  refine prog_ext _ _ (fun f => ?_) rfl
  simp [mid,Cue.prog,Cue.coh,Arena.program]
  rfl


variable {B : Ac.{0}} [Abel B] [Measured B] [Tensor B] {b : TFun N B}

theorem play_prog (p : Stage c.wire m b) (g : Gate l) :
    ((p.change x).narrow r.low).arena.program g = (r.cue x g).on p :=
  prog_ext _ _ (fun _ => WireSquare.arm_seq ..) (WireSquare.arm_seq ..)

theorem targets_prog (p : Stage i m b) (g : Gate l) :
    (p.narrow r.low).arena.program g = (r.cue x g).targets p.act.arm p.low.arm :=
  prog_ext _ _ (fun _ => rfl) (WireSquare.arm_seq ..)

variable {ι : Type}

abbrev strip (s : Sign i l ι) (g : Gate l) (p : Option ι → Path i g.U g.V s.Y s.Y) :
    Strip i g.U g.V ι :=
  ⟨s.Y,p,i.map s.e,by rw [← i.map_seq,s.idem]⟩

omit [Abel N] [Measured N] [Abel I] [Measured I] [Abel L] [Measured L]
    [Abel B] [Measured B] in
theorem reads (s : Sign i l ι) (a : Arena i l B) (g : Gate l)
    {p : Option ι → Path i g.U g.V s.Y s.Y} (h : ∀ j, Compiles g (p j) (s.b j)) :
    (strip s g p).Reads (a.program g) (s.ink a) :=
  ⟨fun j => (h j a).symm, (a.active.cast_map s.e).symm⟩



variable [TensorMeasured N] [RankGenerationAPI]
  (sc : c.wire.Scales 1) (s : (Map.id R).Spec)
include sc s

theorem movement [CaptureAPI] [LengthComplete R.N] [AllLengths R.N]
    (att : Attains R.N) (spec : ReflectsHere s)
    (p : Stage c.wire m b) (al : c.Aligned p) :
    Movement p.act.emb ((p.change x).narrow r.low).arena (r.mid x) := by
  intro ι κ _ _ σ P adm X mass y holds ε hε
  obtain ⟨g,pos,h⟩ := Gate.exists_pos
    (eventually_all.mpr fun t => eventually_all.mpr fun j => Gate.compiles ((σ t).b j))
  choose ps hs using h
  let l := fun t => strip (σ t) g (ps t)
  have play : ∀ t, (l t).Plays ((r.cue x g).on p) P y := by
    intro t
    rw [← play_prog]
    exact (reads _ _ _ (hs t)).ok (holds t)
  have read : ∀ t, (l t).Reads (r.cue x g).prog ((σ t).ink (r.mid x)) := by
    intro t
    rw [← mid_prog]
    exact reads _ _ _ (hs t)
  obtain ⟨Y,z,m,h⟩ :=
    Cue.movement att adm mass al play s spec sc (r.fuel g pos) read ε hε
  exact ⟨Y,m,z,h⟩


theorem simulation [PortCriterion] [ModelAPI] [Serre.Available.{0}]
    [TensorMeasured I] [TensorMeasured B] [AllLengths B]
    (S : Scanner R) (ext : x.emb.External)
    (p : Stage i m b)
    (eq : observe c.emb.toAF (x.emb.toAF.seq R.nGen) =
      observe p.low.emb.toAF p.act.emb.toAF) :
    Simulation (r.mid x) (p.narrow r.low).arena := by
  intro ι κ _ _ σ y
  obtain ⟨g,pos,h⟩ := Gate.exists_pos
    (eventually_all.mpr fun t => eventually_all.mpr fun j => Gate.compiles ((σ t).word j))
  choose ps hs using h
  let d : κ → Dial i g.U g.V ι := fun t => ⟨_,ps t⟩
  have m {K : Ac} [Tensor K] (a : Arena i l K) (t) :
      (σ t).fmt a = (d t).fmt (a.program g) := by
    unfold Probe.fmt Dial.fmt
    congr 1
    exact funext fun j => (hs t j _).symm
  refine Cue.simulation (S := S) (a := p.act.arm) (b := p.low.arm) (q := r.cue x g)
    (d := d) (fun t => ?_) (fun t => ?_) s sc ?_ y
  · rw [← targets_prog]; exact m _ _
  · rw [← mid_prog]; exact m _ _
  · intro δ hδ
    obtain ⟨k,burn⟩ := r.fuel g pos δ hδ
    exact ⟨k,Kit.Burns.play (q := r.cue x g) (a := p.act.arm) (b := p.low.arm) ext x.scales p.act.scales p.low.scales eq burn⟩

end Ramp
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
