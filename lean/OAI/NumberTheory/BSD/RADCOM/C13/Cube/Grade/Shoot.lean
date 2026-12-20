module
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Pad
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Display
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Seeds
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Lift
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-!
# Transport prefixes from seed to the core
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

open Sheet

namespace Scene
namespace Pad

variable {s : Scene} (p : s.Pad) {u : HMat ℕ}

abbrev rf' := s.s.phase p.y

abbrev start := s.D.η.ob (p.rf'.fam.S s.B s.B.mass)
abbrev mark (f : Profile s.G) := p.rf'.slotKer s.B s.B.mass f

theorem pushed : p.rf' = p.rf.push s.i := s.axis.phase p.y_dp
theorem start_eq : p.start = s.i.g.ob (s.W.η.ob (p.rf.fam.S s.B s.B.mass)) := by
  rw [start, p.pushed, ← s.i.eta_ob]
  rfl

theorem valid : p.rf'.Valid := (s.axis.finalStage.ready p.y_dp).toValid

abbrev bead (f : Profile s.G) (u : HMat ℕ) :=
  p.mark f * s.o.J.gen.full u * (s.D.η.ob p.z).full

theorem obj (hu : u.Width {va}) :
    s.A.gen.obj (u+p.b) = p.start * s.o.J.gen.obj u * s.D.η.ob p.z := by
  have h := (s.axis.renewal.valid.event hu).protect p.ready
  change s.D.η.ob (p.A.obj u) = _
  rw [p.eqOn.obj (p.famA.mem hu), Pen.tensR_obj, yy, Pen.slice_obj, add_comm u,
    s.axis.vertical.grid _ _ p.y_dp hu, s.D.η.ob_mulT, p.start_eq, h.obj]
  rfl

theorem g (hu : u.Width {va}) :
    s.g (u+p.b) = p.start.id * (s.o.J.gen.obj u).swap (s.D.η.ob p.z) :=
  s.relay.diag p.ha p.hw hu

theorem memA (hu : u.Width {va}) : u+p.b ∈ s.A.dom :=
  (p.famA.mem hu).2

variable [PhaseRF.KernelTheory]

theorem le (f : Profile s.G) : p.mark f ≤ p.start.full :=
  (p.valid.k.host_slotKer ..).le

omit [EvalTheory] [PhaseRF.KernelTheory] in
private theorem braid {C : Sheet} [C.Tensor] [C.Rectangle]
    {X Y Z : C.Ob} {k l : C.Cut} (hk : k ≤ X.full)
    (hl : l ≤ (X * Y * Z).full)
    (h : (X.id * Y.swap Z).map l = k * Z.full * Y.full) :
    l = k * Y.full * Z.full := by
  rw [mul_assoc] at hl h ⊢
  have im : (X.id * Y.swap Z).Iso := by wt
  have src : (X.id * Y.swap Z).src = X * (Y * Z) := by wt
  apply (im.mono.map_inj (src.symm ▸ hl) (by wt)).mp
  rwₒ [h, Arr.map_id_mul, Ob.map_swap_mul]

end Pad

variable (s : Scene)

/-- Prefix transported to the core. -/
structure Shoot (f : Profile s.G) (X : HMat ℕ → s.D.G.Cut) : Prop where
  test : s.Test f
  flat : s.A.gen.FlatCut X
  diag (p : s.Pad) {u : HMat ℕ} : u.Width {va} → X (u+p.b) = p.bead f u

variable {s} {f : Profile s.G} {X : HMat ℕ → s.D.G.Cut}

theorem Seed.shoot [PhaseRF.KernelTheory] (h : s.Seed f X) (hf : s.Test f) :
    ∃ l, s.fromP l X ∧ s.Shoot f l := by
  obtain ⟨l,hl,hl'⟩ := s.relay.lift h.flat
  refine ⟨l,hl',hf,hl,?_⟩
  intro p u hu
  have h1 := hl' p.ha p.hw hu
  dsimp only at h1
  rw [p.g hu, h.diag p.ha p.hw] at h1
  apply Pad.braid (p.le f) _ h1
  rw [← p.obj hu]
  exact hl.le (p.memA hu)

namespace Shoot
variable [PhaseRF.PushThm]
variable (h : s.Shoot f X) (p : s.Pad)

include h

theorem display :
    p.A.Display (fun u => X (u+p.b)) (p.zL f) := by
  suffices d : p.A.Display (fun u => X (u+p.b)) ((p.L f).tensR p.z) from
    d.iso ((p.L f).tens_isoOn p.z _).symm rfl rfl
  have unary := p.unary h.test
  have dom : p.A.dom = (p.L f).dom := by rw [p.famA.dom, unary.dom_eq]; rfl
  obtain ⟨a,ha,he⟩ :=
    s.axis.vertical.profile p.y_dp (p.old h.test) h.test.le s.B.mass
  have ha₀ : p.yy.HomOn (p.L f) a p.A.dom := ha.mono fun u hu =>
    ⟨p.famYY.mem (p.famA.mem_iff.mp hu), dom.subset hu⟩
  refine ⟨unary.supp.symm, dom, _,
    (ha₀.tensR (show (Ob.id p.z) :ₒ p.z ⟶ p.z by wt)).of_eqOn p.eqOn (.refl ..), ?_⟩
  intro u hu
  have hu' := p.famA.mem_iff.mp hu
  obtain ⟨heu,hku⟩ := he hu'
  refine ⟨heu.mul_id _, ?_⟩
  rw [s.D.η.arr_mulT, s.D.η.arr_idT, (s.D.η.epi_arrT heu).ker_mul_id,
    hku, h.diag p hu', Pad.bead, Pad.mark, p.pushed, (p.ready.pushLaw s.i).slotKer]
  rfl

variable [Pen.Laws]

theorem regular : Flat s.A X := by
  obtain ⟨p⟩ := (inferInstance : Nonempty s.Pad)
  exact ⟨h.flat.reg_all s.panel.core.toDomain s.panel.core.bun
    (p.memA .zero) ((h.display p).reg p.famA.bun p.famA.zero_mem), h.flat⟩

theorem lift : ∃ X', s.lifts X X' := ⟨_, s.base.lift h.regular⟩

variable [Pen.FamilyService]

theorem displayLift {X'} (k : s.lifts X X') :
    p.F.Display (fun u => X' (u+p.b)) (p.zLR f) := by
  refine (h.display p).product p.famA (p.fam_zL h.test) s.famH p.famF
    (p.fam_zLR h.test) p.joint (p.joint_zLR h.test) ?_ ?_
  · exact k.both.flat.slice _ _
  · intro u v hu hv
    rw [add_right_comm u v]
    exact k.split hu.2 hv

end Shoot

theorem shoot_chain [PhaseRF.KernelTheory] [Pen.Laws]
    {ε} (u : Tiling s ε) {k} (h : ∀ i, s.Shoot (u.f i) (k i)) :
    Chain s.A k u.n := by
  obtain ⟨p⟩ := (inferInstance : Nonempty s.Pad)
  have m := p.memA .zero
  have ex := s.panel.core.ex.gen
  refine ⟨?_,?_,?_⟩
  · intro w hw
    apply ((h _).flat.le hw).antisymm
    refine ex.flatCut_full.le_all (h 0).flat.toLexCut ex.toDomain m ?_ _ hw
    rw [(h _).diag p .zero, u.initial, Pad.bead, Pad.mark, p.valid.k.slotKer_zero,
      Pen.full, p.obj .zero, Ob.full_mul, Ob.full_mul]
    exact le_rfl
  · intro w hw
    refine le_bot_iff.mp ((h _).flat.le_all ex.toSeparated.lexCut_bot ex.toDomain m ?_ _ hw)
    rw [(h _).diag p .zero, u.final, Pad.bead, Pad.mark, p.valid.k.slotKer_box]
    simp
  · intro i w hw
    refine (h _).flat.le_all (h _).flat.toLexCut ex.toDomain m ?_ _ hw
    rw [(h _).diag p .zero, (h _).diag p .zero]
    exact mul_le_mul' (mul_le_mul'
      (p.valid.k.slotKer_anti _ _ (u.mono (Nat.le_succ i))) le_rfl) le_rfl

end Scene
end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
