module

public import OAI.NumberTheory.BSD.C08.Replace.Gain
public import OAI.NumberTheory.BSD.C08.Replace.Juxtapose
public import OAI.NumberTheory.BSD.C04.RF.UI
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C07.Profile.Transfer
import OAI.NumberTheory.BSD.C08.Persist.Persistence

/-!
# Building the renewed restriction family

Apply the shared approximate-RF theorem; obtain comparisons;
now renew the masks along the comparisons.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}
variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}

namespace C08.Replace
open AC
variable (z : Scene R R' S T)

open Masks
variable [A.Ambient] [BagAPI]

variable {x : MObj R}

theorem Model.lift {c : ℝ} {C X} {P : Bundle.Pose C X}
    (M : Model x c P) (B : Box) (w : ℝ) :
    x.LiftPos B .full (w+c) (.refl _) P (M.frame.slot B w) where
  lo := ⟨x.base.bagGood_full B, M.code_lo, (Obj.Hom.id_map _).trans (M.slot_lo B w).symm⟩
  hi := ⟨x.base.bagGood_full B, M.code_hi, (Obj.Hom.id_map _).trans (M.slot_hi B w).symm⟩

variable [R.Rich] [InduceAPI] [SlotAPI] [SharpAPI]

private theorem Scene.approx (M : ∀ i, Model x (z.c i) (z.P i)) :
    BDiag.Approx u V (fun i => (M i).obj) x.x 1 where
  nonneg := zero_le_one
  full := x.full
  law i := (M i).law
  neutral i := (M i).neutral
  tape_rank w := by rw [one_mul]; exact z.run.tape_rank M w
  slot_rank B w := by rw [one_mul]; exact z.run.lift_rank fun i => (M i).lift B w
  slot_mass B w := by
    simpa only [zero_mul, add_zero, one_mul] using! z.run.lift_mass fun i => (M i).lift B w
  put := z.run.put_slot M
  depth i := (M i).deep
  split hn _ _ _ ha hb e :=
    z.run.split M hn (e ▸ le_add_of_nonneg_right hb) (e ▸ le_add_of_nonneg_left ha) e
  period p _ _ hs _ hh t := z.run.period M p hs hh t
  crossing i p _ _ _ h w := by
    rw [BDiag.CanCross, ← ((M i).cross p h).has.eval w]
    intro a ha
    rw [Obj.Hom.mem_ker, Obj.Hom.comp_apply, Obj.Hom.mem_ker.mp ha, map_zero]

variable [A'.Ambient] [T.IsLimit]

theorem Compare.nonempty [RFUI] [CoreAPI] (x : MObj R) : Nonempty (Compare z x) := by
  let M i := (Model.nonempty x (z.c i) (z.P i) (z.run.lo i) (z.run.hi i)).some
  have a := z.approx M
  let dl := T.droot (RFUI.approx_ui a)
  have juxt (B : Box) (w : ℝ) :=
    z.run.shadow.juxtaposed z.run.eventually_nonneg fun i => (M i).lift B w
  choose e he using fun B w => (juxt B w).realized z.K z.l.fiber (dl.slot B w).fiber
  exact ⟨{
    model := M
    y := _
    dl := dl
    full := RFUI.approx_transport a (fun p => (z.K.place p).bare) dl
    rho := tendsto_nhds_unique (dl.tape 1).tendsto_rank (z.run.tape_rank M 1)
    slot B w := ⟨⟨e B w⟩, (he B w).bireg (juxt B w)⟩
    juxt := juxt
    real := he
  }⟩

variable [StableAPI]

namespace Compare

variable {z} (d : Compare z x)

theorem gain : x.masks.Gain d.link 1 where
  mass B w := by
    have h := z.run.link_mass (fun i => (d.model i).lift B w) (d.dl.slot B w)
    simpa only [zero_mul, add_zero, one_mul] using! h
  stable h w := by rw [one_mul]; exact d.stable h w

variable [GenericAPI] [BarePlace.EvalGap]

theorem good : (x.masks.transfer d.link).Good R' := by
  obtain ⟨e,he,rfl⟩ := z.K.transfer
  have s := (PlaceEnv.EMap.compat_tensRight V' z.J).comp he
  rw [mul_one, z.rank] at s
  exact x.good.transfer d.link d.full.toPre z.props.scales (e := e) s d.gain

@[implicit_reducible] def obj : MObj R' where
  x := d.y
  masks := x.masks.transfer d.link
  good := d.good
  full := d.full

theorem respects {x' : MObj R} (d' : Compare z x')
    {f : x.x ⟶ᴰ x'.x} (hf : x.masks.Respects x'.masks f)
    {g : d.obj.x ⟶ᴰ d'.obj.x} (r : d.link.Rel d'.link f g) :
    d.obj.masks.Respects d'.obj.masks g := by
  let := z.props.scales.scaling
  exact hf.transfer r

theorem slotKer (B : Box) (w : ℝ) (P : Profile G) :
    (d.slot B w).fiber.cut (x.masks.slotKer B w P) = d.obj.masks.slotKer B w P := by
  let := z.props.scales.scaling
  exact x.masks.transfer_slotKer d.link B w P

variable [InterpolationAPI] [DiagTheory] [MasksKernel]
variable {B : Box} {k : SlotKey G} (h : x.masks.BagGood B k)
include h

theorem bagGood : d.obj.masks.BagGood B k :=
  (z.K.bag_across x d.obj d.rho h).1

theorem bag_rank (w : ℝ) :
    (d.obj.bag B k w).rank = (x.bag B k w).rank := by
  rw [(x.base.bagLaw h).rank_law, (d.obj.base.bagLaw (d.bagGood h)).rank_law]
  exact congrArg (· * _) d.rho

theorem bag_mass (w : ℝ) :
    (d.obj.bag B k w).mass = (x.bag B k w).mass :=
  (z.K.bag_across x d.obj d.rho h).2 w

end Compare
end C08.Replace
end OAI.NumberTheory.BSD
