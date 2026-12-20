module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Cut

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open HX HX.Knobs

section
variable {G : Scale} {S : Sig G} {M : HX G S} {a b : S.Wire}

private theorem shear_zero (U : M.Zone a) (f : S.Arr a b) :
    (U.prod ⊥).image ((fst a b).pair (f.comp (fst a b) - snd a b)) =
      U.image ((Knobs.id _).pair f) := by
  ext; simp [hx_mem,Pin.exists_pair]

private theorem ker_proj (U : M.Zone a) (f : S.Arr a b) :
    ((U.image ((Knobs.id _).pair f)).ker (snd a b)).image (fst a b) = U.ker f := by
  ext; simp [hx_mem]
end

def reflect {g : Grid} {a b : Shape g} (f : a.Hom b) :
    (a.prod b).Iso (a.prod b) :=
  let r := (LinearMap.fst ..).prod (f.comp (LinearMap.fst ..) - LinearMap.snd ..)
  have inv (x) : r (r x) = x := Prod.ext rfl (sub_sub_cancel ..)
  { __ := r
    invFun := r
    left_inv := inv
    right_inv := inv }

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Batch

open HX

variable (x : Batch a) (f : z.sig.Arr a b)

/-- Graph batch via padding then wiring isomorphism (reflection). -/
@[internal] def chart : Batch (prod a b) :=
  ★[y := x.pair (pad b)](y.turn (reflect f))

@[legal] theorem legal_chart : Legal (@chart z) := by legal

@[simp] theorem depth_chart : (x.chart f).depth = x.depth := by
  have e : (x.chart f).depth = (x.pair (pad b)).depth := by standardize; rfl
  rw [e,depth_pair,depth_pad,max_eq_left x.depth_nn]

theorem Ready.chart {x : Batch a} (h : x.Ready) (f : z.sig.Arr a b) :
    (x.chart f).Ready :=
  (h.pair (pad_ready b)).project (by
    standardize; exact ⟨_,.of_reindex (Bundle.turnView ..).symm⟩)

variable (ω : Oracle.Eye) (v : Mode z)

theorem pane_chart (h : x.Ready) :
    (x.chart f).pane ω v (h.chart f) = (x.pane ω v h).image ((Knobs.id _).pair f) := by
  let g := (fst a b).pair (f.comp (fst a b) - snd a b)
  let y := x.pair (pad b)
  have hy : y.Ready := h.pair (pad_ready b)
  refine Eq.trans (Shows.eq ((shows ω v _ _).same ?_) ((y.shows ω v hy).image g)) ?_
  · std_named [s := y]
    refine ⟨Bundle.turnView _ _,fun _ => rfl, by simp [Kiln.glass,Mold.map]; exact .refl _,?_⟩
    exact fun u => funext fun j => ((reflect f).apply_symm_apply _).symm
  · unfold y; rw [pane_pair ω v h (pad_ready b), pane_pad]
    exact shear_zero ..

theorem sale_chart (h : x.Ready) :
    (x.chart f).sale ω (h.chart f) = (x.sale ω h).image ((Knobs.id _).pair f) :=
  pane_chart ..

/-- Split graph for kernel. -/
@[internal] def sortK := (x.chart f).low

/-- Split graph for image. -/
@[internal] def sortI := (x.chart f).high

@[legal] theorem legal_sortK : Legal (@sortK z) := by legal
@[legal] theorem legal_sortI : Legal (@sortI z) := by legal

@[simp] theorem depth_sortI : (x.sortI f).depth = x.depth + 1 := by simp [sortI]
@[simp] theorem depth_sortK : (x.sortK f).depth = x.depth + 1 := by simp [sortK]

theorem Ready.sortI {x : Batch a} (h : x.Ready) (f : z.sig.Arr a b) :
    (x.sortI f).Ready := (h.chart f).high

theorem Ready.sortK {x : Batch a} (h : x.Ready) (f : z.sig.Arr a b) :
    (x.sortK f).Ready := (h.chart f).low

theorem sale_sortI (h : x.Ready) :
    (x.sortI f).batch.sale ω (h.sortI f) = (x.sale ω h).image f := by
  unfold sortI
  rw [high_eq ω (h.chart f), x.sale_chart f ω h, ← Zone.image_comp]
  congr 1
  standardize; rfl

theorem sale_sortK (h : x.Ready) :
    (x.sortK f).batch.sale ω (h.sortK f) = (x.sale ω h).ker f := by
  rw [← ker_proj, ← x.sale_chart f ω h, ← low_eq, ← Zone.image_comp]
  rw [show (fst a b).comp (inl a b) = Knobs.id _ from by standardize; rfl,Zone.image_id]
  rfl

theorem zone_sortI (h : x.Ready) :
    (x.sortI f).batch.zone (h.sortI f) = (x.zone h).image f := sale_sortI ..

theorem zone_sortK (h : x.Ready) :
    (x.sortK f).batch.zone (h.sortK f) = (x.zone h).ker f := sale_sortK ..

/-- Compress. -/
@[internal] def press := x.sortI (Knobs.id _)

@[simp] theorem depth_press : x.press.depth = x.depth + 1 := depth_sortI ..

theorem Ready.press {x : Batch a} (h : x.Ready) : x.press.Ready := h.sortI _

theorem sale_press (h : x.Ready) : x.press.batch.sale ω h.press = x.sale ω h :=
  (sale_sortI ..).trans (Zone.image_id ..)

theorem zone_press (h : x.Ready) : x.press.batch.zone h.press = x.zone h :=
  sale_press ..
