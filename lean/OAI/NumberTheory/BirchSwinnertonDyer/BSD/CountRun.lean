module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Literal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ProCompletion.ProCompletionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Laurent objects on the literal model

Evaluation, and the Laurent subobjects corresponding to local
vector subspaces. In particular the Laurent jets for comparison
will be built from literal kernels of Taylor matrices.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open Subobject

namespace BSD.P3.Jets.Run

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {P : ProCompletion C} (R : Run P) {h : ℝ}

/-- Meet of cylinders. -/
@[expose]
def stack (A : ∀ d, Subobject (R.slot h d)) : Subobject (R.L h) :=
  ⨅ d, R.cyl (A d)

theorem stack_image (X : Subobject (R.L h)) :
    R.stack (fun d => R.image d X) = X :=
  R.iInf_cyl_image X

theorem le_stack (A) (X : Subobject (R.L h)) :
    X ≤ R.stack A ↔ ∀ d, R.image d X ≤ A d :=
  le_iInf_iff.trans (forall_congr' fun _ => R.image_le.symm)

theorem stack_mono : Monotone (R.stack (h := h)) :=
  fun _ _ le => iInf_mono fun _ => R.cyl_mono (le _)

/-- Compatible slot subobjects lift. -/
theorem image_stack [SubobjectComplete C]
    {A : ∀ d, Subobject (R.slot h d)}
    (hA : ∀ {d e} (hle : d ≤ e), (A e).push (R.short h hle) = A d)
    (d) : R.image d (R.stack A) = A d := by
  refine le_antisymm ((R.le_stack A _).mp le_rfl d) ?_
  have anti : Antitone (fun e => R.cyl (A e)) := by
    intro a b le
    rw [← R.image_le, ← R.image_short le, image_cyl, hA]
  rw [stack, R.image_iInf d anti.directed_ge]
  refine le_iInf fun e => ?_
  refine le_trans ?_ (R.image_mono d (anti (le_max_left e d)))
  rw [← R.image_short (le_max_right e d), image_cyl, hA]

end BSD.P3.Jets.Run

namespace BSD.P2.Count
open P3.Jets CountCat

/-- Pro-completion for Laurent objects. -/
def proCat (σ : Scale) : ProCompletion (CountCat σ) :=
  Classical.choice (ProCompletion.nonempty _)

namespace Coords

variable {σ : Scale} (c : Coords σ) (F : Level) (z : Place F)

@[expose, instance_reducible]
def run : Run (proCat σ) where
  slot := slot c F z
  weight := c.volume * z.localDegree
  weight_nonneg := mul_nonneg c.volume_nonneg (Nat.cast_nonneg _)
  len_slot _ _ := (len_slot ..).trans (mul_comm ..)
  move {h d h' d'} _ _ := slotComp c F z h d h' d'
  move_id _ _ := slotComp_refl
  move_move := slotComp_comp
  epi_move hl := slotComp_epi c F z ((sub_le_sub_iff_left _).mp hl)
  mono_move := slotComp_mono c F z

theorem run_slot (h d) : (c.run F z).slot h d = slot c F z h d := rfl

theorem run_weight : (c.run F z).weight = c.volume * z.localDegree := rfl

theorem run_move {h d h' d'} (hh : h ≤ h') (hl : h-d ≤ h'-d') :
    (c.run F z).move hh hl = slotComp c F z h d h' d' := rfl

/-- Laurent subobject from local subspaces. -/
def span (h : ℝ) (U : Spaces c z.Completion) : Subobject ((c.run F z).L h) :=
  (c.run F z).stack (fun d => slotSpan c F z h d U)

theorem image_span (h d U) : (c.run F z).image d (c.span F z h U) = slotSpan c F z h d U :=
  (c.run F z).image_stack (fun hd => slotSpan_shorten hd) d

variable {F z} {h h' : ℝ} {U V : Spaces c z.Completion}

open Filter in
theorem span_mono (he : ∀ᶠ n in σ.f, U n ≤ V n) : c.span F z h U ≤ c.span F z h V :=
  (c.run F z).stack_mono (fun _ => slotSpan_mono he)

theorem pull_span (hh : h ≤ h') :
    (c.span F z h' U).pull ((c.run F z).incl hh) = c.span F z h U := by
  refine (c.run F z).ext_image fun d => ?_
  have he : h-d = h'-(h'-h+d) := by ring
  rw [Run.image_pull_incl _ hh he, image_span, image_span]
  exact slotSpan_pull hh he

open Classical in
/-- Evaluation into a Laurent object. -/
def eval (F : Level) (p : Pole) (z : Place F) (h : ℝ) :
    (proCat σ).i.obj (room c F p) ⟶ (c.run F z).L h :=
  if H : p.Valid F ∧ p.down F z ≤ h then
    (c.run F z).lift (fun d => (proCat σ).i.map (evalSlot c F p z h d)) (fun le => by
      rw [← Functor.map_comp, Run.short, run_move,
        evalSlot_comp H.1 H.2 le_rfl (sub_le_sub_left le h)])
  else 0

variable {p q : Pole}

@[reassoc]
theorem eval_π (hp : p.Valid F) (hle : p.down F z ≤ h) (d) :
    c.eval F p z h ≫ (c.run F z).π h d = (proCat σ).i.map (evalSlot c F p z h d) := by
  rw [eval, _root_.dite_eq_left ⟨hp,hle⟩, Run.lift_π]

@[reassoc]
theorem eval_incl (hp : p.Valid F) (hle : p.down F z ≤ h) (hh : h ≤ h') :
    c.eval F p z h ≫ (c.run F z).incl hh = c.eval F p z h' := by
  apply Run.hom_ext; intro d
  rw [Category.assoc, Run.incl_π _ hh (sub_le_sub_right hh d),
    c.eval_π_assoc hp hle, ← Functor.map_comp, run_move,
    evalSlot_comp hp hle hh (sub_le_sub_right hh d), c.eval_π hp (hle.trans hh)]

@[reassoc]
theorem incl_eval (hp : p.Valid F) (hq : q.Valid F) (he : p ≤ q) (hle : q.down F z ≤ h) :
    (proCat σ).i.map (roomIncl c F p q) ≫ c.eval F q z h = c.eval F p z h := by
  have hpz : p.down F z ≤ h := le_trans (by gcongr) hle
  apply Run.hom_ext; intro d
  rw [Category.assoc, c.eval_π hq hle, c.eval_π hp hpz, ← Functor.map_comp]
  refine congrArg (proCat σ).i.map (room_ext hp fun I x hx => ?_)
  rw [app_comp, roomIncl_read hp hq he hx, evalSlot_read hq hle (hx.mono he),
    evalSlot_read hp hpz hx]

theorem mono_eval (hp : p.Valid F) (hle : p.down F z ≤ h) : Mono (c.eval F p z h) := by
  let t := p.width / F.mass z
  let d := t + h - p.down F z
  have : Mono (evalSlot c F p z h d) := by
    apply mono_evalSlot hp hle
    rw [← div_le_iff₀ (F.mass_pos z)]
    exact le_trans (by dsimp [d,t]; linarith) (le_posPart _)
  exact mono_of_mono_fac (c.eval_π hp hle d)

theorem eval_image (hp : p.Valid F) (hle : p.down F z ≤ h) (X : Subobject (room c F p)) (d) :
    (c.run F z).image d ((X.fmap _).push (c.eval F p z h)) = X.push (evalSlot c F p z h d) := by
  apply fmap_injective (proCat σ).i
  rw [Run.fmap_image, ← push_comp, c.eval_π hp hle, fmap_push]

theorem pull_eval_tail (hp : p.Valid F) (hle : p.down F z ≤ h) (d) :
    ((c.run F z).tail h d).pull (c.eval F p z h) =
      (kernelSubobject (evalSlot c F p z h d)).fmap (proCat σ).i := by
  rw [Run.tail, ← kernel_comp, c.eval_π hp hle, fmap_kernel]

end Coords
end BSD.P2.Count

end OAI.NumberTheory.BirchSwinnertonDyer
