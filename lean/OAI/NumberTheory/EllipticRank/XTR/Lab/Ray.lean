module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

@[ext] structure Cut (E : Lab C) where
  val : ∀ w, (E.V w).Sub
  legal : Legal val

namespace Cut

instance : CoeFun E.Cut (fun _ => ∀ w, (E.V w).Sub) := ⟨val⟩
instance : Law E.Cut ((internalSpace Dyn.{0}).hom C.zoneSpace) := Law.pull val
instance : AllLegal E.Cut := ⟨fun x => x.legal⟩

@[legal] theorem legal_mk : Legal (mk (E := E)) := by
  legal_intro I x hx l _hl; exact hx
@[legal] theorem legal_val : Legal (val (E := E)) := by
  legal_intro I x hx; exact hx

@[labEval] theorem eval_mk (x l) (w) : mk (E := E) x l w = x w := rfl

theorem injective : Function.Injective (val (E := E)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : Min E.Cut := ⟨fun x y => ⟨fun w => x w ⊓ y w, by legal⟩⟩
instance : Max E.Cut := ⟨fun x y => ⟨fun w => x w ⊔ y w, by legal⟩⟩
instance : LE E.Cut := ⟨fun x y => x.val ≤ y.val⟩
instance : LT E.Cut := ⟨fun x y => x.val < y.val⟩
instance : Lattice E.Cut := injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def (x y : E.Cut) : x ≤ y ↔ ∀ w, x w ≤ y w := .rfl

@[simp, labEval] theorem sup_val (x y : E.Cut) (w) : (x ⊔ y) w = x w ⊔ y w := rfl
@[simp, labEval] theorem inf_val (x y : E.Cut) (w) : (x ⊓ y) w = x w ⊓ y w := rfl

@[legal] theorem legal_sup : Legal (· ⊔ · : E.Cut → _ → _) := by legal
@[legal] theorem legal_inf : Legal (· ⊓ · : E.Cut → _ → _) := by legal

end Cut

/-- Random flag. -/
@[ext] structure Ray (E : Lab C) where
  val : ∀ w, (E.V w).Flag
  legal : Legal val

namespace Ray

instance : CoeFun E.Ray (fun _ => ∀ w, (E.V w).Flag) := ⟨val⟩
instance : Law E.Ray ((internalSpace Dyn.{0}).hom (Flag.space C)) := Law.pull val
instance : AllLegal E.Ray := ⟨fun x => x.legal⟩

@[legal] theorem legal_mk : Legal (mk (E := E)) := by
  legal_intro I x hx l _hl; exact hx
@[legal] theorem legal_val : Legal (val (E := E)) := by
  legal_intro I x hx; exact hx

@[labEval] theorem eval_mk (x l) (w) : mk (E := E) x l w = x w := rfl

theorem injective : Function.Injective (val (E := E)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : Min E.Ray := ⟨fun x y => ⟨fun w => x w ⊓ y w, by legal⟩⟩
instance : Max E.Ray := ⟨fun x y => ⟨fun w => x w ⊔ y w, by legal⟩⟩
instance : LE E.Ray := ⟨fun x y => x.val ≤ y.val⟩
instance : LT E.Ray := ⟨fun x y => x.val < y.val⟩
instance : Lattice E.Ray := injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def (x y : E.Ray) : x ≤ y ↔ ∀ w, x w ≤ y w := .rfl

@[simp, labEval] theorem sup_val (x y : E.Ray) (w) : (x ⊔ y) w = x w ⊔ y w := rfl
@[simp, labEval] theorem inf_val (x y : E.Ray) (w) : (x ⊓ y) w = x w ⊓ y w := rfl

@[legal] theorem legal_sup : Legal (· ⊔ · : E.Ray → _ → _) := by legal
@[legal] theorem legal_inf : Legal (· ⊓ · : E.Ray → _ → _) := by legal

end Ray

namespace Cut

instance : BoundedOrder E.Cut where
  bot := ⟨fun _ => ⊥, by legal⟩
  top := ⟨fun _ => ⊤, by legal⟩
  bot_le _ _ := bot_le
  le_top _ _ := le_top

@[simp, labEval] theorem bot_val (w) : (⊥ : E.Cut) w = ⊥ := rfl
@[simp, labEval] theorem top_val (w) : (⊤ : E.Cut) w = ⊤ := rfl

instance : IsModularLattice E.Cut where
  sup_inf_le_assoc_of_le := by intros x y z h w; exact sup_inf_le_assoc_of_le _ (h w)

def bit (x : E.Cut) : E.Ray := ⟨fun w => (x w).flag, by legal⟩
@[legal] theorem legal_bit : Legal (bit (E := E)) := by unfold bit; legal
@[labEval] theorem bit_val (x : E.Cut) (w) : x.bit w = (x w).flag := rfl

end Cut

/-- For monotone rescoring (`bend`). -/
structure Curve (G : Scale) where
  run : ℝˢ → ℝˢ
  mono : Monotone run
  mod : ∀ ⦃x⦄, G.Mod x → G.Mod (run x)
  legal : Legal run

namespace Curve

instance : CoeFun (Curve G) (fun _ => ℝˢ → ℝˢ) := ⟨run⟩
instance : Law (Curve G) ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) := Law.pull run
instance : AllLegal (Curve G) := ⟨fun f => f.legal⟩
@[legal] theorem legal_run : Legal (@run G) := by legal_intro I x hx; exact hx
@[legal] theorem legal_mk : Legal (@mk G) := by
  legal_intro I x hx m _m n _n l _l; exact hx
end Curve

def const (E : Lab C) (a : ℝˢ) (m : G.Mod a := by score_mod) : E.Ray := ⟨fun w => (E.V w).const a m, by legal⟩
@[legal] theorem legal_const : Legal (@const G κ C E) := by unfold const; legal
@[labEval] theorem const_val (E : Lab C) (a : ℝˢ) (m : G.Mod a) (w) : const E a m w = (E.V w).const a m := rfl

namespace Ray

instance : Zero E.Ray := ⟨⟨fun _ => 0, by legal⟩⟩
instance : Add E.Ray := ⟨fun X Y => ⟨fun w => X w + Y w, by legal⟩⟩
@[legal] theorem legal_add : Legal (· + · : E.Ray → _ → _) := by legal
@[labEval] theorem zero_val (w) : (0 : E.Ray) w = 0 := rfl
@[labEval] theorem add_val (X Y : E.Ray) (w) : (X + Y) w = X w + Y w := rfl

def cut (X : E.Ray) (t : ℝˢ) : E.Cut := ⟨fun w => (X w).cut t, by legal⟩
@[legal] theorem legal_cut : Legal (@cut G κ C E) := by unfold cut; legal
@[labEval] theorem cut_val (X : E.Ray) (t : ℝˢ) (w) : cut X t w = (X w).cut t := rfl

def bend (X : E.Ray) (f : Curve G) : E.Ray := ⟨fun w => (X w).rescore f f.mono f.mod f.legal, by legal⟩
@[legal] theorem legal_bend : Legal (@bend G κ C E) := by unfold bend; legal
@[labEval] theorem bend_val (X : E.Ray) (f : Curve G) (w) : bend X f w = (X w).rescore f f.mono f.mod f.legal := rfl

/-- Multiply scores by a (clipped to nonnegative). -/
def scale (X : E.Ray) (a : ℝˢ) (m : G.Mod a := by score_mod) : E.Ray := ⟨fun w => (X w).scale a m, by legal⟩
@[legal] theorem legal_scale : Legal (@scale G κ C E) := by unfold scale; legal
@[labEval] theorem scale_val (X : E.Ray) (a : ℝˢ) (m : G.Mod a) (w) : scale X a m w = (X w).scale a m := rfl

def shift (X : E.Ray) (a : ℝˢ) (m : G.Mod a := by score_mod) : E.Ray := ⟨fun w => (X w).shift a m, by legal⟩
@[legal] theorem legal_shift : Legal (@shift G κ C E) := by unfold shift; legal
@[labEval] theorem shift_val (X : E.Ray) (a : ℝˢ) (m : G.Mod a) (w) : shift X a m w = (X w).shift a m := rfl

def d2 (X Y : E.Ray) := E.mean (fun w => (X w).d (Y w) ^ 2)
@[legal] theorem legal_d2 : Legal (@d2 G κ C E) := by unfold d2; legal
@[xderive] theorem stat_d2 (X Y : E.Ray) :
    E.Stat (d2 X Y) (fun w => (X w).d (Y w) ^ 2) :=
  E.stat_mean _

def pair (X Y : E.Ray) := E.mean (fun w => (X w).pair (Y w))
@[legal] theorem legal_pair : Legal (@pair G κ C E) := by unfold pair; legal
@[xderive] theorem stat_pair (X Y : E.Ray) :
    E.Stat (pair X Y) (fun w => (X w).pair (Y w)) :=
  E.stat_mean _

def over (X Y : E.Ray) := E.mean (fun w => (X w).over (Y w))
@[legal] theorem legal_over : Legal (@over G κ C E) := by unfold over; legal
@[xderive] theorem stat_over (X Y : E.Ray) :
    E.Stat (over X Y) (fun w => (X w).over (Y w)) :=
  E.stat_mean _

def tr (X : E.Ray) := E.mean (fun w => (X w).tr)
@[legal] theorem legal_tr : Legal (@tr G κ C E) := by unfold tr; legal
@[xderive] theorem stat_tr (X : E.Ray) :
    E.Stat (tr X) (fun w => (X w).tr) :=
  E.stat_mean _

/-- Integrated square positive part of x−y+a, using pair law. -/
def tail2 (X Y : E.Ray) (a : G.R) := E.mean (fun w => (X w).tail (Y w) a ^ 2)
@[legal] theorem legal_tail2 : Legal (@tail2 G κ C E) := by unfold tail2; legal
@[xderive] theorem stat_tail2 (X Y : E.Ray) (a : G.R) :
    E.Stat (tail2 X Y a) (fun w => (X w).tail (Y w) a ^ 2) :=
  E.stat_mean _

def energy (X : E.Ray) := X.pair X
@[legal] theorem legal_energy : Legal (@energy G κ C E) := by unfold energy; legal
@[xderive] theorem stat_energy (X : E.Ray) :
    E.Stat X.energy (fun w => (X w).pair (X w)) := stat_pair X X
end Ray

namespace Cut

def dim (x : E.Cut) := E.mean (fun w => (x w).dim)
@[legal] theorem legal_dim : Legal (@dim G κ C E) := by unfold dim; legal
@[xderive] theorem stat_dim (x : E.Cut) :
    E.Stat (dim x) (fun w => (x w).dim) :=
  E.stat_mean _

def leak (x y : E.Cut) := E.mean (fun w => (x w).leak (y w))
@[legal] theorem legal_leak : Legal (@leak G κ C E) := by unfold leak; legal
@[xderive] theorem stat_leak (x y : E.Cut) :
    E.Stat (leak x y) (fun w => (x w).leak (y w)) :=
  E.stat_mean _

end Cut

example (X : E.Ray) : 0 ≤ X.energy := by
  pilot E; intro w
  stage (X w) (X w); intro x; intros; exact mul_self_nonneg x

@[xderive] theorem Cut.pilot_eq (x y : E.Cut) :
    E.Goal (x = y) (fun w => x w = y w) := fun h => Cut.ext (funext h)

@[xderive] theorem Cut.pilot_le (x y : E.Cut) :
    E.Goal (x ≤ y) (fun w => x w ≤ y w) := fun h => h

@[xderive] theorem Ray.pilot_eq (x y : E.Ray) :
    E.Goal (x = y) (fun w => x w = y w) := fun h => Ray.ext (funext h)

@[xderive] theorem Ray.pilot_le (x y : E.Ray) :
    E.Goal (x ≤ y) (fun w => x w ≤ y w) := fun h => h

end OAI.NumberTheory.RankCircuits.XTR.Lab
