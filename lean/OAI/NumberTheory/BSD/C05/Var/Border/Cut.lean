module
public import OAI.NumberTheory.BSD.C05.Var.Border.Setting
import OAI.NumberTheory.BSD.C05.Var.Basic
import OAI.NumberTheory.BSD.C05.Var.Scope

/-!
# Global cuts in a setting
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05.Setting

open Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
    {κ : Bool → Type} [∀ b, Fintype (κ b)] (S : Setting W κ)

/-- A cut on the carrier which is PP on some scope. -/
@[ext] structure Cut where
  val : S.carrier.Cut
  pp : ∃ s, PP s val

namespace Cut
variable {S}

open Filter

/-- The lot `s` supports the cut's PP specification. -/
abbrev Here (U : S.Cut) (s : S.Lot) : Prop := PP s.scope U.val

theorem Here.ge {U : S.Cut} {s t : S.Lot} (h : U.Here s) (hst : s ≤ t) :
    U.Here t := h.mono hst

theorem exists_here (U : S.Cut) : ∃ s, U.Here s := by
  obtain ⟨d, hd⟩ := U.pp
  obtain ⟨s, hs⟩ := S.toPlot.lot_exists d
  exact ⟨s, hd.mono hs⟩

theorem eventually_here (U : S.Cut) : ∀ᶠ s in atTop, U.Here s := by
  obtain ⟨s, hs⟩ := U.exists_here
  exact eventually_atTop.2 ⟨s, fun _ => hs.ge⟩

theorem exists_here_pair (U V : S.Cut) : ∃ s, U.Here s ∧ V.Here s :=
  (U.eventually_here.and V.eventually_here).exists

theorem exists_here_set {K : Set S.Cut} (h : K.Finite) : ∃ s, ∀ U ∈ K, U.Here s :=
  (h.eventually_all.mpr fun U _ => U.eventually_here).exists

theorem val_injective : Function.Injective (val (S := S)) := fun _ _ => Cut.ext

instance : Lattice S.Cut :=
  letI : PartialOrder S.Cut := .lift val val_injective
  letI : Max S.Cut := ⟨fun U V => ⟨U.val ⊔ V.val, by
    obtain ⟨s, hu, hv⟩ := U.exists_here_pair V
    exact ⟨_, hu.sup hv⟩⟩⟩
  letI : Min S.Cut := ⟨fun U V => ⟨U.val ⊓ V.val, by
    obtain ⟨s, hu, hv⟩ := U.exists_here_pair V
    exact ⟨_, hu.inf hv⟩⟩⟩
  Function.Injective.lattice val val_injective .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def {U V : S.Cut} : U ≤ V ↔ U.val ≤ V.val := .rfl

instance : BoundedOrder S.Cut where
  top := ⟨⊤, by exact ⟨_, .top S.carrier_good⟩⟩
  bot := ⟨⊥, by exact ⟨_, .bot S.carrier_good⟩⟩
  le_top _ := le_def.mpr le_top
  bot_le _ := le_def.mpr bot_le

@[simp] theorem val_top : (⊤ : S.Cut).val = ⊤ := rfl
@[simp] theorem val_bot : (⊥ : S.Cut).val = ⊥ := rfl
@[simp] theorem val_inf (U V : S.Cut) : (U ⊓ V).val = U.val ⊓ V.val := rfl
@[simp] theorem val_sup (U V : S.Cut) : (U ⊔ V).val = U.val ⊔ V.val := rfl

theorem top_here (s : S.Lot) : (⊤ : S.Cut).Here s :=
  (PP.top S.carrier_good).mono s.base_le

theorem bot_here (s : S.Lot) : (⊥ : S.Cut).Here s :=
  (PP.bot S.carrier_good).mono s.base_le

theorem Here.inf {U V : S.Cut} {s : S.Lot} (hu : U.Here s) (hv : V.Here s) :
    (U ⊓ V).Here s := PP.inf hu hv

theorem Here.sup {U V : S.Cut} {s : S.Lot} (hu : U.Here s) (hv : V.Here s) :
    (U ⊔ V).Here s := PP.sup hu hv

end Cut

/-- Forget global PP. -/
def forget : BoundedLatticeHom S.Cut S.carrier.Cut where
  toFun := Cut.val
  map_sup' := Cut.val_sup
  map_inf' := Cut.val_inf
  map_top' := rfl
  map_bot' := rfl

/-- Evaluation of cuts. -/
def eval (w : World) : BoundedLatticeHom S.Cut (S.carrier.obj w).Cut where
  toFun U := U.val w
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

theorem forget_apply (U : S.Cut) : S.forget U = U.val := rfl

theorem eval_apply (w) (U : S.Cut) : S.eval w U = U.val w := rfl

theorem stripe_pp (a : Set S.Lane) : PP S.base (S.stripe a) := by
  apply PP.pi
  intro i
  split
  · exact .top (S.bead_good i)
  · exact .bot (S.bead_good i)

/-- Piece of the global lattice corresponding to lanes. -/
def piece : BoundedLatticeHom (Set S.Lane) S.Cut where
  toFun a := ⟨S.stripe a, _, S.stripe_pp a⟩
  map_sup' _ _ := Cut.ext (S.stripe_union _ _)
  map_inf' _ _ := Cut.ext (S.stripe_inter _ _)
  map_top' := Cut.ext S.stripe_univ
  map_bot' := Cut.ext S.stripe_empty

theorem piece_val (a) : (S.piece a).val = S.stripe a := rfl

theorem piece_here (a) (s : S.Lot) : (S.piece a).Here s :=
  (S.stripe_pp a).mono s.base_le

end OAI.NumberTheory.BSD.C05.Setting
