module

public import OAI.NumberTheory.BSD.Central.Arith.Projects
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
public import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Local evaluations select sectors

On a splitting into monoidal sectors, each local evaluation factors
through exactly one sector (all its mass is there). Indeed if an
object supported on the sector has positive mass, any object with
zero component there has zero mass since their tensor product is zero.

Consequently specialization followed by projection to one sector has
the correct normalized lengths. We use this to supply specialization
on sectors, without requiring rational cuts dense.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.BarePlace

section
variable {A : AC} {v x : A.BarePlace} {X : A.C.Obj}

theorem Branch.sel_ker (h : v.Branch x) (hX : v.IsLocal X) :
    x.sel (x.sel X).ker.sub = 0 := by
  apply (Hom.cancel_left (x.sel X).ker.incl_injective).mp
  rw [h.sel_natural (hX.sub _) hX]
  rw [Hom.comp_zero]
  exact Hom.ext fun a => a.property

theorem Selector.proj_eq (h : x.Selector (0 : X ⟶ₒ X)) (t : ℝ) :
    x.proj t X = 0 := by
  simpa using (h.right (x.isLocal_red t X) (x.proj t X)).symm

end

variable {A : AC} [A.Tensor] {v x : A.BarePlace} {X Y : A.C.Obj}

theorem Selector.zero_tens [x.IsMonoidal] (h : x.Selector (0 : X ⟶ₒ X)) (hy : x.IsLocal Y) :
    Subsingleton (X ⊗ₒ Y) := by
  obtain ⟨t, ht⟩ := hy
  have hi := (ht.proj_tens X).1
  rw [h.proj_eq, Hom.zero_tens] at hi
  exact ⟨fun a b => hi rfl⟩

namespace Eval

/-- Positive mass on sector x. -/
def Selects (e : v.Eval) (x : A.BarePlace) : Prop :=
  ∃ X, x.IsLocal X ∧ 0 < e.slice.wt X

variable {e : v.Eval}

theorem Selects.of_each {y : A.BarePlace} (h : e.Selects x) (k : y.Each x) :
    e.Selects y :=
  ⟨_, k.isLocal h.choose_spec.1, h.choose_spec.2⟩

theorem wt_zero_of_not (hx : v.Each x) (hn : ¬ e.Selects x) (hX : x.IsLocal X) :
    e.slice.wt X = 0 :=
  le_antisymm (not_lt.mp (fun hp => hn ⟨_, hX, hp⟩)) (e.slice.wt_nonneg (hx.isLocal hX))

theorem selects_exists {ι : Type} [Fintype ι] {w : ι → A.BarePlace}
    (e : v.Eval) (h : v.Splits w) : ∃ i, e.Selects (w i) := by
  by_contra! hn
  have eq : e.slice.wt (v.R 1 A.unit) = 0 := by
    rw [e.slice.wt_iso (v.isLocal_R 1 A.unit) (h.iso 1 A.unit.obj),
      e.slice.wt_pi (fun i => (h.each i).isLocal ((w i).isLocal_R 1 A.unit))]
    exact Finset.sum_eq_zero fun i _ =>
      wt_zero_of_not (h.each i) (hn i) ((w i).isLocal_R 1 A.unit)
  simp at eq

variable [EvalGap] [v.IsMonoidal] [x.IsMonoidal]

namespace Selects

variable (h : e.Selects x) (hx : v.Branch x)
include h hx

theorem wt_zero (hX : v.IsLocal X) (hs : x.sel X = 0) : e.slice.wt X = 0 := by
  apply le_antisymm _ (e.slice.wt_nonneg hX)
  by_contra! hp
  obtain ⟨Y, hY, hpos⟩ := h
  have hs' := hx.selector hX
  rw [hs] at hs'
  exact e.not_subsingleton_tens hX (hx.each.isLocal hY) hp hpos (hs'.zero_tens hY)

theorem len_ker_sel (hX : v.IsLocal X) : e.slice.len (x.sel X).ker = 0 :=
  h.wt_zero hx (hX.sub _) (hx.sel_ker hX)

theorem len_piece (hX : v.IsLocal X) (U : X.Cut) :
    e.slice.len (x.piece U) = e.slice.len U := by
  rw [← hx.sel_map hX, e.slice.len_map hX, Slice.gap]
  exact sub_eq_self.mpr (le_antisymm
    ((e.slice.len_mono hX inf_le_right).trans (h.len_ker_sel hx hX).le)
    (e.slice.len_nonneg hX _))

theorem len_down {t : ℝ} (U : ((v.red t).obj X).Cut) :
    e.slice.len ((v.down x t X).map U) = e.slice.len U := by
  rw [← e.slice.len_map_of_injective (hx.each.isLocal (x.isLocal_red t X))
      _ (hx.into_injective t X), hx.into_map_down_map, h.len_piece hx (v.isLocal_red t X)]

theorem len_ker_down (t : ℝ) (X : A.C.Obj) :
    e.slice.len (v.down x t X).ker = 0 := by
  rw [← h.len_down hx]
  rw [show (v.down x t X).map (v.down x t X).ker = ⊥ from
    bot_unique (((v.down x t X).gc _ _).mpr (by rw [Hom.comap_bot])), e.slice.len_bot]

theorem wt_red (t : ℝ) (X : A.C.Obj) :
    e.slice.wt ((x.red t).obj X) = e.slice.wt ((v.red t).obj X) := by
  have p := h.len_down hx (⊤ : ((v.red t).obj X).Cut)
  rw [Hom.map_top, Hom.range_eq_top.mpr (hx.each.down_surjective _ _),
    e.slice.len_top (hx.each.isLocal (x.isLocal_red t X)), e.slice.len_top (v.isLocal_red t X)] at p
  exact p

theorem wt_sector_one : e.slice.wt (x.R 1 A.unit) = 1 := by
  rw [R, h.wt_red hx]
  simp

end Selects

theorem len_down (e : v.Eval) (hx : v.Branch x) {t : ℝ} (U : ((v.red t).obj X).Cut) :
    e.slice.len ((v.down x t X).map U) =
      e.slice.wt (x.R 1 A.unit) * e.slice.len U := by
  by_cases h : e.Selects x
  · rw [h.wt_sector_one hx, one_mul, h.len_down hx]
  · rw [wt_zero_of_not hx.each h (x.isLocal_R 1 A.unit), zero_mul]
    exact wt_zero_of_not hx.each h ((x.isLocal_red t X).sub _)

end Eval

namespace Each
variable [v.IsMonoidal] [x.IsMonoidal] (h : v.Each x)

theorem redLeft_down (h : v.Each x) (t : ℝ) (X Y : A.C.Obj) :
    (x.redLeft t X Y).hom ∘ₒ v.down x t (X ⊗ₒ Y) =
      v.down x t X ⊗ₕ Y.id ∘ₒ (v.redLeft t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redLeft_comp_proj, h.down_comp_proj,
    redLeft_comp_proj, Hom.tens_comp_tens, h.down_comp_proj]
  rfl

theorem down_cyl (h : v.Each x) (t : ℝ) (B D : A.Bundle) (U : (v.R t B).Cut) :
    (v.down x t (B.obj ⊗ₒ D.obj)).map (v.cyl t B D U) =
      x.cyl t B D ((v.down x t B.obj).map U) := by
  apply Function.LeftInverse.injective (Hom.comap_map_of_injective (x.redLeft t B.obj D.obj).injective)
  rw [redLeft_cyl, ← Hom.comp_map, h.redLeft_down, Hom.comp_map, redLeft_cyl,
    AddFun.cut_map, tensRight_map]

end Each

end OAI.NumberTheory.BSD.AC.BarePlace

namespace OAI.NumberTheory.BSD.AC.Place

open BarePlace MeasureTheory HeckeWeil.AR

variable {A : AC} [A.Tensor] {v : A.Place} {x : A.BarePlace} [x.IsMonoidal]
  [EvalGap]

theorem dlen_down_spec (hx : v.Branch x) (t : ℝ) (B : A.Bundle) (U : B.Cut) :
    A.dlen ((v.down x t B.obj).map (v.spec t B U)) =
      x.n * max t 0 * len U := by
  have w : v.ord.wt (x.R 1 A.unit) = x.n / v.n := by
    rw [ord_wt, R, degree_red _ _ A.unit.free]
    simp
  apply (div_left_inj' v.n_pos.ne').mp
  rw [← ord_len, ← integral_len]
  simp_rw [Eval.len_down _ hx, eval_len_spec]
  rw [integral_mul_const, integral_wt, w]
  ring

def sectorSpec (hx : v.Branch x) : x.Spec where
  mono := inferInstance
  spec t B U := (v.down x t B.obj).map (v.spec t B U)
  dlen := dlen_down_spec hx
  map_le t _ _ _ _ f h := by
    rw [← Hom.comp_map, ← hx.each.down_natural, Hom.comp_map]
    exact Hom.map_mono _ (v.map_spec_le t f h)
  shorter h B U := by
    rw [← Hom.comp_map, ← hx.each.down_shorter, Hom.comp_map, v.shorter_spec]
  cyl t B D U := by
    rw [v.spec_cyl]
    exact hx.each.down_cyl t B D _
  rect t B D U V := by
    rw [v.spec_rect, hx.down_inf]

def sector (hx : v.Branch x) : A.Place :=
  ⟨x, sectorSpec hx⟩

theorem projects_sector (hx : v.Branch x) : v.Projects (sector hx) :=
  ⟨hx.each, fun _ _ _ => rfl⟩

end OAI.NumberTheory.BSD.AC.Place
