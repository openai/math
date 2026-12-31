module

public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.Porthole.Relocation
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.Quiet
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.OfCategoryBasic

/-!
# A narrow porthole

Positive-width porthole, restricted to the single window. Length normalized to
make the wire unit have length one. Cylinders and storage action are identical
to those on the wide cloud (mixed-width category), via inclusion of the window.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u

namespace Depths

variable (C : Ac) [Abel C] [Depths C] (d : {x : ℝ // 0 < x})

/-- Alias of `Win` with length normalized. -/
def Aperture : Ac := Win C d

namespace Aperture

instance : Abel (Aperture C d) := inferInstanceAs (Abel (Win C d))
instance [QLinear C] : QLinear (Aperture C d) := inferInstanceAs (QLinear (Win C d))

variable {C d}

def incl : AF (Aperture C d) C := Win.incl (w := d)

variable (C d)

theorem exact : (incl (C := C) (d := d)).Exact := Win.incl_exact C _
theorem faithful : (incl (C := C) (d := d)).Faithful := Win.incl_faithful C _

variable [Measured C]

instance : Measured (Aperture C d) where
  len := {
    toFun X := len C (incl X) / d
    zero := by
      change len C 0 / d = 0
      rw [Length.zero, zero_div]
    nonneg X := div_nonneg ((len C).nonneg _) (le_of_lt d.property)
    add h := by rw [(len C).add (exact C d h), add_div]
  }
  faithful X h := by
    have hd : (0:ℝ) < d := d.property
    have h' : len C (incl X) = 0 := (div_eq_zero_iff.mp h).resolve_right hd.ne'
    exact len_faithful C (incl X) h'

variable {C d}

theorem len_eq (X : Aperture C d) : len _ X = len C (incl X) / d := rfl

theorem sb_eq {X : Aperture C d} (s : Sb X) :
    (len _).sb s = (len C).sb (incl.sub s) / d := by
  rw [← s.range_incl, (exact C d).sub_range]
  change (len _).rk s.incl = (len C).rk (incl.map s.incl) / d
  rw [Length.rk_monic _ s.incl_monic,
    Length.rk_monic _ ((exact C d) s.short).monic, len_eq]

end Aperture
end Depths

namespace Wires
open Depths

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
  (W : Wires N C) (d : {x : ℝ // 0 < x})

/-- Observation on integral arrows via the narrow window. -/
def iris : AF W.int (Aperture C d) := (Win.lift (w := d) (W.win d) (W.killed_eval d))

/-- The panel, typed in the category with length normalized. -/
def aperture : AF N (Aperture C d) := W.wire.seq (W.iris d)

theorem aperture_len (X : N) : len _ (W.aperture d X) = W.rank X := by
  have hd : 0 < (d:ℝ) := d.property
  rw [Aperture.len_eq]
  change len C (W.eval d X) / d = _
  rw [W.len_eval, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']

namespace Running

variable [Tensor N] [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
  {S : Store} (R : W.Running S) (d : {x : ℝ // 0 < x})

/-- Normalized window and its controlled identification with the wide one. -/
structure Ocular where
  narrow : Porthole (W.aperture d)
  w : narrow.W = 1
  ctrl : narrow.ten.Controller S
  widen : narrow.Emb (R.port (d := d) d.property)
  surj : widen.Surjective
  image {X} (a : Sb (W.aperture d X)) : widen.sb a = Aperture.incl.sub a
  run (m) {X} (a : Sb (W.aperture d X)) :
    widen.sb ((ctrl.run m).wireSb a) =
      ((R.controller d).run m).wireSb (widen.sb a)

theorem ocular_nonempty : Nonempty (R.Ocular d) := by
  let h : (W.aperture d).pp.Hom (W.eval d).pp :=
    (Aperture.exact C d).hom.pull (W.aperture d)
  have hi : h.Injective := fun _ => (Aperture.faithful C d).sub_injective
  have hs : h.Surjective := by
    intro X p
    obtain ⟨Y,f,rfl⟩ := W.X_range_surj (d := d) (X := X) p
    refine ⟨((W.iris d).map f).range, ?_⟩
    exact (Aperture.exact C d).sub_range _
  obtain ⟨p,hp,g,hg⟩ := (R.port (d := d) d.property).relocate h hi hs
    zero_lt_one (fun a => by rw [Aperture.sb_eq, div_one]; rfl)
  have gs : g.Surjective := show g.hom.Surjective from hg.symm ▸ hs
  obtain ⟨c,hc⟩ := g.exists_controller gs (R.controller d)
  exact ⟨⟨p,hp,c,g,gs,fun a => congrArg (fun t => t.wireSb a) hg,hc⟩⟩

def ocular := (R.ocular_nonempty d).some

namespace Ocular

variable {R d} (o : R.Ocular d)
  {X Y : N} (f : Mor (W.aperture d X) (W.aperture d Y))

theorem rank (X) : o.narrow.rank X = W.rank X := by
  rw [Porthole.rank, o.w, div_one, aperture_len]

theorem map : o.widen.map f = Aperture.incl.map f := by
  apply (W.eval d).graphSb_inj.mp
  erw [← o.widen.graph, o.image, AF.graphSb_eq_range, AF.graphSb_eq_range,
    (Aperture.exact C d).sub_range]
  rfl

theorem wr (Z : N) :
    Aperture.incl.map (o.narrow.active.wr f Z) =
      (R.activeAt d).wr (Aperture.incl.map f) Z := by
  rw [← o.map, o.widen.map_wr, o.map]
  exact R.tpp_wr _ _

theorem move (m : S.Move) :
    Aperture.incl.map (o.ctrl.stored.move m f) =
      (R.storedAt d).move m (Aperture.incl.map f) := by
  rw [← o.map, o.widen.map_move_of_sb _ (o.run m), o.map]
  exact R.controller_move m _

end Ocular
end Running
end Wires
end OAI.NumberTheory.Langlands
