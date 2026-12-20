module
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
public import OAI.NumberTheory.BSD.C10.DSL.Residual
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Wire.Unit

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR ShaFiniteness Stage Transport
open scoped ShaFiniteness.Stage.Transport.External

section
open ShaFiniteness.Stage.Obj

variable {N : Stage} [N.Tensor] {X Y Z : N.Obj}

private theorem passR_unit (f : X ⟶ₒ Y ⊗ₒ Z) :
    Y.id ⊗ₕ Z.unitLeft.hom ∘ₒ f.passR N.unit = f ∘ₒ X.unitRight.hom := by
  rw [Hom.passR, ← Hom.assoc, ← Hom.tens_comp, Hom.id_comp, unitLeft_braid,
    ← Hom.assoc, ← unitRight_tens, unitRight_nat]

end

namespace Formula
variable {C D C' D' : Cfg} {p : Pack palette}

/-- Exit image of the whole section. -/
def exitRange (e : Engine) (f : Face C D p) (x : Exit p) : Formula e C (e.out x) :=
  (exitMap f x (⊤ : Formula e D e.P.unit)).map (External.unitLeft _).hom

theorem eval_exitRange (e : Engine) [FormulaLaws] [e.Coherent]
    {f : Face C D p} {f' : Face C' D' p} {i j} (s : f.Sq f' i j) (x : Exit p) :
    (exitRange e f x).eval i = (e.exit f' x).range := by
  rw [exitRange, eval_map, eval_exitMap s, eval_top]
  ext k : 1
  simp only [extproj, Engine.exitRFin]
  rw [← Obj.Hom.comp_map, passR_unit, Obj.Hom.comp_map]
  simp

end Formula

namespace Engine
open ShaFiniteness.Stage.Obj

variable {A B C D : Cfg} {p q : Pack palette} (e : Engine)

private theorem comap_pull_bot (g : Face A C q) (y : Exit q) (E : e.L.Obj) :
    e.pull g y (E := E) ⊥ = ((e.exit g y).lim ⊗ₕ E.id).ker := by
  simp [pull, Cut.incR, exitRLim, Hom.passR, Hom.ker_comp]

variable [e.Coherent]

/-- Conditioning an ordinary full-exit image by requiring zero through
another exit: read the latter kernel upstairs. -/
theorem len_range_inf_pull_bot {f : Face A B p} {f' : Face C D p}
    {g : Face A C q} {g' : Face B D q} (s : f.Square f' g g') (y : Exit q) :
    len ((e.exit f' (.full e.a p)).lim.range ⊓ e.pull g y ⊥) =
      len (e.exit g' y).lim.ker := by
  let x := Exit.full e.a p
  have h := congrArg (fun z => z.lim.ker) (exit_square (e := e) s x y)
  dsimp only [extproj] at h
  have hi : Function.Injective ((e.exit f x).lim ⊗ₕ (e.out y).lim.id) :=
    Hom.tens_injective (full_lim_inj f) Function.injective_id
  rw [Hom.ker_comp, Hom.ker_eq_bot.mpr hi, Hom.comap_bot, Hom.ker_comp] at h
  simp only [Iso.ker_hom, Hom.comap_bot, Hom.ker_comp] at h
  rw [comap_pull_bot, ← Hom.map_comap, h, Hom.len_map_of_injective]
  exact full_lim_inj f'

end Engine

namespace Pair.Attach
variable (g : OrdGroup) {C D : Cfg}

@[implicit_reducible] def list : Listd OrdGroup := ⟨.unit, fun _ => g⟩

@[implicit_reducible] def pack : Pack palette := .ofOrd _ (list g)

def vert : g.I ≃ (pack g).Vert where
  toFun v := ⟨(), v⟩
  invFun v := v.2

theorem bg : (pack g).bg.sub (vert g) = g.bg :=
  C09.Edges.ext fun _ _ => (pack g).bg_same () _ _

@[implicit_reducible] def add (C : Cfg) (i : g.supp ↪ C.A) : Cfg :=
  C.addOrd (list g) fun _ => i

@[implicit_reducible] def via (i : g.supp ↪ C.A) :
    Face C (add g C i) (pack g) :=
  C.addOrdFace _ _

variable (e : Engine)

abbrev full := Exit.full e.a (pack g)

def out : e.P.External := e.out (full g e)

def image (C : Cfg) (i : g.supp ↪ C.A) : Formula e C (out g e) :=
  Formula.exitRange e (via g i) (full g e)

def gate (C : Cfg) (i : g.supp ↪ C.A) :
    e.sec (add g C i) ⟶ₓ e.sec C ⊗ₓ out g e :=
  e.exit (via g i) (full g e)

theorem eval [FormulaLaws] [e.Coherent] (i : g.supp ↪ C.A) (u : C.Hom D) :
    (image g e C i).eval u = (gate g e D (i.trans u.anc)).range :=
  Formula.eval_exitRange e (u.addOrd_sq (list g) (fun _ => i)) _


open scoped Quaternion Matrix

def ask : Matrix g.supp g.I ℍ := .of fun s v => (g.query s v).q

theorem queries (i : g.supp ↪ C.A) :
    (via g i).queries.submatrix id (Sum.inl ∘ vert g) = qpush i * ask g := by
  let d := (via g i).restCfg
  have di : d.ordEmb () = i :=
    congrFun (C.addOrdFace_ordRest (list g) (fun _ => i)) ()
  rw [Face.queries_eq]
  ext a v : 1
  change d.Q a ⟨(),v⟩ = _
  by_cases h : a ∈ Set.range i
  · obtain ⟨k,rfl⟩ := h
    rw [qpush_mul_apply i.injective, ← di]
    exact d.Q_in () v k
  · rw [qpush_mul_apply_of_notMem h]
    apply d.Q_out
    rwa [di]

theorem out_pos [e.Coherent] : 0 < (out g e).lim.vol :=
  (Exit.full_weight_pos e.N.pos _).trans_eq
    (Engine.out_lim_vol (Exit.full_fits e.a _)).symm

theorem gate_inj [e.Coherent] (i : g.supp ↪ C.A) :
    Function.Injective (gate g e C i).lim :=
  Engine.full_lim_inj _

theorem len_eval [e.Coherent] [FormulaLaws] (i : g.supp ↪ C.A) (u : C.Hom D) :
    len ((image g e C i).eval u).lim = (e.sec (add g D (i.trans u.anc))).lim.vol := by
  rw [eval]
  simp only [extproj]
  rw [← Obj.Hom.map_top, Obj.Hom.len_map_of_injective (gate_inj ..), Obj.len_top]

end Pair.Attach

end OAI.NumberTheory.BSD.C10
