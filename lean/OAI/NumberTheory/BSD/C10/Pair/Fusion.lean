module
public import OAI.NumberTheory.BSD.C10.Pair.Permanent
public import OAI.NumberTheory.BSD.C10.Pair.Design
public import OAI.NumberTheory.BSD.C10.Pair.Attach
public import OAI.NumberTheory.BSD.C10.Outer.Grow
public import OAI.NumberTheory.BSD.MRP.ApproxDefs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open ShaFiniteness Stage Transport Attach
open scoped ShaFiniteness.Stage.Transport.External

abbrev two : Idx := .of Bool

def place : Bool ↪ (base.pow two).A := (Equiv.prodPUnit Bool).symm.toEmbedding

variable (e : Engine) (n : ℕ)

abbrev output := out (merged e.N n) e

/-- The merged top on the static pair. -/
def lump : Static e two (output e n) :=
  image (merged e.N n) e _ place

abbrev wing (b : Bool) := out (half e.N n b) e

abbrev wings := wing e n false ⊗ₓ wing e n true

/-- Unscaled one-site top. -/
def tip (b : Bool) : Formula e base.cfg (wing e n b) :=
  image (half e.N n b) e _ (.refl _)

def tip2 (b : Bool) : Static e two (wing e n b) :=
  (tip e n b).tr (base.cfg.single two b)

/-- Unscaled pair with edge. -/
def twins (edge : (wings e n).Cut) : Static e two (wings e n) :=
  (tip2 e n false).grow (.left ..) ⊓ (tip2 e n true).grow (.right ..) ⊓ Formula.const e _ edge

/-- Fusion datum. -/
structure Fusion where
  slot : (output e n).Slot (wings e n)
  edge : (wings e n).Cut
  approx : MRP.Approximable
    (fun _ : Unit => (wing e n false).lim) (fun _ : Unit => (wing e n true).lim)
    (fun _ _ => edge.lim)
  fused : ∃ m : (base.pow two).Model (static two),
    ((twins e n edge).eval m.view.hom).lim =
      (((lump e n).grow slot).eval m.view.hom).lim

/-- Fusibility demanded to build the pair seed. -/
def Fusible := ∀ n, Nonempty (Fusion e n)

/-- Common external output at every site. -/
def loom := wings e n ⊗ₓ e.weight ((wings e n).lim.vol⁻¹)

theorem loom_vol [e.Coherent] : (loom e n).lim.vol = 1 := by
  have h : 0 < (wings e n).lim.vol := by
    rw [wings, External.tens_lim, TensorVol.vol_tens]
    exact mul_pos (out_pos ..) (out_pos ..)
  rw [loom, External.tens_lim, TensorVol.vol_tens,
    e.weight_lim_vol_of_nonneg (inv_nonneg.mpr h.le), mul_inv_cancel₀ h.ne']

def peg (b : Bool) : (wing e n b).Slot (loom e n) :=
  (External.Slot.left ..).comp
    (match b with
     | false => .left ..
     | true => .right ..)

def pegs : (wings e n).Slot (loom e n ⊗ₓ loom e n) :=
  (peg e n false).tens (peg e n true)

variable {e n}

namespace Fusion

variable (f : Fusion e n)

def weave := (twins e n f.edge).grow (pegs e n)

def slot2 := (pegs e n).comp f.slot

/-- Seed scaled to volume-one site outputs. `q` will be the score. -/
@[implicit_reducible] def seed (N : Noise) {η : ℝ} (h : 0 < η)
    (q : QHerm Bool) : PairSeed e where
  noise := N
  root := root N
  base := base
  emb := emb
  η := η
  ηpos := h
  S := loom e n
  left := (tip e n false).grow (peg e n false)
  right := (tip e n true).grow (peg e n true)
  edge := (pegs e n).cut f.edge
  q := q

variable [Slot.Core e.C]
open External.Slot

private theorem grow_const (c : Cfg) {E F : e.External} (p : E.Slot F) (u : E.Cut) :
    (Formula.const e c u).grow p = Formula.const e c (p.cut u) := by
  ext _ g : 1
  rw [Formula.eval_grow, Formula.eval_const, Formula.eval_const, tens_cut, cut_top]

theorem seed_pair (N : Noise) {η : ℝ} (h : 0 < η) (q : QHerm Bool) :
    (f.seed N h q).pair = f.weave := by
  unfold PairSeed.pair weave twins
  dsimp only [seed]
  rw [Formula.tr_grow, Formula.tr_grow, ← Formula.grow_left, ← Formula.grow_left,
    ← Formula.grow_iso, Formula.grow_inf, Formula.grow_inf, grow_const]
  simp only [← Formula.grow_comp, pegs, iso_braid_comp_left_assoc, tens_comp_left,
    tens_comp_right, tip2]
  rfl

variable [Slot.Core e.L]

theorem weave_fused :
    ∃ m : (base.pow two).Model (static two),
      (f.weave.eval m.view.hom).lim =
        (((lump e n).grow f.slot2).eval m.view.hom).lim := by
  obtain ⟨m,hm⟩ := f.fused
  refine ⟨m, ?_⟩
  rw [slot2, Formula.grow_comp, weave, Formula.lim_eval_grow, Formula.lim_eval_grow, hm]

end Fusion

variable [FormulaLaws] [e.Coherent]

theorem eval_lump {C : Cfg} (u : (base.pow two).cfg.Hom C) :
    (lump e n).eval u = (gate (merged e.N n) e C (place.trans u.anc)).range :=
  Attach.eval _ _ _ _

variable [Slot.Core e.C]

theorem bot_grow {I : Idx} {E F : e.External} (t : Static e I E)
    (p : E.Slot F) (η : ℝ) :
    bot (t.grow p) η = (bot t η).grow p := by
  unfold bot top
  rw [Formula.tr_grow, Formula.grow_inf]
  congr 1
  ext _ u : 1
  simp only [Formula.eval_kernel, Formula.eval_grow,
    External.Slot.tens_cut, External.Slot.cut_top, External.Slot.id_cut]

end OAI.NumberTheory.BSD.C10.Pair
