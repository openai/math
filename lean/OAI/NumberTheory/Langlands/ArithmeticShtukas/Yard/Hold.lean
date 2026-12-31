module

public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.Cloud.Widen

/-!
# The cargo hold

Shipping into a brewed minus eye. Given wires (rank-bounded sequences)
we may ship arbitrary cuts and arrows on the components and arrive at cuts
and arrows on those wires. This happens in normalized apertures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open Depths LatticeModifications

structure Hold where
  I : Type
  U : UFrame I
  A : Cloud
  [central : A.Central]
  w : {x : ℝ // 0 < x}

attribute [instance] Hold.central

namespace Hold

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable (s : Hold)

abbrev P (_ : s.I) := s.A
abbrev B := s.U.brew s.P
abbrev N := s.B.N.op
abbrev G := s.A.op.W.aperture s.w
abbrev F := s.B.op.W.aperture s.w
abbrev peek (i) := (s.U.pass s.P i).op

variable (X Y : s.N)

abbrev Bag := ∀ i, Sb (s.G (s.peek i X))
abbrev Line := ∀ i, Mor (s.G (s.peek i X)) (s.G (s.peek i Y))

def ship (p : s.Bag X) : Sb (s.F X) :=
  (s.B.op.spread s.w X).symm
    (s.U.bsub s.P s.w X.unop (fun i => (s.A.op.spread s.w _ (p i)).unop)).op

def load (f : s.Line X Y) : Mor (s.F X) (s.F Y) :=
  (s.U.bedge s.P s.w s.w Y.unop X.unop (fun i => (Cloud.long (f i)).unop)).op

open Filter
open scoped Topology

section
omit [Wires.ExtensionKit]

lemma load_aid : s.load X X (fun _ => aid _) = aid _ :=
  congrArg Mor.op ((s.U.jar s.P).map_aid _)

lemma load_zero : s.load X Y (fun _ => 0) = 0 :=
  congrArg Mor.op ((s.U.jar s.P).map_zero _ _)

lemma load_add (f g : s.Line X Y) :
    s.load X Y (fun i => f i + g i) = s.load X Y f + s.load X Y g :=
  congrArg Mor.op (s.U.bedge_add ..)

lemma load_seq (Z) (f : s.Line X Y) (g : s.Line Y Z) :
    s.load X Z (fun i => f i ≫ₐ g i) = s.load X Y f ≫ₐ s.load Y Z g :=
  congrArg Mor.op (s.U.bedge_seq ..)

lemma load_map (f : Mor X Y) :
    s.load X Y (fun i => s.G.map ((s.peek i).map f)) = s.F.map f := rfl

lemma load_eq_ae {f g : s.Line X Y} (e : ∀ᶠ i in s.U.f, f i = g i) :
    s.load X Y f = s.load X Y g :=
  congrArg Mor.op (s.U.bedge_congr_ae _ _ _ _ _ (e.mono fun _ h => congrArg _ h))

end

lemma spread_ship (p : s.Bag X) :
    s.B.op.spread s.w X (s.ship X p) =
      (s.U.bsub s.P s.w X.unop (fun i => (s.A.op.spread s.w _ (p i)).unop)).op :=
  OrderIso.apply_symm_apply ..

lemma ship_top : s.ship X (fun _ => ⊤) = ⊤ := by
  apply (s.B.op.spread s.w X).injective
  erw [spread_ship, OrderIso.map_top, ← Sb.op_bot, ← s.U.bsub_bot ..]
  exact congrArg (fun f => (s.U.bsub s.P s.w X.unop f).op)
    (funext fun i => by erw [OrderIso.map_top, Sb.unop_top]; rfl)

lemma ship_sup (p q : s.Bag X) :
    s.ship X (fun i => p i ⊔ q i) = s.ship X p ⊔ s.ship X q := by
  apply (s.B.op.spread s.w X).injective
  erw [spread_ship, OrderIso.map_sup, spread_ship, spread_ship, ← Sb.op_inf, ← s.U.bsub_inf]
  exact congrArg (fun f => (s.U.bsub s.P s.w X.unop f).op)
    (funext fun i => by erw [OrderIso.map_sup, Sb.unop_sup]; rfl)

lemma ship_bot : s.ship X (fun _ => ⊥) = ⊥ := by
  apply (s.B.op.spread s.w X).injective
  erw [spread_ship, OrderIso.map_bot, ← Sb.op_top, ← s.U.bsub_top ..]
  exact congrArg (fun f => (s.U.bsub s.P s.w X.unop f).op)
    (funext fun i => by erw [OrderIso.map_bot, Sb.unop_bot]; rfl)

lemma ship_inf (p q : s.Bag X) :
    s.ship X (fun i => p i ⊓ q i) = s.ship X p ⊓ s.ship X q := by
  apply (s.B.op.spread s.w X).injective
  erw [spread_ship, OrderIso.map_inf, spread_ship, spread_ship, ← Sb.op_sup, ← s.U.bsub_sup]
  exact congrArg (fun f => (s.U.bsub s.P s.w X.unop f).op)
    (funext fun i => by erw [OrderIso.map_inf, Sb.unop_inf]; rfl)

lemma ship_le_ae {p q : s.Bag X} (h : ∀ᶠ i in s.U.f, p i ≤ q i) :
    s.ship X p ≤ s.ship X q :=
  (s.B.op.spread s.w X).symm.monotone (Sb.op_le_op.mpr
    (s.U.bsub_mono_ae _ _ _ (h.mono fun _ t => Sb.unop_le_unop.mpr
      ((s.A.op.spread s.w _).monotone t))))

lemma ship_eq_ae {p q : s.Bag X} (h : ∀ᶠ i in s.U.f, p i = q i) :
    s.ship X p = s.ship X q :=
  le_antisymm (s.ship_le_ae X (h.mono fun _ t => t.le)) (s.ship_le_ae X (h.mono fun _ t => t.ge))

lemma ship_push (f : s.Line X Y) (p : s.Bag X) :
    s.ship Y (fun i => (f i).push (p i)) = (s.load X Y f).push (s.ship X p) := by
  apply (s.B.op.spread s.w Y).injective
  erw [spread_ship, Cloud.spread_push, spread_ship]
  have eq : Cloud.long (s.load X Y f) =
      (s.U.bedge s.P s.w s.w Y.unop X.unop (fun i => (Cloud.long (f i)).unop)).op := rfl
  erw [eq, ← Sb.op_pull, ← s.U.bsub_pull]
  exact congrArg (fun q => (s.U.bsub s.P s.w Y.unop q).op)
    (funext fun i => by erw [Cloud.spread_push, Sb.unop_push]; rfl)

lemma ship_pull (f : s.Line X Y) (q : s.Bag Y) :
    s.ship X (fun i => (f i).pull (q i)) = (s.load X Y f).pull (s.ship Y q) := by
  apply (s.B.op.spread s.w X).injective
  erw [spread_ship, Cloud.spread_pull, spread_ship]
  have eq : Cloud.long (s.load X Y f) =
      (s.U.bedge s.P s.w s.w Y.unop X.unop (fun i => (Cloud.long (f i)).unop)).op := rfl
  erw [eq, ← Sb.op_push, ← s.U.bsub_push]
  exact congrArg (fun p => (s.U.bsub s.P s.w X.unop p).op)
    (funext fun i => by erw [Cloud.spread_pull, Sb.unop_pull]; rfl)

lemma ship_range (f : s.Line X Y) :
    s.ship Y (fun i => (f i).range) = (s.load X Y f).range := by
  simp only [← Mor.push_top, ship_push, ship_top]

lemma ship_ker (f : s.Line X Y) :
    s.ship X (fun i => (f i).ker) = (s.load X Y f).ker := by
  simp only [← Mor.pull_bot, ship_pull, ship_bot]

lemma rk_ship (p : s.Bag X) :
    Tendsto (fun i => rk (p i)) s.U.f (𝓝 (rk (s.ship X p))) := by
  erw [Cloud.aperture_rk, spread_ship, len_sb_op]
  let b : s.U.RawCut s.P s.w X.unop := fun i => (s.A.op.spread s.w _ (p i)).unop
  refine Tendsto.congr' (.of_forall fun i => ?_)
    (((s.U.brew_transfers s.P _).sub (s.U.bsub_len _ _ _ b)).div_const s.w.val)
  dsimp only
  erw [Cloud.aperture_rk, ← len_sb_op]
  dsimp only [b]
  erw [Sb.op_unop]
  rfl

end Hold

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
