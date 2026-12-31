module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Spectator
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Manifest for the hold

Shipping commutes with spectator wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold

open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable (s : Hold)
variable [QLinear s.A.op.C] [QLinear s.B.op.C]
variable (X Y : s.N)

abbrev src := s.A.op.armor.socket s.w
abbrev dst := s.B.op.armor.socket s.w

lemma load_wr (f : s.Line X Y) (Z : s.N) :
    s.load (X ⊗ₒ Z) (Y ⊗ₒ Z)
        (fun i => s.src.eye.active.wr (f i) (s.peek i Z)) =
      s.dst.eye.active.wr (s.load X Y f) Z :=
  congrArg Mor.op (s.U.bedge_wr _ _ Y.unop X.unop (fun i => (Cloud.long (f i)).unop) Z.unop)

omit [QLinear s.B.op.C] in
/-- The component wires have enough columns for any cut. -/
lemma line_range (p : s.Bag X) :
    ∃ f : s.Line X X, (fun i => (f i).range) = p := by
  have r := s.A.op.armor.rich s.w
  choose f hf using fun i => r.columns (p i) (p i).incl
  exact ⟨(fun i => f i ≫ₐ (p i).incl), funext fun i => (hf i).trans (Sb.range_incl _)⟩

lemma load_braid :
    s.load (X ⊗ₒ Y) (Y ⊗ₒ X)
        (fun i => s.src.eye.eval.map (tBraid (C := s.A.op.armor.B.N) (s.peek i X) (s.peek i Y)).hom) =
      s.dst.eye.eval.map (tBraid (C := s.B.op.armor.B.N) X Y).hom :=
  s.load_map _ _ (tBraid X Y).hom

lemma load_wl (Z : s.N) (f : s.Line X Y) :
    s.load (Z ⊗ₒ X) (Z ⊗ₒ Y)
        (fun i => s.src.eye.active.wl (s.peek i Z) (f i)) =
      s.dst.eye.active.wl Z (s.load X Y f) := by
  erw [Active.wl, ← load_wr]
  erw [tBraid_inv, ← load_braid, ← load_braid, ← load_seq, ← load_seq]
  refine congrArg _ (funext fun i => ?_)
  erw [Active.wl, tBraid_inv]
  rfl

lemma ship_rcyl (p : s.Bag X) (Z : s.N) :
    s.ship (X ⊗ₒ Z) (fun i => s.src.rcyl (s.peek i Z) (p i)) =
      s.dst.rcyl Z (s.ship X p) := by
  obtain ⟨f,rfl⟩ := s.line_range X p
  rw [ship_range]
  erw [s.dst.rcyl_range, ← load_wr, ← ship_range]
  exact congrArg _ (funext fun i => s.src.rcyl_range _ _)

lemma ship_lcyl (p : s.Bag X) (Z : s.N) :
    s.ship (Z ⊗ₒ X) (fun i => s.src.lcyl (s.peek i Z) (p i)) =
      s.dst.lcyl Z (s.ship X p) := by
  obtain ⟨f,rfl⟩ := s.line_range X p
  rw [ship_range]
  erw [s.dst.lcyl_range, ← load_wl, ← ship_range]
  exact congrArg _ (funext fun i => s.src.lcyl_range _ _)

lemma load_move (f : s.Line X Y) (m : ∀ i, (s.P i).S.Move) :
    s.load X Y (fun i => s.src.eye.store.move (m i) (f i)) =
      s.dst.eye.store.move (s.U.bmove s.P m) (s.load X Y f) :=
  congrArg Mor.op (s.U.bedge_move _ _ Y.unop X.unop (fun i => (Cloud.long (f i)).unop) m)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] in
private lemma run_range {B : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Bench} (e : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Socket B)
    {X Y : B.N} (f : Mor (e.eye.eval X) (e.eye.eval Y)) (m) :
    (e.ctrl.run m).wireSb f.range = (e.eye.store.move m f).range := by
  rw [← e.fit.move]
  have h : (e.ctrl.run m).wireSb (⊤ : Sb (e.eye.eval X)) = ⊤ :=
    (e.ctrl.run m).app_top
  rw [← Mor.push_top, (e.ctrl.run m).wireSb_push, h, Mor.push_top]
  rfl

lemma ship_move (p : s.Bag X) (m : ∀ i, (s.P i).S.Move) :
    s.ship X (fun i => (s.src.ctrl.run (m i)).wireSb (p i)) =
      (s.dst.ctrl.run (s.U.bmove s.P m)).wireSb (s.ship X p) := by
  obtain ⟨f,rfl⟩ := s.line_range X p
  rw [ship_range]
  erw [run_range, ← load_move, ← ship_range]
  exact congrArg _ (funext fun i => run_range s.src (f i) (m i))

open Filter

lemma supports_load (f : s.Line X Y) (r : ∀ i, (s.P i).S.Region)
    (h : ∀ᶠ i in s.U.f, s.src.eye.store.Supports (r i) (f i)) :
    s.dst.eye.store.Supports (s.U.cls r) (s.load X Y f) := by
  intro m n d
  obtain ⟨m,rfl⟩ := s.U.cls_surjective m
  obtain ⟨n,rfl⟩ := s.U.cls_surjective n
  erw [← load_move, ← load_move]
  exact s.load_eq_ae X Y
    ((h.and ((s.U.store_agree _ _ _ _).mp d)).mono fun _ hi => hi.1 hi.2)

lemma supports_ship (p : s.Bag X) (r : ∀ i, (s.P i).S.Region)
    (h : ∀ᶠ i in s.U.f, s.src.ctrl.Supports (r i) (p i)) :
    s.dst.ctrl.Supports (s.U.cls r) (s.ship X p) := by
  intro m n d
  obtain ⟨m,rfl⟩ := s.U.cls_surjective m
  obtain ⟨n,rfl⟩ := s.U.cls_surjective n
  refine (s.ship_move X p m).symm.trans (Eq.trans ?_ (s.ship_move X p n))
  exact s.ship_eq_ae X
    ((h.and ((s.U.store_agree _ _ _ _).mp d)).mono fun _ hi => hi.1 hi.2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold
