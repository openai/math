module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate.StepGate
import OAI.NumberTheory.Langlands.AF.ScalesBasic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Medal (annual Prize)
-/

open scoped Ac
variable {Λ : Type} {A B : Ac.{0}} [Tensor A] [Tensor B]
  {Ω T : Store.{0}} {X : Stock A Ω} {Y : Stock B T}

structure Medal (Λ : Type) (g : Gate X Y) (μ : Ω.Move → T.Move) (core : Ω.Region) where
  κ : Type
  Z : Stock A ((Slots.store κ).tandem Ω)
  sound : Z.Sound
  add : X.Fuse Z
  pin : Z.Fuse (Y.pull g.j)
  perm : Equiv.Perm ℕ → Z.Fuse Z
  z : Λ → Shelf Z
  chain {a b} (f : X.arr a b) : pin.map (add.map f) = g.map f
  add_move (n m) {a b} (f : X.arr a b) :
    Z.stored.move (n,m) (add.map f) = add.map (X.stored.move m f)
  pin_move (m) (h : Ω.Agree core m 1) {a b} (f : Z.arr a b) :
    Y.stored.move (μ m) (pin.map f) = pin.map (Z.stored.move (1,m) f)
  perm_fix (σ) {a b} (f : X.arr a b) : (perm σ).map (add.map f) = add.map f
  perm_one {a b} (f : Z.arr a b) : (perm 1).map f = f
  perm_mul (σ τ) {a b} (f : Z.arr a b) :
    (perm (σ * τ)).map f = (perm σ).map ((perm τ).map f)
  perm_move (σ r m) {a b} (f : Z.arr a b) :
    Z.stored.move (.serial r,m) ((perm σ).map f) =
      (perm σ).map (Z.stored.move (.serial r,m) f)
  fixed (σ m) (l : Λ) :
    Z.stored.move (1,m) ((perm σ).map (z l)) = (perm σ).map (z l)

namespace Medal
variable {g : Gate X Y} {μ : Ω.Move → T.Move} {core : Ω.Region}
    (p : Medal Λ g μ core)

attribute [instance] sound

@[instance_reducible]
def gate : Gate p.Z Y := ⟨g.j,p.pin⟩

def color (σ : Equiv.Perm ℕ) (l : Λ) : Shelf Y := p.gate.send ((p.perm σ).map (p.z l))

theorem moves (m) (h : Ω.Agree core m 1) : p.gate.Moves (1,m) (μ m) :=
  fun _ => p.pin_move m h _

theorem color_fixed (σ m) (h : Ω.Agree core m 1) (l) :
    Y.stored.move (μ m) (p.color σ l) = p.color σ l := by
  rw [color, Gate.Moves.send (p.moves m h), p.fixed]

theorem scales [Abel A] [Measured A] [X.Sound] (w : X.F.Scales 1) :
    p.Z.F.Scales 1 := by
  apply AF.scales_one_iff_rk.mpr
  intro _ _ f
  rw [← p.add.passive, ← w.rk_eq]
  exact (Gate.ofFuse p.add).map_rank _

section Pre
variable {C : Ac.{0}} [Tensor C] {U : Stock C Ω}
    (a : Gate U X)

def restrictZ (l : Λ) : Shelf (p.Z.pull a.j) :=
  p.Z.F.map a.j.unit.inv ≫ₐ p.z l ≫ₐ p.Z.F.map a.j.unit.hom

theorem restrict_perm (σ l) :
    ((p.perm σ).pull a.j).map (p.restrictZ a l) =
      p.Z.F.map a.j.unit.inv ≫ₐ (p.perm σ).map (p.z l) ≫ₐ p.Z.F.map a.j.unit.hom := by
  rw [Stock.Fuse.pull_map,restrictZ]
  simp

@[instance_reducible]
def pre [U.Sound] (ha : ∀ m, a.Moves m m) :
    Medal Λ (a.seq g) μ core where
  κ := p.κ
  Z := p.Z.pull a.j
  sound := p.Z.sound_pull a.j (by
    intro r hr
    obtain ⟨x,e⟩ := Stock.Sound.avail (W := U) r hr
    exact ⟨x,by rw [← p.add.rank, ← a.rank, e]⟩)
  add := a.fuse.seq (p.add.pull a.j)
  pin := ((Gate.pull p.Z a.j).seq p.gate).fuse
  perm σ := (p.perm σ).pull a.j
  z := p.restrictZ a
  chain {_ _} f := p.chain (a.map f)
  add_move n m {_ _} f := by
    rw [p.Z.pull_move]
    exact (p.add_move n m (a.map f)).trans (congrArg p.add.map (ha m f))
  pin_move m h {x y} f := by
    rw [p.Z.pull_move]
    exact p.pin_move m h (a := a.j x) (b := a.j y) f
  perm_fix σ {_ _} f := p.perm_fix σ (a.map f)
  perm_one {x y} f := p.perm_one (a := a.j x) (b := a.j y) f
  perm_mul σ τ {x y} f := p.perm_mul σ τ (a := a.j x) (b := a.j y) f
  perm_move σ r m {x y} f := by
    rw [p.Z.pull_move,p.Z.pull_move]
    exact p.perm_move σ r m (a := a.j x) (b := a.j y) f
  fixed σ m l := by
    rw [p.Z.pull_move,p.restrict_perm,p.Z.stored.move_seq,p.Z.stored.move_seq,
      p.fixed,p.Z.stored.move_passive,p.Z.stored.move_passive]

theorem color_pre [U.Sound] (ha : ∀ m, a.Moves m m) (σ l) :
    (p.pre a ha).color σ l = p.color σ l := by
  change ((Gate.pull p.Z a.j).seq p.gate).send
    (((p.perm σ).pull a.j).map (p.restrictZ a l)) = p.gate.send _
  rw [Gate.seq_send]
  congr 1
  apply (p.Z.F.map_isIso a.j.unit.hom_isIso).cancel_right.mp
  refine ((Gate.pull p.Z a.j).send_unit _).trans ?_
  rw [p.restrict_perm]
  change p.Z.F.map a.j.unit.hom ≫ₐ (p.Z.F.map a.j.unit.inv ≫ₐ _ ≫ₐ _) = _
  rw [← Mor.seq_assoc, ← AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq]

end Pre

section Step
variable [Abel A] [Abel B] [Measured A] [Measured B] [TensorMeasured A] [TensorMeasured B]
  [X.Sound] [Y.Sound] {x : X.F.Scales 1} {y : Y.F.Scales 1} [Serre.Available.{0}]
  {I J : Type} {D : UFrame I} {E : UFrame J} (s : Session D X x) (t : Session D Y y)
  (u : Session D p.Z (p.scales x))
  {C : Ac.{0}} [Tensor C] {V : Stock C (Depot E Ω)} (a : Gate t.stock V)

def farm (base : J → I) (ha : ∀ m : I → Ω.Move,
    a.Moves (D.cls fun i => μ (m i)) (E.cls fun j => m (base j))) :
    Prize Λ ((g.step s t).seq a) base core where
  κ := p.κ
  Z := u.stock
  sound := inferInstance
  origin := .ranked p.Z.C (fun _ _ => Stock.Sound.split (W := p.Z))
  add := Gate.fuseStep p.add s u
  pin := ((p.gate.step u t).seq a).fuse
  perm σ := Gate.fuseStep (p.perm σ) u u
  z l := entry u (fun _ => p.z l)

  chain {P Q} f := by
    obtain ⟨f,rfl⟩ := s.roll_surj P Q f
    rw [Gate.fuseStep_roll]
    change a.map ((p.gate.step u t).map _) = a.map ((g.step s t).map _)
    rw [Gate.step_roll,Gate.step_roll]
    exact congrArg a.map (t.congr _ _ (fun _ => p.chain _))
  add_move n m {P Q} f := by
    obtain ⟨f,rfl⟩ := s.roll_surj P Q f
    rw [Gate.fuseStep_roll,u.move,s.move,Gate.fuseStep_roll]
    exact u.congr _ _ (fun _ => p.add_move _ _ _)
  pin_move m h {_ _} f := by
    have hp : (p.gate.step u t).Moves _ _ := Gate.step_moves p.gate u t (fun i => (1,m i)) (fun i => μ (m i))
      (fun i => p.moves _ (h i))
    rw [V.pull_move]
    exact Gate.Moves.seq hp (ha m) f
  perm_fix σ {P Q} f := by
    obtain ⟨f,rfl⟩ := s.roll_surj P Q f
    rw [Gate.fuseStep_roll,Gate.fuseStep_roll]
    exact u.congr _ _ (fun _ => p.perm_fix σ _)
  perm_one {P Q} f := by
    obtain ⟨f,rfl⟩ := u.roll_surj P Q f
    rw [Gate.fuseStep_roll]
    exact u.congr _ _ (fun _ => p.perm_one _)
  perm_mul σ τ {P Q} f := by
    obtain ⟨f,rfl⟩ := u.roll_surj P Q f
    rw [Gate.fuseStep_roll,Gate.fuseStep_roll,Gate.fuseStep_roll]
    exact u.congr _ _ (fun _ => p.perm_mul σ τ _)
  perm_move σ r m {P Q} f := by
    obtain ⟨f,rfl⟩ := u.roll_surj P Q f
    rw [Gate.fuseStep_roll,u.move,u.move,Gate.fuseStep_roll]
    exact u.congr _ _ (fun _ => p.perm_move σ _ _ _)
  fixed σ m l := by
    rw [u.entry_roll,Gate.fuseStep_roll,u.move]
    exact u.congr _ _ (fun _ => p.fixed σ _ l)

theorem color_farm (base ha) (σ l) :
    (p.farm s t u a base ha).color σ l = a.send (entry t (fun _ => p.color σ l)) := by
  change ((p.gate.step u t).seq a).send
    ((Gate.fuseStep (p.perm σ) u u).map (entry u (fun _ => p.z l))) = _
  rw [Gate.seq_send,u.entry_roll,Gate.fuseStep_roll,← u.entry_roll,Gate.step_send]
  rfl

end Step
end Medal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
