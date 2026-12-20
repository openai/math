module

public import OAI.NumberTheory.BSD.C02.Assign.RowWeb
import OAI.NumberTheory.BSD.C02.Backup.Web

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Assign

variable {Site : Type} {C : Catalog Site}

/-- Rack of names with an auxiliary slot. -/
structure Names (L : C.kind → Slot) where
  rack : Rack C
  slot : Slot
  decode : slot ≃ ((j : rack.Pos) → L (rack.kind j))

variable {L : C.kind → Slot}

namespace Names

abbrev shade (N : Names L) : Rack { C with alphabet := L } :=
  ⟨_, N.rack.kind, N.slot, N.decode⟩

instance : One (Names L) := ⟨⟨1,1,(1 : Rack { C with alphabet := L }).decode⟩⟩
instance : Mul (Names L) := ⟨fun N M =>
  ⟨N.rack*M.rack, N.slot*M.slot, (N.shade*M.shade).decode⟩⟩

abbrev single (L : C.kind → Slot) (k : C.kind) : Names L :=
  ⟨.single k, L k, (Rack.single (C := { C with alphabet := L }) k).decode⟩

def here (L : C.kind → Slot) (R : Rack C) : Names L := by
  classical
  exact ⟨R, .of ((j : R.Pos) → L (R.kind j)), .refl _⟩

/-- Rename the indices, hence reindex both the legs and the slot. -/
structure Iso (N M : Names L) where
  map : N.rack.Iso M.rack
  shade : N.shade.Iso M.shade
  agree : shade.pos = map.pos

namespace Iso

variable {N M P Q : Names L}

abbrev perm (e : N.Iso M) : N.slot ≃ M.slot := e.shade.perm

theorem ext {e f : N.Iso M} (h : e.map = f.map) : e = f := by
  have he : e.shade = f.shade :=
    Rack.Iso.pos_injective (by rw [e.agree, f.agree, h])
  cases e; cases f; cases h; cases he; rfl

instance : Fintype (N.Iso M) := Fintype.ofInjective _ fun _ _ => ext

def lift (N M : Names L) (e : N.rack.Iso M.rack) : N.Iso M :=
  ⟨e, .ofPos e.pos e.kind_eq, rfl⟩

def refl (N : Names L) : N.Iso N := ⟨.refl _, .refl _, rfl⟩

def trans (e : N.Iso M) (f : M.Iso P) : N.Iso P :=
  ⟨e.map.trans f.map, e.shade.trans f.shade,
    by rw [Rack.Iso.trans_pos, e.agree, f.agree]; rfl⟩

def symm (e : N.Iso M) : M.Iso N :=
  ⟨e.map.symm, e.shade.symm, by rw [Rack.Iso.symm_pos, e.agree]; rfl⟩

def prod (e : N.Iso P) (f : M.Iso Q) : (N*M).Iso (P*Q) :=
  ⟨e.map.prod f.map, e.shade.prod f.shade, congrArg₂ Equiv.sumCongr e.agree f.agree⟩

def swap (N M : Names L) : (N*M).Iso (M*N) :=
  ⟨.swap N.rack M.rack, .swap N.shade M.shade, rfl⟩

def assoc (N M P : Names L) : (N*M*P).Iso (N*(M*P)) :=
  ⟨.assoc N.rack M.rack P.rack, .assoc N.shade M.shade P.shade, rfl⟩

def leftUnit (N : Names L) : (1*N).Iso N :=
  ⟨.leftUnit _, .leftUnit N.shade, rfl⟩

def rightUnit (N : Names L) : (N*1).Iso N :=
  ⟨.rightUnit _, .rightUnit N.shade, rfl⟩

theorem trans_symm (e : N.Iso M) : e.trans e.symm = refl _ :=
  ext e.map.trans_symm

theorem symm_trans (e : N.Iso M) : e.symm.trans e = refl _ :=
  ext e.map.symm_trans

end Iso

/-- Induction up to renaming. -/
theorem induction {P : Names L → Prop}
    (one : P 1)
    (single : ∀ k : C.kind, P (single L k))
    (mul : ∀ N M, P N → P M → P (N*M))
    (rename : ∀ N M : Names L, N.Iso M → P N → P M)
    (N : Names L) : P N := by
  classical
  refine (measure fun N : Names L => Fintype.card N.rack.Pos).wf.induction N ?_
  intro N ih
  cases isEmpty_or_nonempty N.rack.Pos with
  | inl h =>
    exact rename 1 N (.lift _ _ (.ofPos (Equiv.equivOfIsEmpty Empty _) (fun j => Empty.elim j))) one
  | inr h =>
    obtain ⟨j⟩ := h
    let D := {t : N.rack.Pos // t ≠ j}
    let R : Rack C := ⟨D, fun t => N.rack.kind t.val,
      .of ((t : D) → C.alphabet (N.rack.kind t.val)), .refl _⟩
    have ih' := ih (here L R) (show Fintype.card D < _ from
      Fintype.card_subtype_lt (x := j) (by simp))
    let f : Unit ≃ {t // t = j} := ⟨fun _ => ⟨j,rfl⟩, fun _ => (), fun _ => rfl,
      fun t => Subtype.ext t.property.symm⟩
    exact rename _ N (.lift _ _ (.ofPos ((f.sumCongr (.refl D)).trans (Equiv.sumCompl _))
      (by rintro (_|_) <;> rfl))) (mul _ _ (single (N.rack.kind j)) ih')

end Names

variable {I : Type}

abbrev Names.Raw (N : Names L) (W : RowWeb I C) : Type 1 :=
  W N.rack N.slot.row

abbrev Names.Iso.on {N M : Names L} {W : RowWeb I C} (e : N.Iso M) :
    N.Raw W → M.Raw W :=
  W.move e.map (fun _ => e.perm)

/-- Coherent spectator origins over a row web. -/
structure Profile (L : C.kind → Slot) (W : RowWeb I C) where
  y : ∀ N : Names L, N.Raw W
  one : y 1 = 0
  mul (N M) : y (N*M) = W.ten (y N) (y M)
  rename {N M : Names L} (e : N.Iso M) : e.on (y N) = y M

end OAI.NumberTheory.BSD.C02.Assign

end
end -- public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot} {I : Type}

namespace Stock

structure Card (L : C.kind → Slot) (W : RowWeb I C) (B : Type) where
  n : Names L
  x : n.Raw W
  tag : n.rack.Pos → B

variable {W : RowWeb I C} {B : Type}

instance : One (Card L W B) := ⟨⟨1,0,Empty.elim⟩⟩

instance : Mul (Card L W B) :=
  ⟨fun a b => ⟨a.n*b.n, W.ten a.x b.x, Sum.elim a.tag b.tag⟩⟩

def Same (a b : Card L W B) : Prop :=
  ∃ e : a.n.Iso b.n, e.on a.x = b.x ∧ ∀ i, b.tag (e.map.pos i) = a.tag i

def rel (L : C.kind → Slot) (W : RowWeb I C) (B : Type) : Setoid (Card L W B) :=
  ⟨Same,
   fun a => ⟨.refl _, W.move_refl _, fun _ => rfl⟩, by
    rintro a b ⟨e, hx, ht⟩
    refine ⟨e.symm, ?_, fun i => ?_⟩
    · rw [← hx]
      exact W.move_symm_move e.map (fun _ => e.perm) _
    · rw [← ht]
      exact congrArg b.tag (e.map.pos.apply_symm_apply _), by
    rintro a b c ⟨e,h,t⟩ ⟨f,g,r⟩
    exact ⟨e.trans f, (W.move_trans e.map f.map (fun _ => e.perm) (fun _ => f.perm) _).trans
      ((congrArg f.on h).trans g), fun i => (r _).trans (t i)⟩⟩

def Book (L : C.kind → Slot) (W : RowWeb I C) (B : Type) : Type 1 :=
  Quotient (rel L W B)

abbrev file : Card L W B → Book L W B := Quotient.mk _

theorem file_eq {a b : Card L W B} : file a = file b ↔ Same a b :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

instance : Mul (Book L W B) :=
  ⟨Quotient.map₂ (· * ·) (by
    rintro a a' ⟨e,h,t⟩ b b' ⟨f,g,r⟩
    refine ⟨e.prod f, ?_, ?_⟩
    · change _ = W.ten a'.x b'.x
      rw [← h, ← g]
      exact W.move_prod e.map f.map (fun _ => e.perm) (fun _ => f.perm) _ _
    · rintro (i|i)
      · exact t i
      · exact r i)⟩

instance : One (Book L W B) := ⟨file 1⟩

theorem comm (x y : Book L W B) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b =>
    show file (a*b) = file (b*a) from file_eq.mpr
      ⟨.swap a.n b.n, W.move_swap a.x b.x, by rintro (_|_) <;> rfl⟩

theorem unit (x : Book L W B) : x * 1 = x :=
  Quotient.inductionOn x fun a =>
    show file (a*1) = file a from file_eq.mpr
      ⟨.rightUnit a.n, W.move_rightUnit a.x,
        by rintro (i|i); rfl; exact Empty.elim i⟩

instance : CommMonoid (Book L W B) where
  mul_comm := comm
  mul_one := unit
  one_mul x := (comm _ _).trans (unit x)
  mul_assoc x y z :=
    Quotient.inductionOn₃ x y z fun a b c =>
      show file (a*b*c) = file (a*(b*c)) from file_eq.mpr
        ⟨.assoc a.n b.n c.n, W.move_assoc a.x b.x c.x,
          by rintro ((_|_)|_) <;> rfl⟩

variable (Y : ∀ k, (Names.single L k).Raw W)

abbrev leaf (k : C.kind) (b : B) : Book L W B :=
  file ⟨.single L k, Y k, fun _ => b⟩

def Filled (N : Names L) (x : N.Raw W) : Prop :=
  ∀ (B : Type) (f : N.rack.Pos → B),
    file ⟨N,x,f⟩ = ∏ i, leaf Y (N.rack.kind i) (f i)

variable {N M : Names L}

theorem filled_one : Filled Y 1 0 := by
  intro B f
  refine Eq.trans (b := file 1) ?_ (Fintype.prod_empty (ι := Empty) _).symm
  exact file_eq.mpr ⟨.refl _, W.move_refl _, fun i => Empty.elim i⟩

theorem filled_single (k : C.kind) : Filled Y (.single L k) (Y k) := by
  intro B f
  exact (Fintype.prod_unique (fun i : Unit => leaf Y k (f i))).symm

variable {Y}

theorem Filled.unique {x x' : N.Raw W} (h : Filled Y N x) (g : Filled Y N x') : x = x' := by
  obtain ⟨e,hx,ht⟩ := file_eq.mp ((h _ id).trans (g _ id).symm)
  have ee : e = Names.Iso.refl N := Names.Iso.ext (Rack.Iso.ext ht)
  rw [ee] at hx
  exact (W.move_refl x).symm.trans hx

theorem Filled.rename {x : N.Raw W} (h : Filled Y N x) (e : N.Iso M) :
    Filled Y M (e.on x) := by
  intro B f
  calc
    _ = file ⟨N,x,f ∘ e.map.pos⟩ :=
      (file_eq.mpr ⟨e, rfl, fun _ => rfl⟩).symm
    _ = _ := (h _ _).trans (Fintype.prod_equiv e.map.pos _ _ (fun i => by rw [e.map.kind_eq]; rfl))

theorem Filled.mul {x : N.Raw W} {y : M.Raw W} (h : Filled Y N x) (g : Filled Y M y) :
    Filled Y (N*M) (W.ten x y) := by
  intro B f
  calc
    file ⟨N*M,W.ten x y,f⟩ = file (Card.mk N x (f ∘ Sum.inl) * Card.mk M y (f ∘ Sum.inr)) :=
      file_eq.mpr ⟨.refl _, W.move_refl _, by rintro (_|_) <;> rfl⟩
    _ = file ⟨N,x,f ∘ Sum.inl⟩ * file ⟨M,y,f ∘ Sum.inr⟩ := rfl
    _ = _ := by
      rw [h _ _, g _ _]
      exact (Fintype.prod_sum_type (fun i : N.rack.Pos ⊕ M.rack.Pos =>
        leaf Y ((N*M).rack.kind i) (f i))).symm

end Stock

open Stock

/-- Common origins yield common profiles. -/
public theorem exists_profiles {Ω : Type*}
    (W : Ω → RowWeb I C) [∀ ω, (W ω).TrayData]
    (c : CommonPred W) (hc : CommonLaws W c)
    (Y : ∀ k ω, (Names.single L k).Raw (W ω))
    (hy : ∀ k, c (Y k)) :
    ∃ P : ∀ ω, Profile L (W ω),
      (∀ N, c (fun ω => (P ω).y N)) ∧ (∀ k ω, (P ω).y (.single L k) = Y k ω) := by
  have raw (N : Names L) :
      ∃ x : ∀ ω, N.Raw (W ω), c x ∧ ∀ ω, Filled (fun k => Y k ω) N (x ω) := by
    induction N using Names.induction with
    | one => exact ⟨_, hc.zero .., fun _ => filled_one _⟩
    | single k => exact ⟨_, hy k, fun _ => filled_single _ _⟩
    | mul N M h g =>
      obtain ⟨_,u,p⟩ := h
      obtain ⟨_,v,q⟩ := g
      exact ⟨_, hc.ten u v, fun ω => (p ω).mul (q ω)⟩
    | rename N M e h =>
      obtain ⟨_,u,p⟩ := h
      exact ⟨_, hc.move e.map N.slot M.slot e.perm u, fun ω => (p ω).rename e⟩

  choose x m h using raw
  exact ⟨fun ω => {
    y := fun N => x N ω
    one := (h 1 ω).unique (filled_one _)
    mul := fun N M => (h _ ω).unique ((h N ω).mul (h M ω))
    rename := fun e => ((h _ ω).rename e).unique (h _ ω)
  }, m, fun k ω => (h _ ω).unique (filled_single _ _)⟩

end OAI.NumberTheory.BSD.C02.Assign
