module

public import OAI.NumberTheory.Langlands.Permit
public import OAI.NumberTheory.Langlands.BlochKato.Repeat
import OAI.NumberTheory.Langlands.BlochKato.InkAPI
public import OAI.NumberTheory.Langlands.BlochKato.Script.Products

/-!
# Repeated word labels and replicated eligible pulses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN ALab

namespace Least
open scoped Classical

variable (n : ℕ) (Y : ALab finiteKit)

/-- Recursive group law on repeated labels. -/
@[instance_reducible] def repeatedGroup : ∀ n, AddCommGroup (rep n Y.lab)
  | 0 => Y.addCommGroup
  | n+1 =>
    letI := repeatedGroup n
    inferInstanceAs (AddCommGroup ((rep n Y.lab) × (rep n Y.lab)))

@[instance_reducible] def many : ALab finiteKit where
  carrier := rep n Y.lab
  str := (rep n Y.lab).str
  addCommGroup := repeatedGroup Y n
  plus := trivial
  minus := trivial

theorem many_succ : many (n+1) Y = (many n Y).prod (many n Y) := rfl

def coord (i : (rep n (K:=finiteKit)).Coord) : many n Y →+ Y where
  toFun := (rep n).read i
  map_zero' := by
    induction n with
    | zero => rfl
    | succ n ih => rcases i with ⟨i,_|_⟩ <;> exact ih i
  map_add' := by
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro x y
      rcases i with ⟨i,_|_⟩
      · exact ih i x.1 y.1
      · exact ih i x.2 y.2

variable {Y} {Z : ALab finiteKit}

theorem coord_ext {x y : many n Y}
    (h : ∀ i, coord n Y i x = coord n Y i y) : x = y :=
  (rep n).read_ext h

def post (f : Y →+ Z) : many n Y →+ many n Z where
  toFun := (rep n).map (A := Y.lab) (B := Z.lab) ⟨f,trivial⟩
  map_zero' := by
    apply coord_ext; intro i
    rw [map_zero]
    exact ((rep n).read_map ..).trans (by change f (coord n Y i 0) = 0; simp)
  map_add' x y := by
    apply coord_ext; intro i
    rw [map_add]
    let a : Lab.Map Y.lab Z.lab := ⟨f,trivial⟩
    rw [show coord n Z i ((rep n).map a (x+y)) = _ from (rep n).read_map ..]
    calc
      _ = f (coord n Y i x) + f (coord n Y i y) := by
        change f (coord n Y i (x+y)) = _
        rw [map_add,map_add]
      _ = _ := congrArg₂ _ ((rep n).read_map i a x).symm ((rep n).read_map i a y).symm

@[simp] theorem coord_post (i) (f : Y →+ Z) (x) :
    coord n Z i (post n f x) = f (coord n Y i x) :=
  (rep n).read_map ..

def replicator : (Y →+ Z) →+ (many n Y →+ many n Z) where
  toFun := post n
  map_zero' := by ext; apply coord_ext; simp
  map_add' := by intros; ext; apply coord_ext; simp

theorem free_many {ℓ k} (h : WordFree ℓ k Y) : WordFree ℓ k (many n Y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨ι,_,⟨e⟩⟩ := ih
    let a : (ι ⊕ ι → ZMod (ℓ ^ k)) ≃+
        (ι → ZMod (ℓ ^ k)) × (ι → ZMod (ℓ ^ k)) :=
      ⟨Equiv.sumArrowEquivProdArrow .., fun _ _ => rfl⟩
    exact ⟨ι ⊕ ι,inferInstance,⟨(e.prodCongr e).trans
      a.symm⟩⟩

theorem card_many (h : 1 < Nat.card Y) : 1 < Nat.card (many n Y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change 1 < Nat.card (many n Y × many n Y)
    rw [Nat.card_prod]
    exact one_lt_mul_of_lt_of_le ih ih.le

section

variable {A B : Lab finiteKit}

theorem double_single {X : Type*} (f : A → X) {c} (hc : 0 ≤ c) :
    (Tone.single f c).product (Tone.single f c) =
      Tone.single (fun x : A.prod A => (f x.1, f x.2)) c := by
  funext x y
  simp only [Tone.product,Tone.single,Prod.mk.injEq]
  by_cases h : x.1 = y.1
  · simp [h]
  by_cases h' : x.2 = y.2
  · simp [h,h']
  by_cases p : f x.1 = f y.1 <;> by_cases q : f x.2 = f y.2 <;>
    simp [h,h',p,q,hc]

theorem copies_single (f : Lab.Map A B) {c} (hc : 0 ≤ c) :
    Tone.copies n (Tone.single f c) = Tone.single ((rep n).map f) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tone.copies, ih, double_single _ hc]
    rfl

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {L : Type}
  (p : Pulse G L Y Z)

def duplicate : Pulse G L (many n Y) (many n Z) :=
  ⟨p.age, fun l => post n (p.read l)⟩

@[simp] theorem duplicate_age : (duplicate n p).age = p.age := rfl

abbrev pack (Y Z : ALab finiteKit) :
    Gate ((many n Y).prod (many n Z)).lab (rep n (Y.prod Z).lab) :=
  (rep n).mul _ _

def repack (Y Z : ALab finiteKit) :=
  let g := pack n Y Z
  (g.prod g).trans (pack n (Y.prod Z) (Y.prod Z))

theorem coord_pack (i) (x) :
    coord n (Y.prod Z) i (pack n Y Z x) =
      (coord n Y i x.1, coord n Z i x.2) :=
  (rep n).read_mul ..

theorem post_mask (l) (x) :
    post n (p.mask.read l) x =
      (duplicate n p).mask.read l ((pack n Y Z).symm x) := by
  obtain ⟨y,rfl⟩ := (pack n Y Z).surjective x
  rw [Gate.symm_apply_apply]
  apply coord_ext
  intro i
  rw [coord_post,coord_pack]
  simp [duplicate]

private theorem same_bit {P Q : Prop} (h : P ↔ Q) :
    (@ite ℝ P (Classical.propDecidable _) 0 1) = (@ite ℝ Q (Classical.propDecidable _) 0 1) :=
  if_congr h rfl rfl

theorem tone_mask (l) :
    ((p.mask.tone l).copies n) =
      Tone.pull (pack n Y Z).symm ((duplicate n p).mask.tone l) := by
  let g : Lab.Map (Y.prod Z).lab Z.lab := ⟨p.mask.read l,trivial⟩
  rw [show p.mask.tone l = Tone.single g 1 from rfl, copies_single _ _ zero_le_one]
  funext x y
  unfold Tone.pull Pulse.tone Tone.single
  have h (x) : (rep n).map g x = _ := post_mask n p l x
  apply same_bit
  rw [h,h]

theorem twin_tone_mask (l) :
    (((p.mask.tone l).product (p.mask.tone l)).copies n) =
      Tone.pull (repack n Y Z).symm
        (((duplicate n p).mask.tone l).product ((duplicate n p).mask.tone l)) := by
  let g : Lab.Map (Y.prod Z).lab Z.lab := ⟨p.mask.read l,trivial⟩
  let k := (duplicate n p).mask.read l
  rw [show p.mask.tone l = Tone.single g 1 from rfl,
      show (duplicate n p).mask.tone l = Tone.single k 1 from rfl,
      double_single _ zero_le_one, double_single _ zero_le_one]
  change Tone.copies n (Tone.single (g.prod g) _) = _
  rw [copies_single _ _ zero_le_one]
  funext x y
  unfold Tone.pull Tone.single
  apply same_bit
  let r := (repack n Y Z).symm
  have h x : (rep n).map (g.prod g) x =
      pack n Z Z (k (r x).1, k (r x).2) := by
    obtain ⟨a,rfl⟩ := (repack n Y Z).surjective x
    simp only [r,Gate.symm_apply_apply]
    have e z : (rep n).map g (pack n Y Z z) = k z :=
      (post_mask n p l _).trans (congrArg k (Gate.symm_apply_apply _ _))
    rw [← e, ← e]
    apply (rep n).read_ext
    intro i
    simp [repack,pack]
  rw [h,h,(pack ..).injective.eq_iff]

section Script

variable [Fintype L] {S : Stencil G L} (B : Surface G)
    (h : S.Slot p.age)
include h

theorem ink_copies :
    (S.ink B p.mask).copies n = Script.pull (pack n Y Z).symm (S.ink B (duplicate n p).mask) := by
  have a := S.good_relInk B h.nonneg h.narrow fun l => (p.mask.tone_chime l).good
  simp only [Stencil.ink,Stencil.relInk,Pulse.age_mask, duplicate_age,
    Script.copies_chart a,tone_mask,Script.pull_chart]

theorem ink_twin_copies :
    ((S.ink B p.mask).product (S.ink B p.mask)).copies n =
      Script.pull (repack n Y Z).symm
        ((S.ink B (duplicate n p).mask).product (S.ink B (duplicate n p).mask)) := by
  have a := S.good_relInk B h.nonneg h.narrow fun l => (p.mask.tone_chime l).good
  have b := S.good_relInk B h.nonneg h.narrow fun l => ((duplicate n p).mask.tone_chime l).good
  simp only [Stencil.ink,Stencil.relInk,Pulse.age_mask, duplicate_age,
    Script.product_chart a a, Script.product_chart b b,
    Script.copies_chart (a.product a),twin_tone_mask,Script.pull_chart]

end Script

theorem eligible_duplicate {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {k} {ℓ : Nat.Primes} {D : C.Encoder ℓ}
    {q : Pulse (C.G k) (C.A k) Y Z} {i t} (h : q.Eligible D i t) :
    (duplicate n q).Eligible D i t :=
  ⟨h.slot,h.thickness,h.realizes.map (replicator n), free_many n h.free⟩

end Least

end OAI.NumberTheory.Langlands.BlochKato
