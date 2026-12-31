module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
import OAI.NumberTheory.Langlands.CohNat
import OAI.NumberTheory.Langlands.StringDiagramTactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var

variable {N : Ac.{0}} [Tensor N] {K : Type}

/-- Formatting a family by active slots (`tags`) and a constant tail.
-/
structure Ink (slot : Noise → N) (tags : Ctx K) (X : (K → Noise) → N) where
  tail : N
  enter : ∀ x, Mor (X x) (tags.eval (slot ∘ x) ⊗ₒ tail)

namespace Ink

variable {slot : Noise → N}
variable {a b c d : Ctx K}
variable {X Y Z W : (K → Noise) → N}

/-- Passive. -/
def dry (slot : Noise → N) (P : N) : Ink (K := K) slot .one (fun _ => P) :=
  ⟨P, fun _ => (tLUnit P).inv⟩

/-- Fresh noise slot. -/
def wet (slot : Noise → N) (k : K) : Ink slot (.leaf k) (fun x => slot (x k)) :=
  ⟨_, fun _ => (tRUnit _).inv⟩

def tensor (A : Ink slot a X) (B : Ink slot b Y) :
    Ink slot (a.pair b) (fun x => X x ⊗ₒ Y x) where
  tail := A.tail ⊗ₒ B.tail
  enter x := A.enter x ⊗ₐ B.enter x ≫ₐ (tInterchange ..).hom

def rename (A : Ink slot a X) (e : a.Iso b) : Ink slot b X where
  tail := A.tail
  enter x := A.enter x ≫ₐ (e.coh (slot ∘ x)).hom ▷ₐ _

/-- Map respecting formats via reindexing of the slots and a tail map. -/
def Paints (A : Ink slot a X) (B : Ink slot b Y) (f : ∀ x, Mor (X x) (Y x)) : Prop :=
  ∃ (e : a.Iso b) (g : Mor A.tail B.tail), ∀ x,
    f x ≫ₐ B.enter x = A.enter x ≫ₐ (e.coh (slot ∘ x)).hom ⊗ₐ g

structure Mirrors (A : Ink slot a X) (B : Ink slot b Y) (f : ∀ x, IsoA (X x) (Y x)) :
    Prop where
  hom : A.Paints B (fun x => (f x).hom)
  inv : B.Paints A (fun x => (f x).inv)

variable {A : Ink slot a X} {B : Ink slot b Y}

theorem Paints.aid (A : Ink slot a X) : A.Paints A (fun _ => aid _) := by
  refine ⟨.refl _, Langlands.aid _, fun x => ?_⟩
  rw [Ctx.Iso.coh_refl]
  strings

theorem Paints.seq {C : Ink slot c Z}
    {f : ∀ x, Mor (X x) (Y x)} {g : ∀ x, Mor (Y x) (Z x)}
    (h : A.Paints B f) (h' : B.Paints C g) : A.Paints C (fun x => f x ≫ₐ g x) := by
  obtain ⟨e, u, hu⟩ := h
  obtain ⟨e', v, hv⟩ := h'
  refine ⟨e.trans e', u ≫ₐ v, fun x => ?_⟩
  rw [Mor.seq_assoc, hv, ← Mor.seq_assoc, hu, Ctx.Iso.coh_trans]
  strings

theorem Paints.tensor {C : Ink slot c Z} {D : Ink slot d W}
    {f : ∀ x, Mor (X x) (Y x)} {g : ∀ x, Mor (Z x) (W x)}
    (h : A.Paints B f) (h' : C.Paints D g) :
    (A.tensor C).Paints (B.tensor D) (fun x => f x ⊗ₐ g x) := by
  obtain ⟨e, u, hu⟩ := h
  obtain ⟨e', v, hv⟩ := h'
  refine ⟨e.pair e', u ⊗ₐ v, fun x => ?_⟩
  dsimp only [Ink.tensor]
  rw [← Mor.seq_assoc, ← tMap_seq, hu, hv, Ctx.Iso.coh_pair]
  unfold tInterchange
  strings

theorem Paints.dry {P Q : N} (f : Mor P Q) :
    (dry (K := K) slot P).Paints (dry slot Q) (fun _ => f) := by
  refine ⟨.refl _, f, fun x => ?_⟩
  dsimp only [Ink.dry]
  rw [Ctx.Iso.coh_refl]
  strings

namespace Mirrors

theorem mk' {f : ∀ x, IsoA (X x) (Y x)} (e : a.Iso b) (g : IsoA A.tail B.tail)
    (h : ∀ x, (f x).hom ≫ₐ B.enter x = A.enter x ≫ₐ (e.coh (slot ∘ x)).hom ⊗ₐ g.hom) :
    A.Mirrors B f := by
  refine ⟨⟨e, g.hom, h⟩, e.symm, g.inv, fun x => ?_⟩
  apply (f x).symm.hom_seq_eq_iff.mpr
  rw [Ctx.Iso.coh_symm, IsoA.symm_inv, ← Mor.seq_assoc, h, Mor.seq_assoc,
      ← tMap_seq]
  simp

theorem refl (A : Ink slot a X) : A.Mirrors A (fun _ => .refl _) :=
  ⟨.aid A, .aid A⟩

theorem symm {f : ∀ x, IsoA (X x) (Y x)} (h : A.Mirrors B f) :
    B.Mirrors A (fun x => (f x).symm) :=
  ⟨h.inv, h.hom⟩

theorem trans {C : Ink slot c Z}
    {f : ∀ x, IsoA (X x) (Y x)} {g : ∀ x, IsoA (Y x) (Z x)}
    (h : A.Mirrors B f) (h' : B.Mirrors C g) :
    A.Mirrors C (fun x => (f x).trans (g x)) :=
  ⟨h.hom.seq h'.hom, h'.inv.seq h.inv⟩

theorem tensor {C : Ink slot c Z} {D : Ink slot d W}
    {f : ∀ x, IsoA (X x) (Y x)} {g : ∀ x, IsoA (Z x) (W x)}
    (h : A.Mirrors B f) (h' : C.Mirrors D g) :
    (A.tensor C).Mirrors (B.tensor D) (fun x => (f x).tensor (g x)) :=
  ⟨h.hom.tensor h'.hom, h.inv.tensor h'.inv⟩

variable (A B)

theorem rename (e : a.Iso b) : A.Mirrors (A.rename e) (fun _ => .refl _) := by
  refine mk' e (.refl _) (fun x => ?_)
  dsimp only [Ink.rename]
  strings

theorem assoc (C : Ink slot c Z) :
    ((A.tensor B).tensor C).Mirrors (A.tensor (B.tensor C))
      (fun _ => tAssoc ..) := by
  refine mk' (.assoc ..) (tAssoc ..) (fun x => ?_)
  rw [Ctx.Iso.coh_assoc]
  dsimp only [Ink.tensor]
  unfold tInterchange
  strings

theorem braid :
    (A.tensor B).Mirrors (B.tensor A) (fun _ => tBraid ..) := by
  refine mk' (.braid ..) (tBraid ..) (fun x => ?_)
  rw [Ctx.Iso.coh_braid]
  dsimp only [Ink.tensor]
  unfold tInterchange
  strings

theorem lunit :
    ((dry slot (tUnit N)).tensor A).Mirrors A (fun _ => tLUnit _) := by
  refine mk' (.lunit _) (tLUnit _) (fun x => ?_)
  rw [Ctx.Iso.coh_lunit]
  dsimp only [Ink.tensor, dry]
  unfold tInterchange
  strings

theorem runit :
    (A.tensor (dry slot (tUnit N))).Mirrors A (fun _ => tRUnit _) := by
  refine mk' (.runit _) (tRUnit _) (fun x => ?_)
  rw [Ctx.Iso.coh_runit]
  dsimp only [Ink.tensor, dry]
  unfold tInterchange
  strings

theorem interchange (C : Ink slot c Z) (D : Ink slot d W) :
    ((A.tensor B).tensor (C.tensor D)).Mirrors ((A.tensor C).tensor (B.tensor D))
      (fun _ => tInterchange ..) :=
  (assoc A B _).trans <| (tensor (refl A)
    ((assoc B C D).symm.trans <|
      (tensor (braid B C) (refl D)).trans (assoc C B D))).trans
        (assoc ..).symm

end Mirrors

def tags (s : Shape) (a : s.pos → Ctx K) : Ctx K :=
  Shape.rec (motive := fun t => (t.pos → Ctx K) → Ctx K)
    (fun _ => .one)
    (fun a => a ())
    (fun _ _ l r a => (l (a ∘ .inl)).pair (r (a ∘ .inr)))
    s a

def array (s : Shape) {a : s.pos → Ctx K} {X : s.pos → (K → Noise) → N}
    (A : ∀ i, Ink slot (a i) (X i)) :
    Ink slot (tags s a) (fun x => s.eval fun i => X i x) :=
  Shape.rec (motive := fun s => ∀ (a : s.pos → Ctx K) (X : s.pos → _),
      (∀ i, Ink slot (a i) (X i)) → Ink slot (tags s a) (fun x => s.eval fun i => X i x))
    (fun _ _ _ => dry slot _)
    (fun _ _ A => A ())
    (fun _ _ l r a X A =>
      (l (a ∘ .inl) (X ∘ .inl) (fun i => A (.inl i))).tensor
        (r (a ∘ .inr) (X ∘ .inr) (fun i => A (.inr i))))
    s a X A

theorem Paints.array (s : Shape) {a b : s.pos → Ctx K}
    {X Y : s.pos → (K → Noise) → N}
    {A : ∀ i, Ink slot (a i) (X i)} {B : ∀ i, Ink slot (b i) (Y i)}
    {f : ∀ i x, Mor (X i x) (Y i x)}
    (h : ∀ i, (A i).Paints (B i) (f i)) :
    (array s A).Paints (array s B) (fun x => s.map fun i => f i x) := by
  induction s with
  | one => exact .aid _
  | leaf => exact h ()
  | pair s t l r =>
    exact (l (fun i => h (.inl i))).tensor (r (fun i => h (.inr i)))

theorem Mirrors.mul (s : Shape) {a b : s.pos → Ctx K}
    {X Y : s.pos → (K → Noise) → N}
    (A : ∀ i, Ink slot (a i) (X i)) (B : ∀ i, Ink slot (b i) (Y i)) :
    ((array s A).tensor (array s B)).Mirrors
      (array s fun i => (A i).tensor (B i))
      (fun x => s.mul (fun i => X i x) (fun i => Y i x)) := by
  induction s with
  | one => exact .lunit _
  | leaf => exact .refl _
  | pair s t l r =>
    exact (interchange ..).trans <| (l (fun i => A (.inl i)) (fun i => B (.inl i))).tensor
      (r (fun i => A (.inr i)) (fun i => B (.inr i)))

section Batch

variable {I : Type} {a : I → Ctx K} {X : I → (K → Noise) → N}
variable (A : ∀ i, Ink slot (a i) (X i))

def batch (s : Ctx I) : Ink slot (tags s.shape (a ∘ s.lab))
    (fun x => s.eval fun i => X i x) :=
  array s.shape fun j => A (s.lab j)

theorem Mirrors.coh {s t : Ctx I} (e : s.Iso t) :
    (batch A s).Mirrors (batch A t) (fun x => e.coh fun i => X i x) := by
  induction e using Ctx.Iso.induction with
  | refl => simp_rw [Ctx.Iso.coh_refl]; exact .refl _
  | trans _ _ l r => simp_rw [Ctx.Iso.coh_trans]; exact l.trans r
  | symm _ l => simp_rw [Ctx.Iso.coh_symm]; exact l.symm
  | pair _ _ l r => simp_rw [Ctx.Iso.coh_pair]; exact l.tensor r
  | assoc s t u =>
    simp_rw [Ctx.Iso.coh_assoc]
    exact assoc (batch A s) (batch A t) (batch A u)
  | braid s t =>
    simp_rw [Ctx.Iso.coh_braid]
    exact braid (batch A s) (batch A t)
  | lunit s => simp_rw [Ctx.Iso.coh_lunit]; exact lunit (batch A s)
  | runit s => simp_rw [Ctx.Iso.coh_runit]; exact runit (batch A s)

end Batch

def Monic [Abel N] (A : Ink slot a X) : Prop :=
  ∀ x, (A.enter x).Monic

set_option backward.isDefEq.respectTransparency.types false in
/-- Multiplicity of tags, via evaluating arbitrary test functions on keys. -/
theorem sum_tags (s : Shape) (a : s.pos → Ctx K) {R : Type*} [AddCommMonoid R]
    (f : K → R) :
    ∑ i, f ((tags s a).lab i) = ∑ i, ∑ j, f ((a i).lab j) := by
  induction s with
  | one => simp [tags]
  | leaf =>
    change ∑ j, f ((a ()).lab j) = ∑ i : Unit, _
    simp
  | pair s t l r =>
    change ∑ i, f (((tags s (a ∘ .inl)).pair (tags t (a ∘ .inr))).lab i) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (l (a ∘ .inl)) (r (a ∘ .inr))

theorem bijective_lab [Fintype K] (a : Ctx K)
    (h : ∀ f : K → ℕ, ∑ i, f (a.lab i) = ∑ k, f k) :
    Function.Bijective a.lab := by
  have hcard : Fintype.card a.pos = Fintype.card K := by
    simpa using h (fun _ => 1)
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, hcard⟩
  classical
  intro k
  by_contra! hm
  simpa [hm] using h (fun i => if i = k then 1 else 0)

end Ink
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
