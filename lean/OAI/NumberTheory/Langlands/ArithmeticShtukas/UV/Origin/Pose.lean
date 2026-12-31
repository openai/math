module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stool
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle

/-!
# UV pose catalogue

Longitudinal receipt sensors use a single choice of seat and auxiliary at a fixed donor.
Travel does not redraw the pose from Era to Era.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications


open Anchor FieldSetup Tags.String _root_.Filter MGL Tori

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

structure Origin (l : S.Scope p) (a : S.QuakeShape) where
  cradle : Cradle l a
  ρ : ℝ
  j : ℝ
  w : S.clock.Panel → ℝ

namespace Origin

variable (o : Origin l a)

/-- CM reference over the tag at the donor. -/
abbrev root := o.cradle.ref

def banner (x z : ℕ) : Banner l a := ⟨x,z,o.root,o.w,o.j⟩

structure Pose (l : S.Scope p) where
  seat : Stool l
  A : Stave S.aux ℤ
  u : Plaque S
  price : ℚ

variable (f g : Pose l)

abbrev blot : Blot S := ⟨o.w, f.u, f.seat.label⟩
abbrev center (z : S.Timbre p) : Banner.Days l a z :=
  f.seat.cut o.cradle.nest o.cradle.ready f.A z

structure Valid : Prop where
  fare : (f.price : ℝ) ∈ Set.Ioo 0 o.j
  carved : f.seat.Carved
  reads : (o.blot f).Reads o.root
  near : ∃ δ > 0, ∀ z, TagSynch o.ρ (Cradle.residual S p) z →
      Synch δ o.root (o.center f z)

abbrev port : Portico S := ⟨f.seat.label, f.u, g.u⟩

/-- Receipts open to a buyer of a mask. -/
structure Offer (Ω : Plaque S) (f g : Pose l) : Prop where
  left : o.Valid f
  right : o.Valid g
  seat : f.seat = g.seat
  aux : f.A = g.A
  total : (f.price : ℝ) + g.price < o.j
  inside : (port f g).Inside Ω


def Pose.shrink (f : Pose l) (v : Plaque S) : Pose l := {f with u := v}

variable {o f g} {Ω Ω' v v' : Plaque S}

@[simp] lemma Pose.u_shrink : (f.shrink v).u = v := rfl

@[simp] lemma Pose.shrink_self : f.shrink f.u = f := rfl

@[simp] lemma Pose.shrink_shrink : (f.shrink v).shrink v' = f.shrink v' := rfl

lemma Valid.shrink (h : o.Valid f) (hv : v ≤ f.u) : o.Valid (f.shrink v) where
  fare := h.fare
  carved := h.carved
  near := h.near
  reads := by
    have H : (o.banner 0 0).Reads (port f f) := ⟨h.reads,h.reads⟩
    exact (H.sub (q := port (f.shrink v) (f.shrink v)) ⟨rfl,hv,hv⟩).1

lemma Offer.shrink (h : o.Offer Ω f g) (hv : v ≤ f.u) (hv' : v' ≤ g.u) :
    o.Offer Ω (f.shrink v) (g.shrink v') where
  left := h.left.shrink hv
  right := h.right.shrink hv'
  seat := h.seat
  aux := h.aux
  total := h.total
  inside := h.inside.sub ⟨rfl,hv,hv'⟩

lemma Offer.mono (h : o.Offer Ω f g) (hle : Ω ≤ Ω') : o.Offer Ω' f g :=
  { h with inside := h.inside.mono hle }

variable (o f)

def rent : ℝ := (o.blot f).rent f.price

lemma sum_rent (π : Finpartition f.u) :
    ∑ V ∈ π.parts, o.rent (f.shrink V) = o.rent f := by
  change ∑ V ∈ π.parts, area V * (f.price : ℝ)^S.clock.totalDim /
      S.clock.totalDim.factorial / (o.blot f).jac = _
  have h : Mask.Add (area (S := S)) := Jordan.maskAdd_real _
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, h.sum_parts]
  rfl

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
