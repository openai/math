module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Integral maps, isomorphisms, bundle transport and the inclusion order

`W.Integral A B g`, `W.Isom A B g` and `W.Below A B` are predicates.
In `Below` the generic objects are literally equal (lemma `Below.eta`)
and the identity arrow integral.

`W.lift A B g` and `W.incl A B` are unconditionally typed A → B; in
the integral case `Integral.eta_lift`, `Below.eta_incl` identify their
generic image.

In strict categories the order is antisymmetric, and bundles can be
transported along generic isomorphisms (`W.transport`,
`W.transport_isom`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable (W : Coh)
variable {A B C D : W.C.Ob} {f g : W.G.Arr} {i : W.C.Arr}

/-- Bundle isomorphism with prescribed generic map. -/
structure Isom (A B : W.C.Ob) (f : W.G.Arr) : Prop extends W.Integral A B f where
  iso_lift : (W.lift A B f).Iso

/-! ## Integral maps -/

theorem integral (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : i :ₒ A ⟶ B) (e : W.η.arr i = f) : W.Integral A B f := by
  subst f
  exact ⟨ha, hb, by wt, i, hi, rfl⟩

theorem integral_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : i :ₒ A ⟶ B) : W.Integral A B (W.η.arr i) := W.integral ha hb hi rfl

theorem lift_on (A B f) : W.lift A B f :ₒ A ⟶ B := by
  unfold lift
  split
  · rename_i h; exact h.lift.choose_spec.1
  wt

@[simp, wt] theorem src_lift (A B f) : (W.lift A B f).src = A := (lift_on ..).src
@[simp, wt] theorem tgt_lift (A B f) : (W.lift A B f).tgt = B := (lift_on ..).tgt

variable {W} in
theorem Integral.eta_lift (h : W.Integral A B f) :
    W.η.arr (W.lift A B f) = f := by
  rw [Coh.lift, dite_eq_left h]
  exact h.lift.choose_spec.2

theorem lift_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : i :ₒ A ⟶ B) (e : W.η.arr i = f) : W.lift A B f = i :=
  hb.ext (lift_on ..) hi ((W.integral ha hb hi e).eta_lift.trans e.symm)

theorem lift_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : i :ₒ A ⟶ B) : W.lift A B (W.η.arr i) = i := W.lift_eq ha hb hi rfl

theorem integral_id (ha : W.Bundle A) : W.Integral A A (W.η.ob A).id :=
  W.integral ha ha (by wt) (W.η.arr_idT A)

theorem lift_id (ha : W.Bundle A) : W.lift A A (W.η.ob A).id = A.id :=
  W.lift_eq ha ha (by wt) (W.η.arr_idT A)

theorem integral_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A B ((W.η.ob A).zero (W.η.ob B)) :=
  W.integral ha hb (by wt) (W.η.arr_zeroT ..)

theorem lift_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A B ((W.η.ob A).zero (W.η.ob B)) = A.zero B :=
  W.lift_eq ha hb (by wt) (W.η.arr_zeroT ..)

theorem integral_and_lift (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : i :ₒ A ⟶ B) (e : W.η.arr i = f) :
    W.Integral A B f ∧ W.lift A B f = i :=
  ⟨W.integral ha hb hi e, W.lift_eq ha hb hi e⟩

namespace Integral
variable {W}

private theorem comp_both (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C (f ⊚ g) ∧
      W.lift A C (f ⊚ g) = (W.lift B C f) ⊚ (W.lift A B g) := by
  apply W.integral_and_lift k.left h.right (by wt)
  rwₒ [W.η.arr_compT, h.eta_lift, k.eta_lift]

theorem comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C (f ⊚ g) :=
  (comp_both h k).1

theorem lift_comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.lift A C (f ⊚ g) = (W.lift B C f) ⊚ (W.lift A B g) :=
  (comp_both h k).2

private theorem add_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) ∧
      W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by wt)
  rwₒ [W.η.arr_addT, h.eta_lift, k.eta_lift]

theorem add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) :=
  (add_both h k).1

theorem lift_add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) :=
  (add_both h k).2

private theorem neg_both (h : W.Integral A B f) :
    W.Integral A B (-f) ∧
      W.lift A B (-f) = -(W.lift A B f) := by
  apply W.integral_and_lift h.left h.right (by wt)
  rwₒ [W.η.arr_negT, h.eta_lift]

theorem neg (h : W.Integral A B f) :
    W.Integral A B (-f) :=
  (neg_both h).1

theorem lift_neg (h : W.Integral A B f) :
    W.lift A B (-f) = -(W.lift A B f) :=
  (neg_both h).2

private theorem sub_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) ∧
      W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by wt)
  rwₒ [W.η.arr_subT, h.eta_lift, k.eta_lift]

theorem sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) :=
  (sub_both h k).1

theorem lift_sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) :=
  (sub_both h k).2

theorem mono_lift (h : W.Integral A B f) :
    (W.lift A B f).Mono ↔ f.Mono :=
  (h.left.mono_iff (W.src_lift A B f)).symm.trans (by rw [h.eta_lift])

theorem d_le (h : W.Integral A B f) (i : f.Iso) : W.d A ≤ W.d B :=
  h.left.d_le (W.lift_on A B f) (by rwa [h.eta_lift])

theorem isom (h : W.Integral A B f) (i : f.Iso) (e : W.d B ≤ W.d A) :
    W.Isom A B f :=
  ⟨h, h.left.iso (W.lift_on A B f) (by rwa [h.eta_lift]) e⟩

end Integral

/-! ## Isomorphisms -/

theorem isom (ha : W.Bundle A)
    (hi : i :ₒ A ⟶ B) (iso : i.Iso) (e : W.η.arr i = f) :
    W.Isom A B f := by
  obtain ⟨h, eq⟩ := W.integral_and_lift ha (ha.of_iso hi iso) hi e
  exact ⟨h, by rwa [eq]⟩

theorem isom_eta (ha : W.Bundle A)
    (hi : i :ₒ A ⟶ B) (iso : i.Iso) :
    W.Isom A B (W.η.arr i) := W.isom ha hi iso rfl

theorem isom_id (ha : W.Bundle A) : W.Isom A A (W.η.ob A).id :=
  W.isom ha (by wt) (iso_id A) (W.η.arr_idT _)

namespace Isom
variable {W}

theorem iso (h : W.Isom A B f) : f.Iso :=
  h.eta_lift ▸ W.η.iso_arrT h.iso_lift

theorem d (h : W.Isom A B f) : W.d A = W.d B :=
  W.d_iso (by wt) h.iso_lift

theorem r (h : W.Isom A B f) : W.r A = W.r B :=
  W.r_iso (by wt) h.iso_lift

theorem comp (h : W.Isom B C g) (k : W.Isom A B f) :
    W.Isom A C (g ⊚ f) := by
  refine ⟨h.toIntegral.comp k.toIntegral, ?_⟩
  rw [h.lift_comp k.toIntegral]
  exact h.iso_lift.comp k.iso_lift (by wt)

theorem inv (h : W.Isom A B f) : W.Isom B A f.inv := by
  apply W.isom h.right (by wt) h.iso_lift.inv
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

theorem lift_inv (h : W.Isom A B f) :
    W.lift B A f.inv = (W.lift A B f).inv := by
  apply W.lift_eq h.right h.left (by wt)
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

variable [W.Strict]

theorem eq (h : W.Isom A B (W.η.ob A).id) : A = B := by
  have eq := Strict.compare h.iso_lift
    (by rw [h.eta_lift, src_lift])
    (fun n => (n (by rw [src_lift]; exact h.left)).elim)
  simpa only [tgt_id, src_lift, tgt_lift] using congrArg Arr.tgt eq.symm

theorem tgt_unique (h : W.Isom A B f) (k : W.Isom A C f) : B = C := by
  have p := k.comp h.inv
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact p.eq

theorem src_unique (h : W.Isom A C f) (k : W.Isom B C f) : A = B :=
  h.inv.tgt_unique k.inv

end Isom

/-! ## Transport -/

section
variable [W.Strict]

theorem transport_isom (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (i : f.Iso) :
    W.Isom A (W.transport A f) f := by
  have ex : ∃ B, ∃ g, (g :ₒ A ⟶ B) ∧ g.Iso ∧ W.η.arr g = f := by
    obtain ⟨g,s,m,e,-⟩ := Strict.rename (epi_id A) ha i hf
    exact ⟨_, g, ⟨s,rfl⟩, m, e⟩
  obtain ⟨g,h,m,e⟩ := Classical.epsilon_spec ex
  exact W.isom ha h m e

variable {W} in
theorem Isom.transport_eq (h : W.Isom A B f) : W.transport A f = B :=
  (W.transport_isom h.left h.on.src h.iso).tgt_unique h

theorem transport_id (ha : W.Bundle A) :
    W.transport A (W.η.ob A).id = A :=
  (W.isom_id ha).transport_eq

theorem transport_comp (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (mid : f.tgt = g.src) (i : f.Iso) (j : g.Iso) :
    W.transport A (g ⊚ f) = W.transport (W.transport A f) g := by
  have h := W.transport_isom ha hf i
  exact ((W.transport_isom h.right (mid.symm.trans h.on.tgt) j).comp h).transport_eq

end

/-! ## Order relation -/

theorem incl_bundle_on (A B) : W.incl A B :ₒ A ⟶ B := lift_on ..

@[simp, wt] theorem src_incl_bundle (A B) : (W.incl A B).src = A := (incl_bundle_on ..).src
@[simp, wt] theorem tgt_incl_bundle (A B) : (W.incl A B).tgt = B := (incl_bundle_on ..).tgt

theorem below (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : i :ₒ A ⟶ B) (e : W.η.arr i = (W.η.ob A).id) : W.Below A B :=
  ⟨W.integral ha hb hi e⟩

theorem incl_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : i :ₒ A ⟶ B) (e : W.η.arr i = (W.η.ob A).id) : W.incl A B = i :=
  W.lift_eq ha hb hi e

theorem incl_self (ha : W.Bundle A) : W.incl A A = A.id := W.lift_id ha

variable {W}

theorem Bundle.below (ha : W.Bundle A) : W.Below A A := ⟨W.integral_id ha⟩

@[simp] theorem below_self : W.Below A A ↔ W.Bundle A :=
  ⟨fun h => h.left, Bundle.below⟩

namespace Below

theorem eta (h : W.Below A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem r (h : W.Below A B) : W.r A = W.r B :=
  congrArg Ob.rk h.eta

theorem eta_incl (h : W.Below A B) :
    W.η.arr (W.incl A B) = (W.η.ob A).id :=
  h.eta_lift

theorem mono_incl (h : W.Below A B) : (W.incl A B).Mono :=
  h.mono_lift.mpr (mono_id _)

theorem d_le (h : W.Below A B) : W.d A ≤ W.d B :=
  h.toIntegral.d_le (iso_id _)

theorem eq_of_d [W.Strict] (h : W.Below A B) (d : W.d B ≤ W.d A) : A = B :=
  (h.isom (iso_id _) d).eq

theorem antisymm [W.Strict] (h : W.Below A B) (k : W.Below B A) : A = B :=
  h.eq_of_d k.d_le

theorem trans (h : W.Below A B) (k : W.Below B C) : W.Below A C := by
  have p := k.toIntegral.comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact ⟨p⟩

instance : Trans W.Below W.Below W.Below := ⟨trans⟩

theorem incl_incl (k : W.Below B C) (h : W.Below A B) :
    W.incl B C ⊚ W.incl A B = W.incl A C := by
  have p := k.lift_comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact p.symm

end Below

namespace Integral

theorem shrink (h : W.Integral B C f) (k : W.Below A B) :
    W.Integral A C f := by
  have p := h.comp k.toIntegral
  rwa [k.eta, comp_id h.on.src] at p

theorem grow (h : W.Integral A B f) (k : W.Below B C) :
    W.Integral A C f := by
  have p := k.toIntegral.comp h
  rwa [id_comp h.on.tgt] at p

theorem mono (h : W.Integral B C f) (k : W.Below A B) (l : W.Below C D) :
    W.Integral A D f :=
  (h.shrink k).grow l

theorem lift_incl (h : W.Integral B C f) (k : W.Below A B) :
    W.lift B C f ⊚ W.incl A B = W.lift A C f := by
  apply Eq.symm
  apply W.lift_eq k.left h.right (by wt)
  rwₒ [W.η.arr_compT, h.eta_lift, k.eta_incl, k.eta, comp_id h.on.src]

theorem incl_lift (h : W.Integral A B f) (k : W.Below B C) :
    W.incl B C ⊚ W.lift A B f = W.lift A C f := by
  have p := k.lift_comp h
  rw [id_comp h.on.tgt] at p
  exact p.symm

end Integral

/-! ## Comparing across isomorphisms -/

theorem Isom.below (h : W.Isom A B f) (k : W.Integral A C f) :
    W.Below B C := by
  have p := k.comp h.inv.toIntegral
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact ⟨p⟩

theorem Integral.below (h : W.Integral A C f) (k : W.Isom B C f) :
    W.Below A B := by
  have p := k.inv.toIntegral.comp h
  rw [k.iso.inv_comp, h.on.src] at p
  exact ⟨p⟩

theorem Isom.below_iff (h : W.Isom A B f) :
    W.Below B C ↔ W.Integral A C f :=
  ⟨h.toIntegral.grow, h.below⟩

theorem Isom.below_iff_left (h : W.Isom B C f) :
    W.Below A B ↔ W.Integral A C f :=
  ⟨h.toIntegral.shrink, fun k => k.below h⟩

theorem Isom.below_congr (h : W.Isom A B f) (k : W.Isom C D f) :
    W.Below A C ↔ W.Below B D :=
  k.below_iff_left.trans h.below_iff.symm

end OAI.NumberTheory.BSD.RADCOM.Coh
