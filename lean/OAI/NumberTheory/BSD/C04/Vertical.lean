module

public import OAI.NumberTheory.BSD.C02.Tape.Tint
public import OAI.NumberTheory.BSD.C02.Tape.Table
public import OAI.NumberTheory.BSD.C04.B.Complete.Contact
public import OAI.NumberTheory.ShaFiniteness.Spec.Lifts
public import OAI.NumberTheory.ShaFiniteness.Green.World

import OAI.NumberTheory.ShaFiniteness.Green.Height
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Vertical labels in a tint

A horizontal algebraic point `P`, defined over the tint field, has vertical
label `c.vert E P` at the tint; the inverse translation is the symmetric
equivalence. These labels are stable under color refinement. Contact is
unchanged on twisting the place. Moving the horizontal label and tint
simultaneously by the same Galois element (e.g. inverse Frobenius)
preserves the vertical label.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.Tint

/-- Convert horizontal labels to vertical on the specified tint. Canonical
on points defined over `c.F` (otherwise depends on chosen lift). -/
def vert (c : Tint) (E : Geo) : Pt ≃+ Pt :=
  E.auto (Spec.above c.g⁻¹)

variable {E : Geo} {P Q : Pt} {K F : NF} {c c' : Tint}

lemma auto_defined (K : NF) (s : AutC) :
    E.auto s P ∈ Defined E K.field ↔ P ∈ Defined E K.field := by
  simpa only [Ram.map_of_normal] using auto_mem_defined_map (E := E) (K := K.field) (P := P) s

section
variable (c : Tint)

@[simp] lemma vert_defined_iff :
    c.vert E P ∈ Defined E K.field ↔ P ∈ Defined E K.field :=
  auto_defined _ _

@[simp] lemma vert_symm_defined_iff :
    (c.vert E).symm P ∈ Defined E K.field ↔ P ∈ Defined E K.field := by
  rw [← c.vert_defined_iff, AddEquiv.apply_symm_apply]

lemma vert_defined (h : P ∈ Defined E K.field) : c.vert E P ∈ Defined E K.field :=
  c.vert_defined_iff.mpr h

lemma vert_symm_defined (h : P ∈ Defined E K.field) :
    (c.vert E).symm P ∈ Defined E K.field :=
  c.vert_symm_defined_iff.mpr h

@[simp] lemma vert_alg_iff :
    c.vert E P ∈ Algebraic E ↔ P ∈ Algebraic E := auto_mem_algebraic _

@[simp] lemma vert_symm_alg_iff :
    (c.vert E).symm P ∈ Algebraic E ↔ P ∈ Algebraic E := by
  rw [← c.vert_alg_iff, AddEquiv.apply_symm_apply]

lemma height_vert (h : P ∈ Algebraic E) :
    height E (c.vert E P) = height E P := height_auto _ h

lemma height_vert_symm (h : P ∈ Algebraic E) :
    height E ((c.vert E).symm P) = height E P := by
  rw [← c.height_vert (c.vert_symm_alg_iff.mpr h), AddEquiv.apply_symm_apply]
end

lemma covers_res (h : F ≤ K) {s : AutC} {g : K.Gal}
    (hs : Spec.Covers s g) : Spec.Covers s (NF.res h g) := by
  intro x
  rw [NF.coe_res]
  exact hs (NF.inclusion h x)

lemma vert_eq {s : AutC} (hs : Spec.Covers s c.g⁻¹)
    (hP : P ∈ Defined E c.F.field) : c.vert E P = E.auto s P :=
  (Spec.covers_above _).auto hs hP

lemma vert_symm_eq {s : AutC} (hs : Spec.Covers s c.g)
    (hP : P ∈ Defined E c.F.field) : (c.vert E).symm P = E.auto s P := by
  have h' := (Spec.covers_above c.g⁻¹).inv
  rw [inv_inv] at h'
  rw [vert, ← E.auto_inv]
  exact h'.auto hs hP

lemma vert_refine (h : c.F ≤ c'.F) (hc : NF.res h c'.g = c.g)
    (hP : P ∈ Defined E c.F.field) : c'.vert E P = c.vert E P := by
  have ha := covers_res h (Spec.covers_above c'.g⁻¹)
  rw [map_inv, hc] at ha
  exact (vert_eq ha hP).symm

lemma vert_symm_refine (h : c.F ≤ c'.F) (hc : NF.res h c'.g = c.g)
    (hP : P ∈ Defined E c.F.field) :
    (c'.vert E).symm P = (c.vert E).symm P := by
  rw [AddEquiv.symm_apply_eq, vert_refine h hc (c.vert_symm_defined hP),
    AddEquiv.apply_symm_apply]

lemma vert_color (h : c.F ≤ K) {g : K.Gal} (hg : g ∈ c.colors h)
    (hP : P ∈ Defined E c.F.field) :
    (Tint.mk K g).vert E P = c.vert E P :=
  vert_refine h ((c.mem_colors h g).mp hg) hP

lemma vert_symm_color (h : c.F ≤ K) {g : K.Gal} (hg : g ∈ c.colors h)
    (hP : P ∈ Defined E c.F.field) :
    ((Tint.mk K g).vert E).symm P = (c.vert E).symm P :=
  vert_symm_refine h ((c.mem_colors h g).mp hg) hP

lemma vert_act_lift (g : K.Gal) {s : AutC} {a : K.Gal}
    (hs : Spec.Covers s a) (hP : P ∈ Defined E K.field) :
    (Tint.mk K (a * g)).vert E (E.auto s P) = (Tint.mk K g).vert E P := by
  have h := (Spec.covers_above (a * g)⁻¹).mul hs
  rw [show (a * g)⁻¹ * a = g⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]] at h
  unfold vert
  rw [← E.auto_mul]
  exact h.auto (Spec.covers_above _) hP

lemma vert_act (a g : K.Gal) (hP : P ∈ Defined E K.field) :
    (Tint.mk K (a * g)).vert E (E.auto (Spec.above a) P) = (Tint.mk K g).vert E P :=
  vert_act_lift g (Spec.covers_above _) hP

lemma vert_symm_act (a g : K.Gal) (hP : P ∈ Defined E K.field) :
    ((Tint.mk K (a * g)).vert E).symm P =
      E.auto (Spec.above a) (((Tint.mk K g).vert E).symm P) := by
  rw [AddEquiv.symm_apply_eq, vert_act a g ((Tint.mk K g).vert_symm_defined hP),
    AddEquiv.apply_symm_apply]

/-! ## Contact -/

lemma contact_liftWorld (v : K.Pl) (hP : P ∈ Defined E K.field) (hQ : Q ∈ Defined E K.field) :
    contact E (liftWorld (.fin v)) P Q = contact E (.fin v.lift) P Q := by
  refine contact_congr ?_ hP hQ
  intro x hx
  change (liftWorld (.fin v)).v ((⟨x, hx⟩ : K) : ℂ) =
    (World.fin v.lift).v ((⟨x, hx⟩ : K) : ℂ)
  rw [← place_abs, place_liftWorld, World.v_fin, NF.Pl.lift_coe]
  rfl

lemma contact_vert (v : K.Pl) (g : K.Gal)
    (hP : P ∈ Defined E K.field) (hQ : Q ∈ Defined E K.field) :
    contact E (.fin (v.twist g).lift) ((Tint.mk K g).vert E P) ((Tint.mk K g).vert E Q) =
      contact E (.fin v.lift) P Q := by
  unfold vert
  rw [← contact_wact]
  refine contact_congr ?_ hP hQ
  intro x hx
  rw [v_wact, World.v_fin, World.v_fin]
  have he : (v.twist g).lift ((Spec.above g⁻¹) x) = v.lift x := by
    let a : K := ⟨x, hx⟩
    change (v.twist g).lift ((Spec.above g⁻¹) a) = v.lift a
    rw [Spec.covers_above g⁻¹ a, NF.Pl.lift_coe, NF.Pl.lift_coe]
    change v.2 (g (g.symm a)) = v.2 a
    rw [AlgEquiv.apply_symm_apply]
  exact congrArg _ he

lemma contact_vert_liftWorld (v : K.Pl) (g : K.Gal)
    (hP : P ∈ Defined E K.field) (hQ : Q ∈ Defined E K.field) :
    contact E (.fin (v.twist g).lift) ((Tint.mk K g).vert E P) ((Tint.mk K g).vert E Q) =
      contact E (liftWorld (.fin v)) P Q :=
  (contact_vert v g hP hQ).trans (contact_liftWorld v hP hQ).symm

lemma contact_vert_color (v : K.Pl) (h : c.F ≤ K) {g : K.Gal} (hg : g ∈ c.colors h)
    (hP : P ∈ Defined E c.F.field) (hQ : Q ∈ Defined E c.F.field) :
    contact E (.fin (v.twist g).lift) (c.vert E P) (c.vert E Q) =
      contact E (.fin v.lift) P Q := by
  rw [← vert_color h hg hP, ← vert_color h hg hQ]
  exact contact_vert v g (Defined.mono h hP) (Defined.mono h hQ)

lemma contact_vert_symm_color (v : K.Pl) (h : c.F ≤ K) {g : K.Gal} (hg : g ∈ c.colors h)
    (hP : P ∈ Defined E c.F.field) (hQ : Q ∈ Defined E c.F.field) :
    contact E (.fin v.lift) ((c.vert E).symm P) ((c.vert E).symm Q) =
      contact E (.fin (v.twist g).lift) P Q := by
  rw [← contact_vert_color v h hg (c.vert_symm_defined hP) (c.vert_symm_defined hQ),
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

variable (c : Tint) {p : Nat.Primes}

lemma contact_vert_zero (e : ℂ ≃+* Cp p)
    (h : ∀ e : ℂ ≃+* Cp p, contact E (.fin e) P Q = 0) :
    contact E (.fin e) (c.vert E P) (c.vert E Q) = 0 := by
  rw [vert, ← contact_wact]
  exact h _

lemma contact_vert_symm_zero (e : ℂ ≃+* Cp p)
    (h : ∀ e : ℂ ≃+* Cp p, contact E (.fin e) P Q = 0) :
    contact E (.fin e) ((c.vert E).symm P) ((c.vert E).symm Q) = 0 := by
  rw [vert, ← E.auto_inv, ← contact_wact]
  exact h _

end OAI.NumberTheory.BSD.Tint
