module

public import OAI.NumberTheory.BSD.C03.Form.Join
public import OAI.NumberTheory.BSD.C03.Form.Shift

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace)

@[expose] public section

section Near

variable {X : A.G.Obj}

/-- Equivalence relation: bounded by shifts of each other. -/
def Near (L M : A.Form X) : Prop :=
  ∃ l u : ℝ, v.shift l M ≤ L ∧ L ≤ v.shift u M

namespace Near

variable {v} {L M N : A.Form X}

theorem refl (v : A.BarePlace) (L : A.Form X) : v.Near L L :=
  ⟨0,0,(v.shift_zero L).le, (v.shift_zero L).ge⟩

theorem symm (h : v.Near L M) : v.Near M L :=
  let ⟨_,_,hl,hu⟩ := h
  ⟨_,_, v.le_shift_iff.mp hu, v.shift_le_iff.mp hl⟩

theorem trans (h : v.Near L M) (g : v.Near M N) : v.Near L N := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨c,d,hc,hd⟩ := g
  refine ⟨a+c,b+d,?_,?_⟩
  · rw [v.shift_add]
    exact (v.shift_mono _ hc).trans ha
  · rw [v.shift_add]
    exact hb.trans (v.shift_mono _ hd)

theorem close (h : v.Near L M) : L.Close M :=
  let ⟨_,u,_,hu⟩ := h
  ⟨_, hu.trans (v.monotone_shift M (le_max_left u 0)), v.le_shift (le_max_right u 0) M⟩

theorem shift (h : v.Near L M) (t : ℝ) : v.Near (v.shift t L) M :=
  trans ⟨t,t,le_rfl,le_rfl⟩ h

theorem meet (h : v.Near L N) (g : v.Near M N) : v.Near (L.meet M) N := by
  have c := (h.trans g.symm).close
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨d,_,hd,_⟩ := g
  refine ⟨min a d,b,c.le_meet_iff.mpr ⟨?_,?_⟩,c.meet_le_left.trans hb⟩
  · exact (v.monotone_shift N (min_le_left _ _)).trans ha
  · exact (v.monotone_shift N (min_le_right _ _)).trans hd

theorem join (h : v.Near L N) (g : v.Near M N) : v.Near (L.join M) N := by
  have c := (h.trans g.symm).close
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨_,d,_,hd⟩ := g
  refine ⟨a,max b d,ha.trans c.le_join_left, Form.join_le ?_ ?_⟩
  · exact hb.trans (v.monotone_shift N (le_max_left _ _))
  · exact hd.trans (v.monotone_shift N (le_max_right _ _))

end Near
end Near

/-- A lattice on `B` at the place `v`. -/
structure Lat (B : A.Bundle) where
  form : A.Form B.fiber
  near : v.Near form B.form

namespace Lat

variable {v} {B D : A.Bundle}

@[ext] theorem ext {L M : v.Lat B} (h : L.form = M.form) : L = M := by
  cases L; cases M; cases h; rfl

abbrev bundle (L : v.Lat B) : A.Bundle := L.form.bundle

@[simp] theorem bundle_form (L : v.Lat B) : L.bundle.form = L.form :=
  L.form.bundle_form

@[simp] theorem bundle_rank (L : v.Lat B) : L.bundle.rank = B.rank :=
  rfl

theorem close (L M : v.Lat B) : L.form.Close M.form :=
  (L.near.trans M.near.symm).close

instance : Zero (v.Lat B) := ⟨⟨B.form, Near.refl v B.form⟩⟩

instance : Inhabited (v.Lat B) := ⟨0⟩

instance : PartialOrder (v.Lat B) where
  le L M := L.form ≤ M.form
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h g := ext (le_antisymm h g)

instance : Lattice (v.Lat B) where
  inf L M := ⟨L.form.meet M.form, L.near.meet M.near⟩
  inf_le_left L M := (close L M).meet_le_left
  inf_le_right L M := (close L M).meet_le_right
  le_inf _ L M h g := (close L M).le_meet_iff.mpr ⟨h,g⟩
  sup L M := ⟨L.form.join M.form, L.near.join M.near⟩
  le_sup_left L M := (close L M).le_join_left
  le_sup_right L M := (close L M).le_join_right
  sup_le _ _ _ h g := Form.join_le h g

@[simp] theorem form_zero : (0 : v.Lat B).form = B.form := rfl

theorem form_inf (L M : v.Lat B) : (L ⊓ M).form = L.form.meet M.form := rfl

theorem form_sup (L M : v.Lat B) : (L ⊔ M).form = L.form.join M.form := rfl

@[simp] theorem form_le (L M : v.Lat B) : L.form ≤ M.form ↔ L ≤ M := Iff.rfl

@[simp] theorem form_inj (L M : v.Lat B) : L.form = M.form ↔ L = M := ⟨ext, congrArg form⟩

instance : Len (v.Lat B) where
  len L := (L.form.mass - B.mass) / v.n

theorem len_def (L : v.Lat B) : len L = (L.form.mass - B.mass) / v.n := rfl

theorem mass_eq (L : v.Lat B) : L.form.mass = B.mass + v.n * len L := by
  rw [len_def, mul_div_cancel₀ _ v.n_ne_zero]
  abel

theorem strictMono_len : StrictMono (len : v.Lat B → ℝ) := by
  intro L M h
  rw [len_def, len_def]
  exact (div_lt_div_iff_of_pos_right v.n_pos).mpr
    ((sub_lt_sub_iff_right _).mpr (Form.mass_strictMono h))

instance : ValLat (v.Lat B) where
  len_mono := strictMono_len.monotone
  len_val L M := by
    simp only [len_def, form_inf, form_sup, ← add_div]
    congr 1
    linarith only [(close L M).mass_val]

instance : HeckeWeil.AR.Strict (v.Lat B) where
  strictMono_len := strictMono_len

instance : Shift (v.Lat B) where
  shift L t := ⟨v.shift t L.form, L.near.shift t⟩
  rate := B.rank

@[simp] theorem form_shift (L : v.Lat B) (t : ℝ) : (shift L t).form = v.shift t L.form := rfl

@[simp] theorem rate_eq : rate (v.Lat B) = B.rank := rfl

instance : Axis (v.Lat B) where
  rate_nonneg := B.rank_nonneg
  shift_zero L := ext (v.shift_zero L.form)
  shift_shift L s t := by
    apply ext
    rw [form_shift, form_shift, form_shift, v.shift_shift, add_comm]
  len_zero := by rw [len_def, form_zero, Bundle.form_mass, sub_self, zero_div]
  len_shift L t := by
    rw [len_def, len_def, form_shift, v.mass_shift, rate_eq]
    have := v.n_ne_zero
    unfold Bundle.rank
    field_simp
    ring

instance : ShiftLat (v.Lat B) where
  shift_mono s := fun _ _ h => v.shift_mono s h
  monotone_shift L := v.monotone_shift L.form

@[simp] theorem form_anchor (t : ℝ) :
    (anchor t : v.Lat B).form = v.shift t B.form := rfl

theorem capped (L : v.Lat B) : Capped L := L.near

/-- Integrality between modified bundles. -/
abbrev Integral (L : v.Lat B) (M : v.Lat D) (f : B.fiber ⟶ₒ D.fiber) : Prop :=
  L.form.Integral M.form f

theorem Integral.mono {L L' : v.Lat B} {M M' : v.Lat D} {f : B.fiber ⟶ₒ D.fiber}
    (h : L.Integral M f) (hl : L' ≤ L) (hm : M ≤ M') : L'.Integral M' f :=
  Form.Integral.mono h hl hm

@[simp] theorem integral_id (L M : v.Lat B) :
    L.Integral M B.fiber.id ↔ L ≤ M :=
  Iff.rfl

@[simp] theorem integral_zero_zero (f : B.fiber ⟶ₒ D.fiber) :
    (0 : v.Lat B).Integral (0 : v.Lat D) f ↔ B.Integral D f :=
  B.form_integral D f

@[simp] theorem integral_inf_iff (L : v.Lat B) (M M' : v.Lat D) (f : B.fiber ⟶ₒ D.fiber) :
    L.Integral (M ⊓ M') f ↔ L.Integral M f ∧ L.Integral M' f :=
  (close M M').integral_meet_iff

@[simp] theorem sup_integral_iff (L L' : v.Lat B) (M : v.Lat D) (f : B.fiber ⟶ₒ D.fiber) :
    (L ⊔ L').Integral M f ↔ L.Integral M f ∧ L'.Integral M f :=
  (close L L').join_integral_iff

@[simp] theorem integral_shift_shift (L : v.Lat B) (M : v.Lat D) (t : ℝ)
    (f : B.fiber ⟶ₒ D.fiber) :
    (shift L t).Integral (shift M t) f ↔ L.Integral M f :=
  v.integral_shift_shift_iff t

end Lat

/-- Constant lattice; synonym for `anchor` with more explicit type. -/
abbrev base (B : A.Bundle) (t : ℝ) : v.Lat B := anchor t

@[simp] theorem base_eq (B : A.Bundle) (t : ℝ) : v.base B t = anchor t := rfl

end
end OAI.NumberTheory.BSD.AC.BarePlace
