module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Page
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.PinFare

/-! # Nonnegative frequency space and finite-pole rooms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable {G : Type} [AddCommGroup G] {D : Desk}

/-- Lower charge zero. -/
def Dry (c : D.U) := ∀ x, D.lo x c = 0

namespace Dry

variable {c c' : D.U}

theorem sup (h : Dry c) (k : Dry c') : Dry (c ⊔ c') := fun x => by simp [h x,k x]
theorem add (h : Dry c) (k : Dry c') : Dry (c+c') := fun x => by simp [h x,k x]
theorem smul (r : ℝ) (h : Dry c) : Dry (r • c) := fun x => by simp [h x]
theorem zero : Dry (0:D.U) := fun _ => map_zero _
theorem top (x) : Dry (D.top x) := fun _ => D.lo_top ..
theorem fare (i P) : Dry (D.fare i P) := fun _ => rfl
theorem arch (i) : Dry (D.H i) := fun _ => rfl
theorem waste (p) : Dry (D.waste p) := D.lo_waste p

theorem gap {v : Pulse D.B G} {p s} (h : Dry c)
    (hv : v ∈ (D.div p).pulse G c s) : v ∈ D.gap p s :=
  ⟨_,hv,h _⟩

theorem div {v : Pulse D.B G} {p s} (h : Dry c)
    (hv : v ∈ D.page c) (g : v ∈ D.gap p s) :
    v ∈ (D.div p).pulse G c s := fold_gap g hv (h _).ge

theorem span (h : Dry c) (x) : D.span x c = D.roofline x c := by rw [span_eq,h x,add_zero]

end Dry

variable (D)

/-- Space of pulse elements with some dry page. -/
def hall : AddSubgroup (Pulse D.B G) where
  carrier := {v | ∃ c, Dry c ∧ v ∈ D.page c}
  zero_mem' := ⟨0,Dry.zero,AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨_,h,hv⟩ ⟨_,k,hw⟩
    exact ⟨_,h.sup k,AddSubgroup.add_mem _ (D.turn le_sup_left hv)
      (D.turn le_sup_right hw)⟩
  neg_mem' := by
    rintro _ ⟨_,h,hv⟩; exact ⟨_,h,AddSubgroup.neg_mem _ hv⟩

theorem hall_late (x) : D.hall (G := G) ≤ D.late x 0 := by
  rintro _ ⟨_,h,hv⟩; exact ⟨_,hv,by rw [h x,neg_zero]⟩

/-- Projection onto active pole. -/
def col (i : ℕ) : D.U →ₗ[ℝ] D.P where
  toFun c := c.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem col_poi (i d) : D.col i (poi i d) = d := by
  simp [col]
@[simp] theorem col_fare (i P) : D.col i (D.fare i P) = D.pin P := D.col_poi ..
@[simp] theorem col_H (i) : D.col i (D.H i) = D.pin Pin.H := D.col_poi ..

variable {D}

/-- Cost with only arch fee in column i, and dry. -/
structure Mist (i : ℕ) (c : D.U) : Prop where
  dry : Dry c
  pole : ∃ t : ℝ, D.col i c = t • D.pin Pin.H

/-- Dry, paying in column i at most d (modulo arch fee). -/
structure Pass (i : ℕ) (d : D.P) (c : D.U) : Prop where
  dry : Dry c
  pole : ∃ t : ℝ, D.col i c ≤ d+t • D.pin Pin.H

variable {i : ℕ} {c c' : D.U} {d : D.P}

namespace Mist

theorem add (h : Mist i c) (k : Mist i c') : Mist i (c+c') := by
  obtain ⟨r,hr⟩ := h.pole
  obtain ⟨s,hs⟩ := k.pole
  exact ⟨h.dry.add k.dry,r+s,by rw [map_add,hr,hs,add_smul]⟩

theorem smul (s : ℝ) (h : Mist i c) : Mist i (s • c) := by
  obtain ⟨r,hr⟩ := h.pole
  exact ⟨h.dry.smul _,s*r,by rw [map_smul,hr,smul_smul]⟩

private theorem of_zero (h : Dry c) (e : D.col i c = 0) : Mist i c :=
  ⟨h,0,by simp [e]⟩

theorem zero : Mist i (0:D.U) := of_zero Dry.zero (map_zero _)
theorem top (x) : Mist i (D.top x) := of_zero (.top _) rfl
theorem arch : Mist i (D.H i) := ⟨.arch _,1,by simp⟩

theorem haze (j) : Mist i (D.H j) := by
  by_cases h : j = i
  · subst j; exact arch
  exact of_zero (.arch _) (Finsupp.single_eq_of_ne (Ne.symm h))

theorem dress (j f) : Mist i (D.dress j f) := of_zero (fun _ => rfl) rfl

theorem waste (p) : Mist i (D.waste p) :=
  (((dress _ _).add ((haze _).smul _)).smul _).add ((haze _).smul _)

end Mist

theorem Pass.bump (h : Pass i d c) (k : Mist i c') : Pass i d (c+c') := by
  obtain ⟨r,hr⟩ := h.pole
  obtain ⟨s,hs⟩ := k.pole
  exact ⟨h.dry.add k.dry,r+s, by
    rw [map_add,hs,add_smul,← add_assoc]; exact add_le_add hr le_rfl⟩

theorem Pass.save (h : Pass i d c) (P : Pin) (s : ℝ) :
    Pass i (d-s • D.pin P) (c-s • D.fare i P) := by
  obtain ⟨r,hr⟩ := h.pole
  exact ⟨fun x => by simp [h.dry x],r,by
    rw [map_sub,map_smul,col_fare,sub_add_eq_add_sub]; exact sub_le_sub hr le_rfl⟩

theorem Dry.pass (h : Dry c) (i) : Pass i (D.col i c) c :=
  ⟨h,0,by simp⟩

/-- Pole bound on column i (modulo arch), in the hall. -/
def Room (i : ℕ) (d : D.P) (v : Pulse D.B G) :=
  ∃ c, Pass i d c ∧ v ∈ D.page c

theorem Room.hall {v : Pulse D.B G} (h : Room i d v) : v ∈ D.hall := by
  obtain ⟨_,h,hv⟩ := h
  exact ⟨_,h.dry,hv⟩

theorem Room.zero : Room i d (0 : Pulse D.B G) :=
  ⟨poi i d, ⟨fun _ => rfl,0,by simp⟩, AddSubgroup.zero_mem _⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
