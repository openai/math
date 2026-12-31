module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Reader
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.OnAir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Generated

/-! # Keyboard action on the generated family -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
variable (D)

abbrev leaves (G : Coef) := D.B.generated D.E G

abbrev putLeaf (G) := (D.leaves G).subtype.toAddMonoidHom

variable {G G' : Coef} {i j : ℕ}

theorem mem_leaf {c} {v : Pulse D.B G} :
    v ∈ D.B.slot D.E G c ↔ v ∈ D.page c :=
  D.B.mem_slot D.closed

theorem reader (G : Coef) : Reader D G (D.putLeaf G) where
  into v := by
    obtain ⟨d,h⟩ := (D.B.mem_generated D.E D.closed).mp v.prop
    exact ⟨(d,0),rfl,D.mem_leaf.mp h⟩
  back := by
    rintro v ⟨d,t⟩ (hc : t = 0) hv
    subst t
    exact ⟨⟨_,D.B.slot_le_generated D.E d (D.mem_leaf.mpr hv)⟩,rfl⟩
  injective := Subtype.val_injective

theorem shift_map (f : G →+ G') :
    Shift (D := D) (G := G) (H := G')
      (Color.mapLinear D.E D.B.quiet f).toAddMonoidHom where
  page hv := D.mem_leaf.mp (Shape.map_mem_slot f (D.mem_leaf.mpr hv))
  div {p} _ _ _ hv :=
    (D.div_ok p).mem_slot.mp (Shape.map_mem_slot f ((D.div_ok p).mem_slot.mpr hv))

theorem over (G) :
    Reader.Over (D := D) (G := G) (D.putLeaf G) := by
  intro x
  let f : Pulse D.B G →+ Pulse D.B G :=
    ⟨⟨fun v => x • v,smul_zero x⟩,smul_add x⟩
  refine ⟨f,⟨?_,?_⟩,fun _ => rfl⟩
  · exact fun hv => D.mem_leaf.mp (Submodule.smul_mem _ x (D.mem_leaf.mpr hv))
  · intro p c s v hv
    exact (D.div_ok p).mem_slot.mp (Submodule.smul_mem _ x ((D.div_ok p).mem_slot.mpr hv))

def run (i) (G) : D.keyboard i →+* Module.End D.E.R (D.leaves G) :=
  (D.reader G).play (D.over G)

theorem run_comm [D.Cursor] [D.Mobile] (hne : i ≠ j) (a b) :
    Commute (D.run i G a) (D.run j G b) :=
  LinearMap.ext ((D.reader G).comm hne a b)

theorem run_map (a) (f : G →+ G') :
    (D.B.genMap D.E f).comp (D.run i G a) =
      (D.run i G' a).comp (D.B.genMap D.E f) :=
  LinearMap.ext fun v =>
    ((D.reader G).transfer (D.reader G') (D.shift_map f)
      (D.B.genMap D.E f) (fun _ => rfl) a v).symm

abbrev interpret (G) := (D.reader G).read

variable {D} {a : D.keyboard i}

theorem run_action {A} (h : Plays a A) (v : D.leaves G) :
    D.interpret G (D.run i G a v) = A G (D.interpret G v) :=
  (D.reader G).action h v

theorem run_pay {P} (h : paidAt a P) {c} (hc : D.Bound c)
    {v : D.leaves G} (hv : v.val ∈ D.page c) :
    (D.run i G a v).val ∈ D.page (c + D.fare i P) :=
  (D.reader G).pay h hc hv

theorem run_slot {P} (h : paidAt a P) {d}
    {v : D.leaves G} (hv : v.val ∈ D.B.slot D.E G (d,0)) :
    (D.run i G a v).val ∈ D.B.slot D.E G (d + Finsupp.single i (D.pin P),0) := by
  have he : (d,0) + D.fare i P = (d + Finsupp.single i (D.pin P),0) :=
    Prod.ext rfl (zero_add 0)
  rw [D.mem_leaf,← he]
  exact run_pay (c := (d,0)) (v := v) h rfl (D.mem_leaf.mp hv)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
