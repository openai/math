module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.RoomForm

/-! # Extending bare folios -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


variable {G : Type} [Group G] [TopologicalSpace G]

open LAG

namespace Display
variable {D : Display ι G}
variable (f : D.Framed .weighted)
variable {Z : Type} (z : Z → G) (c : ∀ t g, Commute (z t) g)
variable (gen : ∀ g, ∃ t h, D.Dark h ∧ g = z t * h)

variable [CompactAPI]

variable {w : Window ι}
include f c gen
lemma restore_max (hw : w.Good) {H : Subgroup w.Room} (h : w.MaxForm .bare H) :
    ∃ L, w.MaxForm .weighted L ∧ H ≤ L ∧
      ∀ x, x ∈ L ↔ ∃ t y, y ∈ H ∧ x = D.pack w (z t) * y := by
  have m := f w hw
  obtain ⟨u,mu,e⟩ := m.conjugates h.le_mono h.compact
  let a := (MulAut.conj u⁻¹).toMonoidHom
  let L := (D.pack w).range.map a
  have undo x : a (u*x*u⁻¹) = x := by simp [a,mul_assoc]
  have ml : w.MaxForm .weighted L := by
    apply m.map a ((regular_const.mul regular_id).mul regular_const)
    apply le_antisymm
    · rintro _ ⟨x,mx,rfl⟩
      exact mul_mem (mul_mem (inv_mem mu) mx) (inv_mem (inv_mem mu))
    · intro x mx
      exact ⟨_,mul_mem (mul_mem mu mx) (inv_mem mu),undo x⟩
  have le : H ≤ L := fun x mx => ⟨_,e x mx,undo x⟩
  have val t : a (D.pack w (z t)) = D.pack w (z t) := by
    have comm : u * D.pack w (z t) = D.pack w (z t) * u := by
      rw [← SetLike.mem_coe, ← m.closure] at mu
      refine Regular.eqOn_zClosure (regular_id.mul regular_const)
        (regular_const.mul regular_id) ?_ mu
      rintro _ ⟨g,rfl⟩
      exact ((c t g).symm.map (D.pack w)).eq
    simpa only [comm,mul_inv_cancel_right] using undo (D.pack w (z t))
  refine ⟨L,ml,le,fun x => ⟨?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := hw.exists_cyclo
    have bk := ml.bare hi
    have k : L ⊓ w.kernel i ≤ H := by
      refine h.2 bk.1 (le_inf le (h.le.trans ?_))
      rw [host_bare hi]
      exact inf_le_right
    rintro ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨t,g,d,rfl⟩ := gen g
    rw [map_mul,map_mul]
    refine ⟨t,_,k ⟨⟨_,⟨g,rfl⟩,rfl⟩,?_⟩,congrArg (· * _) (val t)⟩
    have q : D.pack w g i = 1 := d _ hi
    change (u i)⁻¹ * D.pack w g i * ((u i)⁻¹)⁻¹ = 1
    rw [q,mul_one,mul_inv_cancel]
  · rintro ⟨t,y,my,rfl⟩
    exact L.mul_mem ⟨_,⟨_,rfl⟩,val t⟩ (le my)

lemma restore_folio (P : Folio ι .bare) :
    ∃ Q : Folio ι .weighted, ∀ w h, P.H w h ≤ Q.H w h := by
  choose H m l r using fun w h => restore_max f z c gen h (P.form w h)
  refine ⟨⟨H,m,?_⟩,l⟩
  intro _ _ w h i hi hi' x mx
  obtain ⟨t,y,my,rfl⟩ := (r w h x).mp mx
  exact (r _ hi' _).mpr ⟨t,_,P.restrict w h i hi hi' y my,rfl⟩
