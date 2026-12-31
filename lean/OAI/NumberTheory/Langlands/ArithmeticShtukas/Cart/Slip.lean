module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Pattern.Lease

/-! # Room around a stamp -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Filter
open scoped Topology

variable {I : Type}

structure Pass (s : Station I) (m : I → Marker) : Prop where
  allowed : Allowed s.U s.K s.F (fun i => (m i).word)
  mark : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i)
  spare : RoleSpare s.U (fun i => (m i).word)

def Pass.Full (s : Station I) (m : I → Marker) :=
  ∀ A, Allowed s.U s.K s.F A → Spare s.U A → s.Before A (fun i => (m i).word)

variable {M : Machine I}

lemma pass_final {s : Station I} {a : Stamp M} (h : a.Final s) :
    Pass s a.mark ∧ Pass.Full s a.mark :=
  ⟨⟨h.1.allowed, h.1.mark, h.1.spare⟩, h.2⟩

namespace Pattern

variable {σ D ι : Type} [AddCommGroup D] (p : Pattern σ D)

abbrev marker (t : I → Print) : I → Marker := fun i => p.mark (t i)

structure Slip (e : Edict M D ι) (t : I → Print) : Prop where
  layout : p.Layout e t
  pass : Pass e.st (p.marker t)
  pos : ∀ᶠ i in e.st.U.f, 0 < (t i).value
  rate : Tendsto (fun i => e.st.unit (p.marker t) i / (t i).value) e.st.U.f (𝓝 1)

variable {p} {e : Edict M D ι} {t : I → Print} {x : ∀ i, Ink σ (M.R i)}

lemma Slip.scaled (h : p.Slip e t) (f : p.Funds e x) :
    (p.stamp t x).Scaled e.st 1 := by
  have a : Tendsto ((p.stamp t x).scale e.st) e.st.U.f (𝓝 1) := by
    apply h.rate.congr'
    filter_upwards [h.pos, f.valued] with i hi g
    change _ = _ * (M.bench i).rank ((x i).aux (t i).value⁻¹)
    rw [g _ (inv_nonneg.mpr hi.le), div_eq_mul_inv]
    rfl
  exact ⟨⟨h.pass.allowed, h.pass.mark, h.pass.spare, a.isBoundedUnder_le⟩, a⟩

lemma Slip.exact (l : p.Layout e t) (h : Pass e.st (p.marker t))
    (v : ∀ᶠ i in e.st.U.f, (t i).value = e.st.unit (p.marker t) i) :
    p.Slip e t := by
  refine ⟨l, h, v.mono (fun i hi => hi.symm ▸ (e.st.s i).unit_pos _), ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [v] with i hi
  rw [hi, div_self]
  exact ((e.st.s i).unit_pos _).ne'

end Pattern
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
