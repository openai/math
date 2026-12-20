module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleChern
import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Sections
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Divisor class versus first Chern class (finite level)
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors

variable {X : Scheme.{0}}


private lemma frame {I : X.IdealSheafData} (h : I.IsCartier)
    (f : Fin 1 → Γ(X,⊤)) (hf : Cuts f I)
    {L : X.Line} {s : X.Raw} (hs : L.Reg s)
    (hI : ∀ x, I.stalk x = Ideal.span {s x}) :
    ∃ v : X.Rawˣ, L.Reg v.val ∧ ∀ i, s = raw X (f i) * v.val := by
  let a := raw X (f default)
  have span (x) : I.stalk x = Ideal.span {a x} := by
    rw [hf x, Set.range_unique]; rfl
  have hr (x) : a x ∈ (X.Os x)⁰ := (h.principal x).of_le_span (span x).le
  choose u hu eq using fun x =>
    exists_unit_of_span_eq (hr x) ((span x).symm.trans (hI x))
  have e : a * u = s := by rw [mul_comm]; exact funext eq
  refine ⟨(Pi.isUnit_iff.mpr hu).unit, (raw_reg_one (f default)).div hr ?_, fun i => ?_⟩
  · change ((1 : X.Line)*L).Reg (a * u)
    rwa [one_mul,e]
  · rw [Subsingleton.elim i default]; exact e.symm


public lemma cl_prime_one {k : Type} [Field k] [IsAlgClosed k]
    [LocalEtaleClass] {n : ℕ} (z : KummerRoot n k)
    (X : SchFT k) [Smooth X.π] {x : X.X}
    (hx : Order.coheight x = 1) (h : (pointIdeal x).IsCartier)
    {L : X.X.Line} {s : X.X.Raw} (hs : L.Reg s)
    (hI : ∀ t, (pointIdeal x).stalk t = Ideal.span {s t}) :
    etale.cl z X 1 (.prime x (by simpa using hx)) = etale.c1 z X L := by
  have hr : Order.coheight x = (1 : ℕ) := by simpa
  have hs' : ∀ _ : Fin 1, L.Reg s := fun _ => hs
  have hcommon : common (fun _ : Fin 1 => s) ⊆ closure {x} := by
    intro t ht
    have hz : t ∉ X.X.unitOpen s := Set.mem_iInter.mp ht 0
    have : t ∈ (pointIdeal x).support := by
      rwa [mem_support_iff_stalk_ne_top,hI,Ne,Ideal.span_singleton_eq_top,← hs.mem_unitOpen]
    rwa [support_pointIdeal] at this
  have e : EtaleSupport.sections (z.sp.pull X.π) L _ hcommon = etale.supported z X 1 x := by
    rw [← etale.normalized_iff z X _ _ hr]
    intro U j _ I _ e f hf hl
    obtain rfl : (pointIdeal x).comap j = I := by
      have := Smooth.isReduced (I.subschemeι ≫ j ≫ X.π)
      rw [pointIdeal, comap_vanishingIdeal_of_open]
      exact (congrArg vanishingIdeal (SetLike.coe_injective e.symm)).trans
        (vanishingIdeal_support_of_reduced I)

    obtain ⟨v,hv,ev⟩ := frame (h.comap j) f hf (hs.pull j) (by
      intro t; rw [stalk_comap,hI,Ideal.map_span,Set.image_singleton]; rfl)
    rw [pull_sections _ hs' j f v hv ev _ _ hl.le, ← KummerRoot.pull_comp]
  rw [etale.cl_prime, ← e, forget_sections X _ _ hs']
  exact Coh.pow_one _ _ _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
