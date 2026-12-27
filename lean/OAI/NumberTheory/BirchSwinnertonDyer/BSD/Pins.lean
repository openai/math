module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ordinary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-! Window and sector pins.

A window of valuation duration d at p is given by the pin having
height `d * log p` on places over p. Sectors restrict to a clopen subset
of those places. These define cuts on twists with any pole type receiving
ordinary poles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set TopologicalSpace Filter

namespace BSD
open P2 P3 Common.Hodge SharedCat

variable {p : Nat.Primes}

namespace P3.PhasePlace

/-- The chosen reading of algebraic numbers into Cp over a place. -/
def read (w : PhasePlace p) : Qbar →+* Cp p :=
  (algebraMap (PadicAlgCl p) (Cp p)).comp
    ((ratPlace p).prolong.toRingHom.comp (transport w)⁻¹.toRingHom)

theorem read_apply (w : PhasePlace p) (x : Qbar) : w.read x =
    algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong ((transport w)⁻¹ x)) := rfl

@[simp] theorem norm_read (w : PhasePlace p) (x : Qbar) :
    ‖w.read x‖ = w.1.abs x := by
  rw [read_apply, norm_algebraMap']
  simpa using (Phase.place_abs (p := p) ⟨0, w.transport⟩ x).symm


theorem isLocallyConstant_apply (x : Qbar) : IsLocallyConstant (fun g : GQ => g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h : ∀ᶠ u in nhds g, (g⁻¹ * u) • x = x := by
    exact (continuous_const.mul continuous_id').continuousAt
      ((stabilizer_isOpen_of_isIntegral (K := ℚ) x).mem_nhds (by simp))
  simpa only [Filter.EventuallyEq, mul_smul, inv_smul_eq_iff] using! h

theorem isLocallyConstant_read (x : Qbar) :
    IsLocallyConstant (fun w : PhasePlace p => w.read x) :=
  ((isLocallyConstant_apply x).comp_continuous continuous_transport.inv).comp
    (fun y => algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong y))

attribute [local instance] PhasePlace.compactSpace

/-- Clopen places are from a finite level. -/
theorem exists_level (s : Clopens (PhasePlace p)) :
    ∃ F, ∀ u v : PhasePlace p, u.val.res F = v.val.res F → u ∈ s → v ∈ s := by
  let U (F : Level) : Set (PhasePlace p × PhasePlace p) :=
    {x | x.1.val.res F ≠ x.2.val.res F}
  have hU : Monotone U := by
    intro F G h _ hx e
    apply hx
    simpa using congrArg (Level.below h) e
  have K := s.isClosed.isCompact.prod (sᶜ).isClosed.isCompact
  refine Exists.elim (K.elim_directed_cover U ?_ ?_ hU.directed_le)
    (fun F hF => ⟨F, fun u v e hu => by_contra fun hv => @hF (u,v) ⟨hu,hv⟩ e⟩)
  · intro F
    apply isOpen_ne_fun <;>
      exact (AbsPlace.continuous_res _).comp (continuous_subtype_val.comp (by fun_prop))

  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    refine mem_iUnion.mpr (not_forall.mp ?_)
    exact fun h => hv (Subtype.ext (AbsPlace.ext h) ▸ hu)

end P3.PhasePlace

open scoped Classical
namespace P2.Pole

private def box (s : Clopens (PhasePlace p)) (d : ℝ) (w : AbsPlace) :=
  if h : w.base = .finite (ratPlace p) then
    if (⟨w,h⟩ : PhasePlace p) ∈ s then d * Real.log p else 0
  else 0

private theorem generated_box (s : Clopens (PhasePlace p)) (d : ℝ) :
    Generated (Sum.elim (box s d) 0) := by
  let := PhasePlace.compactSpace p
  obtain ⟨F,h⟩ := PhasePlace.exists_level s
  have hc := s.isClosed.isCompact.image ((AbsPlace.continuous_res F).comp continuous_subtype_val)
  let v := hc.finite_of_discrete.toFinset
  let a := (d * Real.log p) • ∑ w ∈ v, (Cell.place F w).pole
  suffices a.toFun = Sum.elim (box s d) 0 from this ▸ a.generated
  funext z
  cases z with
  | inr t => simp [a]
  | inl z =>
    simp [a, Cell.place_pole_inl, v]
    split
    · next hz =>
        obtain ⟨w,⟨hw,hw'⟩,e⟩ := hz
        have hz : z.base = .finite (ratPlace p) := by rw [← z.below F, ← e, w.below F, hw]
        simp [box, hz, h ⟨w,hw⟩ ⟨z,hz⟩ e hw']
    · next h =>
        unfold box
        split_ifs with hz hz' <;> try rfl
        exact (h ⟨z,⟨hz,hz'⟩,rfl⟩).elim

/-- Height on a sector, parametrized in valuation units. -/
@[no_expose] def wsector (s : Clopens (PhasePlace p)) : ℝ →+o Pole where
  toFun d := ⟨_, generated_box s d⟩
  map_zero' := by
    ext z
    cases z <;> simp [box]
  map_add' d e := by
    ext z
    cases z <;> simp [box]
    split_ifs <;> simp [add_mul]
  monotone' := by
    intro d e h z
    cases z <;> simp [box]
    split_ifs <;> try exact le_rfl
    exact mul_le_mul_of_nonneg_right h (Phase.period_pos p).le
/-- Uniform height on the places over p. -/
def window (p : Nat.Primes) : ℝ →+o Pole := wsector (p := p) ⊤

variable (s : Clopens (PhasePlace p)) (d : ℝ)

theorem wsector_inl (w : AbsPlace) : wsector s d (.inl w) =
    if h : w.base = .finite (ratPlace p) then
      if (⟨w,h⟩ : PhasePlace p) ∈ s then d * Real.log p else 0
    else 0 := by rfl

theorem wsector_val (w : PhasePlace p) : wsector s d (.inl w.1) =
    if w ∈ s then d * Real.log p else 0 := by rw [wsector_inl, _root_.dite_eq_left w.2]

@[simp] theorem wsector_inr (t) : wsector s d (.inr t) = 0 := by rfl

@[simp] theorem wsector_top (p : Nat.Primes) : wsector (p := p) ⊤ = window p := rfl

theorem window_inl (p : Nat.Primes) (d : ℝ) (w : AbsPlace) : window p d (.inl w) =
    if w.base = .finite (ratPlace p) then d * Real.log p else 0 := by
  rw [window, wsector_inl]
  split_ifs with _ h <;> try rfl
  exact (h trivial).elim

@[simp] theorem window_inr (p : Nat.Primes) (d : ℝ) (t) : window p d (.inr t) = 0 := by rfl

theorem window_eq (p : Nat.Primes) (d : ℝ) :
    window p d = (d * Real.log p) • atBase (.finite (ratPlace p)) := by
  ext z
  cases z <;> simp [window_inl, atBase_inl]

@[simp] theorem wsector_bot (p : Nat.Primes) (d : ℝ) : wsector (p := p) ⊥ d = 0 := by
  ext z
  cases z <;> simp [wsector_inl]
  exact fun _ h => False.elim h

theorem wsector_mono {d : ℝ} (hd : 0 ≤ d) : Monotone (fun s : Clopens (PhasePlace p) => wsector s d) := by
  intro s t h z
  cases z <;> simp [wsector_inl]
  split_ifs with _ hs ht <;> try exact le_rfl
  · exact (ht (h hs)).elim
  · exact mul_nonneg hd (Phase.period_pos p).le

theorem wsector_le_window (hd : 0 ≤ d) : wsector s d ≤ window p d :=
  wsector_mono hd le_top

theorem wsector_compl : wsector sᶜ d = window p d - wsector s d := by
  ext z
  cases z <;> simp [window_inl, wsector_inl]
  have (w : PhasePlace p) : w ∈ sᶜ ↔ w ∉ s := Iff.rfl
  simp only [this]
  split_ifs <;> simp

end P2.Pole

namespace P3

open scoped Cut

variable {I P S : Type*} [AddCommGroup P] [PartialOrder P]
  [IsOrderedAddMonoid P] [HasOrdinary P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
  (s : Clopens (PhasePlace p)) (i : I) (d : NNReal)

/-- Cut at axis i given by a sector of the indicated valuation duration. -/
def wsector : NNReal →+o Cut (Twist I P S) :=
  let f : ℝ →+o Twist I P S := (Twist.unaryHom i).comp ((ordinary P).comp (Pole.wsector s))
  { toFun d := ⟨f d, _root_.map_nonneg f d.2⟩
    map_zero' := Subtype.ext (_root_.map_zero f)
    map_add' a b := Subtype.ext (map_add f a.val b.val)
    monotone' := fun _ _ h => f.monotone' h }

/-- Cut at axis i given by a window of the indicated valuation duration. -/
def window (p : Nat.Primes) (i : I) : NNReal →+o Cut (Twist I P S) :=
  wsector (p := p) ⊤ i

theorem coe_wsector :
    (wsector s i d : Cut (Twist I P S)).val = .unary i (ordinary P (Pole.wsector s d)) := rfl

theorem coe_window (p : Nat.Primes) (i : I) (d : NNReal) :
    (window p i d : Cut (Twist I P S)).val = .unary i (ordinary P (Pole.window p d)) := rfl

@[simp] theorem wsector_top (p : Nat.Primes) (i : I) :
    wsector (p := p) (P := P) (S := S) ⊤ i = window p i := rfl

@[simp] theorem wsector_bot (p : Nat.Primes) (i : I) (d : NNReal) :
    wsector (p := p) (P := P) (S := S) ⊥ i d = 0 := by
  ext : 1
  simp [coe_wsector]
theorem wsector_mono : Monotone (fun s : Clopens (PhasePlace p) =>
    wsector (P := P) (S := S) s i d) :=
  fun _ _ h => (Twist.unaryHom i).monotone'
    ((ordinary P).monotone' (Pole.wsector_mono d.coe_nonneg h))

theorem wsector_le_window :
    wsector (P := P) (S := S) s i d ≤ window p i d :=
  wsector_mono i d le_top

theorem wsector_add_compl :
    wsector (P := P) (S := S) s i d + wsector sᶜ i d = window p i d := by
  ext : 1
  simp [coe_wsector, coe_window, Pole.wsector_compl]

end P3
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
