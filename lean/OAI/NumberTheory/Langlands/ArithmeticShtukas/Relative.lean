module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hushing
public import OAI.NumberTheory.Langlands.DonorLaws
import OAI.NumberTheory.Langlands.AdeleDiscrete

/-!
# Relative levels

`Relative.kernel` is the compact kernel seen by retaining g.E and reading its Picard image
modulo finite units off S (all conjugates). Thus one may adjoin it to a Lie level to
implement axes:subtotal. We formulate directly as a compact quotient.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative

open GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]

def places (S : Finset Nat.Primes) : Set (Place g.E) :=
  {v | ∃ w : FinPlace g.E, w.p ∈ S ∧ v = w}

noncomputable section

def offUnits (S : Finset Nat.Primes) : Subgroup (Idele g.E) :=
  Idele.finiteUnitsOutside (places g S)

variable {S : Finset Nat.Primes}

lemma mem_offUnits (y : Idele g.E) :
    y ∈ offUnits g S ↔ y ∈ Idele.finiteUnits g.E ∧
      ∀ v : FinPlace g.E, v.p ∈ S → y v.toPlace = 1 := by
  constructor
  · exact fun ⟨hy,hz⟩ => ⟨hy,fun v hv => hz v (not_not.mpr ⟨v,hv,rfl⟩)⟩
  · rintro ⟨hy,hz⟩
    refine ⟨hy, fun v hv => ?_⟩
    obtain ⟨w,hw,rfl⟩ := not_not.mp hv
    exact hz w hw

def quiet (H : Subgroup (Idele g.E)) : Subgroup K :=
  (((H.map (IdeleClass.mk g.E)).comap
    ((picard K g.i).comp (ContinuousMonoidHom.inr _ _)).toMonoidHom)).map (KF.subtype K g.i)

lemma quiet_le (H) : quiet g K H ≤ KF K g.i := by
  rintro _ ⟨x,-,rfl⟩
  exact x.property

lemma mem_quiet (H) (x : KF K g.i) :
    (x : K) ∈ quiet g K H ↔ ∃ y ∈ H, IdeleClass.mk g.E y = picard K g.i (1, x) := by
  constructor
  · rintro ⟨z,hz,e⟩
    exact Subtype.ext e ▸ (show ∃ y ∈ H, IdeleClass.mk g.E y = picard K g.i (1,z) from hz)
  · exact fun h => ⟨x,h,rfl⟩

def kernel (S : Finset Nat.Primes) : Subgroup K :=
  (quiet g K (offUnits g S)).normalCore

lemma quiet_mono : Monotone (quiet g K) :=
  fun _ _ h => Subgroup.map_mono (Subgroup.comap_mono (Subgroup.map_mono h))

lemma anti : Antitone (kernel g K) := by
  intro S T h
  refine Subgroup.normalCore_mono (quiet_mono _ _ ?_)
  intro x hx
  rw [mem_offUnits] at hx ⊢
  exact ⟨hx.1, fun v hv => hx.2 v (h hv)⟩

instance : (kernel g K S).Normal := Subgroup.normalCore_normal _

lemma quiet_closed {H : Subgroup (Idele g.E)} (h : IsCompact (H : Set (Idele g.E))) : IsClosed (quiet g K H : Set K) := by
  let f := (picard K g.i).comp (ContinuousMonoidHom.inr _ _)
  exact (((h.image (IdeleClass.mk g.E).continuous).isClosed.preimage
      f.continuous).isCompact.image (KF.subtype K g.i).continuous).isClosed

lemma core_closed {H : Subgroup (Idele g.E)} (h : IsCompact (H : Set (Idele g.E))) :
    IsClosed ((quiet g K H).normalCore : Set K) := by
  change IsClosed {x | ∀ y : K, y*x*y⁻¹ ∈ quiet g K H}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => (quiet_closed _ _ h).preimage
    (show Continuous fun x => i*x*i⁻¹ from (continuous_const.mul continuous_id).mul continuous_const)

lemma closed : IsClosed (kernel g K S : Set K) :=
  core_closed _ _ (Idele.isCompact_finiteUnitsOutside _)

lemma good [Evaluators K] [Hushed K] (s : g.S₀ ⊆ S) : subtotal K S ≤ kernel g K S := by
  refine Subgroup.normal_le_normalCore.mpr ?_
  intro x hx
  let z : KF K g.i := ⟨x,Hushed.small g s hx⟩
  obtain ⟨y,a,b,c⟩ := Hushed.units g s z hx
  exact (mem_quiet g K _ z).mpr ⟨y,(mem_offUnits _ _).mpr ⟨a,b⟩,c⟩

lemma small : kernel g K S ≤ KF K g.i :=
  (Subgroup.normalCore_le _).trans (quiet_le ..)

lemma units (x : KF K g.i) (hx : (x : K) ∈ kernel g K S) :
    ∃ y ∈ Idele.finiteUnits g.E,
      (∀ v : FinPlace g.E, v.p ∈ S → y v.toPlace = 1) ∧
      IdeleClass.mk g.E y = picard K g.i (1, x) := by
  obtain ⟨y,hy,c⟩ := (mem_quiet g K _ x).mp (Subgroup.normalCore_le _ hx)
  obtain ⟨a,b⟩ := (mem_offUnits _ _).mp hy
  exact ⟨y,a,b,c⟩

variable [Evaluators K]

/-- A choice of Lie levels retaining g.E. When S contains our seed exceptions,
it contains all exceptions to goodness at the chosen level as well. -/
structure Stair where
  level : Finset Nat.Primes → LieQuotient K
  mono : Monotone level
  cofinal : ∀ q, ∃ S, q ≤ level S
  split (S : Finset Nat.Primes) : (level S).kernel ≤ KF K g.i
  good {S : Finset Nat.Primes} : g.S₀ ⊆ S → subtotal K S ≤ (level S).kernel

namespace Stair

variable {g K} (a : Stair g K)

/-- Implementing permitted subtotals as a cofinal family, on and after the seed. -/
def permitted (S : Finset Nat.Primes) : Subgroup K :=
  if g.S₀ ⊆ S then (a.level S).kernel ⊓ kernel g K S else ⊤

lemma value (s : g.S₀ ⊆ S) :
    a.permitted S = (a.level S).kernel ⊓ kernel g K S := ite_eq_left s

lemma le_relative (s : g.S₀ ⊆ S) : a.permitted S ≤ kernel g K S := by
  rw [a.value s]; exact inf_le_right

lemma permitted_anti : Antitone a.permitted := by
  intro S T h
  by_cases s : g.S₀ ⊆ S
  · rw [a.value s, a.value (s.trans h)]
    exact inf_le_inf (LieQuotient.le_iff.mp (a.mono h)) (anti g K h)
  · simp [permitted, s]

instance : (a.permitted S).Normal := by
  unfold permitted
  split <;> infer_instance

lemma permitted_closed : IsClosed (a.permitted S : Set K) := by
  unfold permitted
  split
  · exact (a.level S).isClosed_kernel.inter (closed g K)
  · exact isClosed_univ

lemma permitted_good [Hushed K] : subtotal K S ≤ a.permitted S := by
  unfold permitted
  split
  · rename_i s
    exact le_inf (a.good s) (Relative.good _ _ s)
  · exact le_top

lemma permitted_cofinal (q : LieQuotient K) : ∃ S, a.permitted S ≤ q.kernel := by
  obtain ⟨S, h⟩ := a.cofinal q
  refine ⟨S ∪ g.S₀, ?_⟩
  rw [a.value Finset.subset_union_right]
  exact inf_le_left.trans (LieQuotient.le_iff.mp (h.trans (a.mono Finset.subset_union_left)))

end Stair
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
