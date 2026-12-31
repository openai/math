module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import OAI.NumberTheory.Langlands.AdeleDiscrete

/-!
# The conductor formulation

Explicitly compare Relative.kernel with the directed intersection, using normal
cores so we need not choose Galois-stable conductors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative

open Langlands
open Langlands.GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] (g : Config F) (S : Finset Nat.Primes)

local instance : CompactSpace (Idele.finiteUnits g.E) :=
  isCompact_iff_compactSpace.mp (Idele.isCompact_finiteUnits _)

local instance : TotallyDisconnectedSpace (Idele.finiteUnits g.E) := by
  constructor
  intro s _ h x hx y hy
  apply Subtype.ext
  ext v
  cases v with
  | finite v =>
    let f (x : Idele.finiteUnits g.E) : v.Comp := (x.1 v.toPlace).val
    have hc : Continuous f := Units.continuous_val.comp
      ((Idele.eval v.toPlace).continuous.comp continuous_subtype_val)
    exact (h.image f hc.continuousOn).subsingleton ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
  | infinite v =>
    change (x.1 v.toPlace).val = (y.1 v.toPlace).val
    rw [(Idele.mem_finiteUnits.mp x.property).2, (Idele.mem_finiteUnits.mp y.property).2]

def off : ClosedSubgroup (Idele.finiteUnits g.E) :=
  ⟨(offUnits g S).comap (Idele.finiteUnits g.E).subtype,
    (Idele.isCompact_finiteUnitsOutside _).isClosed.preimage continuous_subtype_val⟩

/-- Finite-unit conductors supported above S, before symmetrization by conjugation. -/
abbrev Conductors :=
  {U : OpenSubgroup (Idele.finiteUnits g.E) // (off g S).toSubgroup ≤ U}

variable {g S}

def allC (g : Config F) (S : Finset Nat.Primes) : Conductors g S := ⟨⊤,le_top⟩

def bothC (U V : Conductors g S) : Conductors g S :=
  ⟨U.1 ⊓ V.1, le_inf U.2 V.2⟩

def ideles (U : Conductors g S) : Subgroup (Idele g.E) :=
  U.1.toSubgroup.map (Idele.finiteUnits g.E).subtype

lemma compact_ideles (U : Conductors g S) : IsCompact (ideles U : Set (Idele g.E)) :=
  U.1.isClosed.isCompact.image continuous_subtype_val

lemma offUnits_le (U : Conductors g S) : offUnits g S ≤ ideles U := by
  intro y hy
  exact ⟨⟨y,hy.1⟩, U.2 hy,rfl⟩

lemma ideles_mono : Monotone (ideles (g := g) (S := S)) :=
  fun _ _ h => Subgroup.map_mono h

lemma mem_off (y : Idele.finiteUnits g.E) (h : ∀ U : Conductors g S, y ∈ U.1) :
    y ∈ (off g S).toSubgroup := by
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open, Subgroup.mem_sInf]
  exact fun N hN => h ⟨⟨N,hN.1⟩, hN.2⟩

lemma exists_off (c : IdeleClass g.E)
    (h : ∀ U : Conductors g S, ∃ y ∈ ideles U, IdeleClass.mk g.E y = c) :
    ∃ y ∈ offUnits g S, IdeleClass.mk g.E y = c := by
  have : Nonempty (Conductors g S) := ⟨allC ..⟩
  let t (U : Conductors g S) := {y : Idele.finiteUnits g.E |
    y ∈ U.1 ∧ IdeleClass.mk g.E y.1 = c}
  have ht U : IsClosed (t U) := U.1.isClosed.inter
    (isClosed_eq ((IdeleClass.mk g.E).continuous.comp continuous_subtype_val) continuous_const)
  have hd : Directed (· ⊇ ·) t := fun U V => ⟨bothC U V,
    fun _ h => ⟨h.1.1,h.2⟩, fun _ h => ⟨h.1.2,h.2⟩⟩
  have hn U : (t U).Nonempty := by
    obtain ⟨_,⟨y,hy,rfl⟩,e⟩ := h U
    exact ⟨y,hy,e⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun U => (ht U).isCompact) ht
  rw [Set.mem_iInter] at hy
  exact ⟨y,mem_off y (fun U => (hy U).1), (hy (allC ..)).2⟩

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]

def level (U : Conductors g S) := (quiet g K (ideles U)).normalCore

lemma directed_level : Directed (· ≥ ·) (level (g := g) (S := S) K) := by
  have h : Monotone (level (g := g) (S := S) K) :=
    fun _ _ h => Subgroup.normalCore_mono (quiet_mono _ _ (ideles_mono h))
  intro U V
  exact ⟨bothC U V, h (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left),
    h (show U.1 ⊓ V.1 ≤ V.1 from inf_le_right)⟩

instance (U : Conductors g S) : (level K U).Normal := Subgroup.normalCore_normal _

lemma kernel_eq :
    kernel g K S = ⨅ U : Conductors g S, level K U := by
  refine le_antisymm (le_iInf fun U =>
    Subgroup.normalCore_mono (quiet_mono g K (offUnits_le U))) ?_
  intro x hx y
  rw [Subgroup.mem_iInf] at hx
  let z : KF K g.i := ⟨y*x*y⁻¹, quiet_le g K _ (hx (allC ..) y)⟩
  exact (mem_quiet g K _ z).mpr (exists_off _ (fun U => (mem_quiet g K _ z).mp (hx U y)))


lemma level_closed (U : Conductors g S) : IsClosed (level K U : Set K) :=
  core_closed _ _ (compact_ideles U)

variable {K}

omit [HasPicard K] in
lemma iInf_le_kernel {ι : Type} [Nonempty ι] (N : ι → Subgroup K)
    (hc : ∀ i, IsClosed (N i : Set K)) (hd : Directed (· ≥ ·) N) (q : LieQuotient K) :
    ⨅ i, N i ≤ q.kernel ↔ ∃ i, N i ≤ q.kernel := by
  refine ⟨fun h => ?_, fun ⟨i,hi⟩ => (iInf_le _ i).trans hi⟩
  obtain ⟨V,hV,hz⟩ := IsLie.nss_zpow q.G
  let s := (q.proj ⁻¹' interior V)ᶜ
  have hs : IsCompact s := (isOpen_interior.preimage q.proj.continuous).isClosed_compl.isCompact
  have sub : s ⊆ ⋃ i, (N i : Set K)ᶜ := by
    rw [← Set.compl_iInter, Set.compl_subset_compl]
    intro x hx
    show q.proj x ∈ interior V
    rw [(q.proj_eq_one x).mpr (h (Subgroup.mem_iInf.mpr (Set.mem_iInter.mp hx)))]
    exact mem_interior_iff_mem_nhds.mpr hV
  obtain ⟨i,hi⟩ := hs.elim_directed_cover _ (fun i => (hc i).isOpen_compl) sub (by
    intro i j
    obtain ⟨k,hk,hk'⟩ := hd i j
    exact ⟨k,Set.compl_subset_compl.mpr hk, Set.compl_subset_compl.mpr hk'⟩)
  refine ⟨i, fun x hx => (q.proj_eq_one x).mp (hz _ ?_)⟩
  intro n
  rw [← map_zpow]
  exact interior_subset ((Set.compl_subset_compl.mp hi) ((N i).zpow_mem hx n))

/-- Exact Lie subsystem after adjoining relative levels of g.E with conductors supported on S. -/
lemma le_kernel_iff (H : Subgroup K) (hc : IsClosed (H : Set K)) (q : LieQuotient K) :
    H ⊓ kernel g K S ≤ q.kernel ↔ ∃ U : Conductors g S, H ⊓ level K U ≤ q.kernel := by
  have : Nonempty (Conductors g S) := ⟨allC ..⟩
  rw [kernel_eq, inf_iInf]
  refine iInf_le_kernel _ (fun U => hc.inter (level_closed K U)) ?_ q
  intro U V
  obtain ⟨W,h,h'⟩ := directed_level K U V
  exact ⟨W,inf_le_inf_left _ h, inf_le_inf_left _ h'⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
