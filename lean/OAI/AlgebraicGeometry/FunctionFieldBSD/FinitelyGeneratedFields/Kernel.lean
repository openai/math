module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Continuity
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Span
import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Divisor
import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Cartier
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Kernel of generic restriction
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations Function
open OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

section Support

variable {X : Scheme.{0}} [IrreducibleSpace X]

public lemma coheight_pos (U : X.Opens) (hne : (U : Set X).Nonempty)
    {x : X} (hx : x ∉ U) : (1 : ℕ) ≤ Order.coheight x := by
  obtain ⟨y,hy⟩ := hne
  have lt : x < genericPoint X :=
    lt_of_le_not_ge (genericPoint_specializes x) fun h =>
      hx ((show x ⤳ genericPoint X from h).trans (genericPoint_specializes y) |>.mem_open U.2 hy)
  simpa using (show 1 ≤ Order.coheight x from
    (le_add_self).trans (Order.coheight_add_one_le lt))

variable [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]

private lemma supported {R : Type} [CommRing R]
    {K : Type} [Field K] (p : Sp K ⟶ X) [Flat p] [Mono p]
    {i : ℤ} (a : Et.cohom R X i) (h : Et.pullH R p i a = 0) :
    ∃ S : TopologicalSpace.Closeds X,
      (∀ x ∈ S, (1 : ℕ) ≤ Order.coheight x) ∧
      ∃ b : H R (S : Set X) i, EtaleSupport.forget b = a := by
  obtain ⟨U,j,_,g,-,e⟩ := (fromOpens_generic R p).vanish a h
  let V : X.Opens := ⟨_, j.isOpenEmbedding.isOpen_range⟩
  have : (V : Set X).Nonempty := ⟨_, g (genericPoint _), rfl⟩
  refine ⟨⟨_, V.2.isClosed_compl⟩, fun _ => coheight_pos V this, ?_⟩
  exact (exact_mid j (compl_compl _).symm i a).mp e

end Support

variable [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]
variable [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}]

variable {k : Type} [Field k] [IsAlgClosed k]
  (X : SchFT k) [IrreducibleSpace X.X] [Smooth X.π]
  {K : Type} [Field K] (p : Sp K ⟶ X.X) [Flat p] [Mono p]

public lemma generic_injective {n : ℕ} (z : KummerRoot n k) {i : ℤ} (hi : i < 2) :
    Injective (Et.pullH (ZMod n) p i) := by
  refine (injective_iff_map_eq_zero _).mpr fun a e => ?_
  obtain ⟨S,hr,b,rfl⟩ := supported p a e
  rw [(vanishing z X.π S.isClosed hr (by simpa using hi)).elim b 0,map_zero]

public lemma generic_kernel {n : ℕ} (z : KummerRoot n k)
    (P : AddSubgroup (Et.cohom (ZMod n) X.X 2))
    (hP : ∀ L, (z.sp.pull X.π).c1 L ∈ P)
    (a : Et.cohom (ZMod n) X.X 2)
    (h : Et.pullH (ZMod n) p 2 a = 0) : a ∈ P := by
  obtain ⟨S,hr,b,rfl⟩ := supported p a h

  refine span (r := 1) z X P S hr ?_ b
  intro x _ hx
  have hx' : Order.coheight x = 1 := by simpa using hx
  have hc := cartier X.π.isRegularLocalRing x hx'
  obtain ⟨L,s,hs,hI⟩ := hc.exists_line
  have := LocalEtaleClass.assemblyStep
  rw [cl_prime_one z X hx' hc hs hI]
  exact hP L

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
