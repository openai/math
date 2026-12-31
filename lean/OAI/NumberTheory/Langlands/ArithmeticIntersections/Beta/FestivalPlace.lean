module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Festival

/-! # Transport when even representatives of holes differ -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands
open BLine

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {b d : BLine.Box K}

lemma same_bd (e : b.set = d.set) : b.bd = d.bd :=
  Finset.coe_inj.mp (by rw [← b.frontier_set, e, d.frontier_set])

private lemma one_trunk (e : b.bd = d.bd) (i : (b.trunk ∩ d.trunk).Nonempty) :
    b.trunk ⊆ d.trunk := by
  apply b.isPreconnected_trunk.subset_of_closure_inter_subset d.isOpen_trunk i
  rintro x ⟨h,k⟩
  by_contra n
  have t := d.frontier_trunk_subset ⟨h, fun l => n (interior_subset l)⟩
  rw [← e] at t
  exact b.bd_subset_not_trunk t k

lemma same_trunk (e : b.bd = d.bd) (i : (b.trunk ∩ d.trunk).Nonempty) :
    b.trunk = d.trunk :=
  (one_trunk e i).antisymm (one_trunk e.symm (by rwa [Set.inter_comm]))

def samePlace (e : b.bd = d.bd) : Places b → Places d
  | none => none
  | some ⟨x,h⟩ => some ⟨x,by rwa [← e]⟩

end

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N]
  [LengthComplete N] [LocalCore N] [SemTensor N] [TailTensor N]
  [Subsingleton (Eval N)] {P : FG N} {L : LForm P}
  {p : Nat.Primes} [IsAlgClosed (C p)]
  {q : Reel.Shelf p (BF N)} {G : Festival q}

open LForm in
lemma Festival.transport {b d : BLine.Box (C p)} (e : b.bd = d.bd)
    {c : C p} {hd : pt c ∈ d.trunk} (hb : pt c ∈ b.trunk)
    {U V : BLine (C p) → Set (BLine (C p))}
    {mV : ∀ v ∈ d.bd, v ∈ V v} {oV : ∀ v ∈ d.bd, IsOpen (V v)}
    (mU : ∀ v ∈ b.bd, v ∈ U v) (oU : ∀ v ∈ b.bd, IsOpen (U v))
    {x : Places d → Cell L}
    (h : (G.wings mV oV).Iced hd x) :
    (G.wings mU oU).Iced hb (x ∘ samePlace e) := by
  obtain ⟨y,hy,l⟩ := h
  have t := same_trunk e ⟨_,hb,hd⟩
  refine ⟨y,?_,l.center,?_⟩
  · change Jensen.CellMarkOn _ (G.gens b.trunk) _
    rw [t]
    exact hy
  · intro v hv
    rw [place_germ hb _ _ hv, t]
    have hv' : v ∈ d.bd := e ▸ hv
    have near := l.near v hv'
    rw [place_germ hd _ _ hv'] at near
    exact near

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
