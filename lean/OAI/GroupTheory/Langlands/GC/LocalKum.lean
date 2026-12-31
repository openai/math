module

public import OAI.GroupTheory.Langlands.GC.LocalBr
public import OAI.GroupTheory.Langlands.GC.Symbol
import OAI.NumberTheory.Langlands.CFT.BrSymbol
import OAI.NumberTheory.Langlands.PowerLaw

/-!
# Base cyclic detection over a local field
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter CFT Function

variable {K L E : Type}
    [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    [NontriviallyNormedField E] [LocalFld E]

namespace KSeq

variable {n : ℕ} [NeZero n] {M : GMod (AbsGal K)} (c : KSeq n M)

include c in
theorem local_one : Finite (M.H 1) := by
  have h : Fredholm.powQ n Kˣ ≠ 0 := by
    rw [powQ_local K (NeZero.pos _)]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne _))
      (by simp [NeZero.ne n])
  have k := ((Fredholm.ratio_ne_zero _).mp h).1
  let f : Kˣ →* Multiplicative (M.H 1) := c.κ.toMultiplicative
  have : f.ker = (powMonoidHom n).range :=
    Subgroup.ext fun a ↦ c.κ_zero (.ofMul a)
  rw [← this,Subgroup.index_eq_card, Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective f c.κ_surj).toEquiv] at k
  exact Nat.finite_of_card_ne_zero k

variable [LocalFormation]

abbrev val : M.H 2 →+ QZ := (invariant K).comp (c.i.H 2)

theorem val_injective : Injective c.val := invariant_injective.comp c.br_inj

omit [NeZero n] in
theorem val_killed (x) : n • c.val x = 0 := by
  rw [← map_nsmul,c.kills.H 2 x,map_zero]

theorem val_range (x : QZ) :
    x ∈ c.val.range ↔ x ∈ (invariant K).range ∧ n • x = 0 := by
  refine ⟨?_,?_⟩
  · rintro ⟨y,rfl⟩
    exact ⟨⟨_,rfl⟩,c.val_killed y⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    obtain ⟨y,rfl⟩ := (c.br_range x).mp (invariant_injective (by rw [map_nsmul,h,map_zero]))
    exact ⟨y,rfl⟩

include c

theorem local_two : Finite (M.H 2) := by
  obtain ⟨x,hx,h⟩ := goodTorsion_QZ (NeZero.ne n)
  let f (y) : AddSubgroup.zmultiples x := ⟨c.val y,h _ (c.val_killed y)⟩
  have := Nat.finite_of_card_ne_zero (((Nat.card_zmultiples x).trans hx).trans_ne (NeZero.ne _))
  exact Finite.of_injective f fun _ _ e ↦ c.val_injective (congrArg Subtype.val e)

theorem local_finite [Finite M] : M.cx.FiniteLow :=
  ⟨M.finite_H_zero,c.local_one,c.local_two⟩

theorem res_bound (r : ClosureHom K E) (fin : r.base.Finite) :
    Nat.card ((M.res r.galMap).H 2) ≤ Nat.card (M.H 2) := by
  have : ∀ y, (c.res r).val y ∈ c.val.range := fun y ↦ by
    obtain ⟨h,k⟩ := ((c.res r).val_range _).mp ⟨y,rfl⟩
    exact (c.val_range _).mpr ⟨invariant_range_extension r fin h,k⟩
  choose f hf using this
  have := c.local_two
  exact Nat.card_le_card_of_injective f fun x y h ↦
    (c.res r).val_injective (by rw [← hf,← hf,h])

end KSeq

variable {n : ℕ} [NeZero n] {M : GMod (AbsGal K)}

theorem Line.realize (l : Line n M) (y : M.H 1) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L)
      (f : Layer K L) (χ : f.Δ →* Multiplicative QZ),
      Continuous f.base ∧ (∀ g, χ (f.q g) = l.char y g) ∧ Injective χ := by
  obtain ⟨L,_,_,f,hf,h⟩ := Layer.exists_local_layer (l.kernel y)
  have k (g) : f.q g = 1 ↔ l.char y g = 1 := by rw [← f.mem,h,l.mem_kernel]
  obtain ⟨χ,e⟩ := (f.q.liftOfSurjective f.surj).symm.surjective
    ⟨l.char y,fun _ ↦ (k _).mp⟩
  have e' (g) : χ (f.q g) = l.char y g := DFunLike.congr_fun (congrArg Subtype.val e) g
  refine ⟨L,_,inferInstance,f,χ,hf,e',(injective_iff_map_eq_one _).mpr ?_⟩
  intro x
  obtain ⟨g,rfl⟩ := f.surj x
  rw [e']
  exact (k _).mpr

variable [LocalFormation] (c : KSeq n M)
include c

theorem KSeq.separator {T} (l : Line n T) (e : GMod.Pair M T M)
    (he : ∀ x, e.mul x (l.b.symm 1) = x) :
    SeparatesRight (e.cup (show 1+1=2 from rfl)) := by
  intro y hy
  obtain ⟨L,_,_,f,χ,hf,e,j⟩ := l.realize y
  have trivial (x : f.relBr) : x = 1 := by
    obtain ⟨a,rfl⟩ := brSymbol_surjective f.gal f.fin j x
    have := c.cup_symbol l _ he (.ofMul a) y f χ e
    rw [hy,map_zero,zero_add] at this
    exact f.inflate_injective_local hf (this.trans f.inflate_one.symm)
  have card : Nat.card f.Δ = 1 := by
    rw [f.card,← (LocalFormation.laws.isInvariant f.gal hf).card
      (by rw [← f.card]; exact Nat.card_pos.ne')]
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y ↦ (trivial x).trans (trivial y).symm⟩,⟨1⟩⟩
  have := (Nat.card_eq_one_iff_unique.mp card).1
  exact l.triv.ext fun g ↦ by
    rw [map_zero,← l.char_one,← e,Subsingleton.elim (f.q g) 1,map_one]

theorem KSeq.sep (l : Line n M) :
    SeparatesRight (l.pair.cup (show 1+1=2 from rfl)) :=
  c.separator l _ l.pair_one_right

end OAI.GroupTheory.Langlands.GC
