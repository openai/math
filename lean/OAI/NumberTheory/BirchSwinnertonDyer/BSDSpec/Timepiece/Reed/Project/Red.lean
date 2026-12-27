module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-! Compatibility of shortening and coefficient reduction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Project

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
attribute [-simp] End.one_def End.mul_def
attribute [local instance] Windows.epi

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
variable {L : Levels} (W : Windows p (len : C → ℝ) L)
variable {i : L.Index}

def thin (i : L.Index) : L.Index := ⟨1, L.low, i.D⟩

lemma thin_le (h : 1 ≤ i.m) : thin i ≤ i := ⟨h, le_rfl⟩

local notation "P" => p.val

omit [Length C] in
private lemma number {X : C} (n : ℕ) (x : El X) :
    ap (n • 𝟙 X) x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ap_add, ih, ap_id, succ_nsmul]

private lemma shrink {j : L.Index} (h : j ≤ i) (eq : j.D = i.D) (x) :
    ap (W.lower h) x = 0 ↔ ∃ y, P^j.m • y = x := by
  rw [← FM.mem_kernelSubobject, W.red h eq, FM.mem_imageSubobject]
  simp_rw [number]

private lemma shrink_one (h : 1 ≤ i.m) (x) :
    ap (W.lower (thin_le h)) x = 0 ↔ ∃ y, P • y = x := by
  rw [shrink W (thin_le h) rfl]
  simp [thin]

private lemma kills (x : El (W.V i)) : P^i.m • x = 0 := by
  have := (shrink W (le_refl i) rfl _).mpr ⟨x, rfl⟩
  rwa [W.lower_id, ap_id] at this

lemma killed (i) : (P : End (W.V i))^i.m = 0 := by
  apply End.coeHom_injective
  rw [← Nat.cast_pow, End.coeHom_natCast]
  apply FM.ap_ext
  intro x
  rw [number, kills, End.coeHom_zero, ap_zero]

private lemma size_number (n : ℕ) (h : n ≤ i.m) :
    rk (P^n • 𝟙 (W.V i)) = len (W.V i) - W.weight*n*i.dur := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [rk_of_epi]
  let j : L.Index := ⟨n, L.down hn h i.mem, i.D⟩
  have le : j ≤ i := ⟨h, le_rfl⟩
  have e := size_kernel_add_rk (W.lower le)
  rw [W.red le rfl, size_imageSubobject, rk_of_epi (W.lower le), W.length j] at e
  exact eq_sub_of_add_eq e

private lemma ker_number (h : 1 ≤ i.m) :
    imageSubobject (P^(i.m-1) • 𝟙 (W.V i)) = kernelSubobject (P • 𝟙 (W.V i)) := by
  refine eq_of_le_of_size_le (FM.le_iff.mpr ?_) ?_
  · intro x hx
    obtain ⟨y, rfl⟩ := (FM.mem_imageSubobject ..).mp hx
    rw [FM.mem_kernelSubobject, number, number, ← mul_smul, ← pow_succ',
      Nat.sub_add_cancel h, kills]
  · rw [size_imageSubobject, size_number W _ (Nat.sub_le ..)]
    have e := size_kernel_add_rk (P • 𝟙 (W.V i))
    have t := size_number W 1 h
    rw [pow_one] at t
    rw [t, W.length] at e
    rw [W.length, Nat.cast_sub h]
    linarith

private lemma div (h : 1 ≤ i.m) (x : El (W.V i)) :
    P • x = 0 ↔ ∃ y, P^(i.m-1) • y = x := by
  rw [← number, ← FM.mem_kernelSubobject, ← ker_number W h, FM.mem_imageSubobject]
  simp_rw [number]

private def cap (i : L.Index) (d : ℝ) := i.atDepth (min i.D d)
private lemma cap_le (d) : cap i d ≤ i := ⟨le_rfl, min_le_left ..⟩

private lemma mem_tail (d) (x) :
    x ∈ W.tail i d ↔ ap (W.lower (cap_le d)) x = 0 :=
  FM.mem_kernelSubobject ..

lemma tail_red (h : 1 ≤ i.m) (d) :
    (W.tail i d).push (W.lower (thin_le h)) = W.tail (thin i) d := by
  have g : 1 ≤ (cap i d).m := h
  have sq (x) :
      ap (W.lower (cap_le d)) (ap (W.lower (thin_le h)) x) = 0 ↔
        ap (W.lower (thin_le g)) (ap (W.lower (cap_le (i:=i) d)) x) = 0 := by
    rw [← ap_comp, ← ap_comp, W.lower_lower, W.lower_lower]; rfl
  refine FM.ext_iff.mpr fun {x} => ?_
  simp only [mem_tail, FM.mem_push]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [sq, hy, map_zero]
  · obtain ⟨y, rfl⟩ := surjective_ap (W.lower (thin_le h)) x
    rw [sq, shrink_one W g]
    rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := surjective_ap (W.lower (cap_le (i:=i) d)) z
    refine ⟨y - P • w, ?_, ?_⟩
    · rw [map_sub, map_nsmul, hz, sub_self]
    · rw [map_sub, (shrink_one W h _).mpr ⟨_, rfl⟩, sub_zero]

lemma tail_exact (h : 1 ≤ i.m) (d) :
    (W.tail i d).push (P : End _).coeHom =
    W.tail i d ⊓ kernelSubobject (W.lower (thin_le h)) := by
  refine FM.ext_iff.mpr fun {x} => ?_
  simp only [End.coeHom_natCast, FM.mem_push, FM.mem_inf, mem_tail, number,
    FM.mem_kernelSubobject]
  rw [shrink_one W h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by rw [map_nsmul, hy, smul_zero], _, rfl⟩
  · rintro ⟨hy, y, rfl⟩
    have g : 1 ≤ (cap i d).m := h
    rw [map_nsmul, div W g] at hy
    obtain ⟨z, hz⟩ := hy
    obtain ⟨w, rfl⟩ := surjective_ap (W.lower (cap_le (i:=i) d)) z
    refine ⟨y - P^(i.m-1) • w, ?_, ?_⟩
    · rw [map_sub, map_nsmul]
      exact sub_eq_zero.mpr hz.symm
    · rw [smul_sub, (div W h _).mpr ⟨_, rfl⟩, sub_zero]

end Project
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
