module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Stencil.Chart.Solve

/-! # Simultaneous grid blocks -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Stencil

abbrev Slots (m : ℕ) := Fin (m+1)
abbrev Row (m r : ℕ) := Option (Slots m × Fin r)

namespace Chart

open PowerSeries Grid Finset

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {x : Ω} {S : Stencil K x} {m : ℕ}
  (G : S.Chart (none : Row m S.r))

local notation "J" => Row m S.r
local notation "I" => Slots m
local notation "L" => J × Fin S.d
local notation "Q" => Fin (m*S.r+1) × Fin S.d
local notation "idΩ" => AlgHom.id K Ω

private def groupOf {m r} : Row m r → Option (Slots m)
  | none => none
  | some (i,_) => some i

private lemma size {r} (i : I) :
    Fintype.card {j : Row m r // groupOf j ≠ some i} = m*r+1 := by
  have e : {j : Row m r // groupOf j = some i} ≃ Fin r :=
    Equiv.symm (Equiv.ofBijective (fun k => ⟨some (i,k),rfl⟩)
      ⟨fun _ _ h => (Prod.mk.inj (Option.some.inj (congrArg Subtype.val h))).2, by
        rintro ⟨_|⟨j,k⟩,h⟩
        · cases h
        · cases Option.some.inj h; exact ⟨_,rfl⟩⟩)
  rw [Fintype.card_subtype_compl,Fintype.card_congr e]
  simp [Row,Slots,Nat.add_mul]
  omega

private lemma column (i : I) (y z : L → Ω) :
    ∃ (d : L → Ω) (q : Q → Ω),
      (∀ a, G.model idΩ a (d a) q = y a) ∧
      ∀ a, groupOf a.1 ≠ some i → d a = z a := by
  let D := {a : L // groupOf a.1 ≠ some i}
  let E := {j : J // groupOf j ≠ some i}
  obtain ⟨q,w⟩ := S.interp (fun a : D => G.roots a.val)
    (fun _ _ h => Subtype.ext (G.sep h))
    (fun j : E => G.c j.val)
    (by rw [show Fintype.card E = _ from size i]; omega)
    (size i).le (fun a => ⟨⟨_,a.property⟩, (G.roots_x a.val).symm⟩)
    (fun a => y a.val - z a.val * G.slope a.val)
  choose d h using fun a => G.free idΩ a q (y a)
  refine ⟨d,q,h,fun a p => ?_⟩
  apply mul_right_cancel₀ (G.slope_ne a)
  specialize h a
  specialize w ⟨a,p⟩
  simp only [model,AlgHom.id_apply,dot,mon,map_mul,map_pow] at h w
  rw [w] at h
  exact (add_right_cancel (h.trans (add_sub_cancel ..).symm))

private lemma erased (i : I) : (univ.erase i).card = m := by simp [Slots]

private lemma invert (hm : (m : Ω) ≠ 0) (y : I → Ω) (i : I) :
    ∑ j ∈ univ.erase i, ((∑ k, y k) / m - y j) = y i := by
  rw [sum_sub_distrib,sum_const,erased,nsmul_eq_mul,mul_div_cancel₀ _ hm,
    ← add_sum_erase _ _ (mem_univ i),add_sub_cancel_right]

private lemma simultaneous (hm : (m : Ω) ≠ 0) (t : Ω) (y : I → L → Ω) :
    ∃ (d : I → L → Ω) (q : I → Q → Ω),
      ((∀ i, d i (none,S.main) = t) ∧
      (∀ a, a ≠ (none,S.main) → ∃ u, ∀ i, d i a =
        if i = (groupOf a.1).getD 0 then 0 else u)) ∧
      ∀ i a, G.model idΩ a (d i a) (q i) = y i a := by
  let z (a : L) := if a = (none,S.main) then t/m else 0
  let b j a := (∑ k, y k a) / m - y j a
  choose d q h p using fun j => G.column j (b j) z
  refine ⟨(fun i a => ∑ j ∈ univ.erase i, d j a),
    (fun i k => ∑ j ∈ univ.erase i, q j k), ⟨?_, ?_⟩, ?_⟩
  · intro i
    dsimp only
    rw [sum_congr rfl (fun j _ => p j (none,S.main) (by simp [groupOf]))]
    simp [z,mul_div_cancel₀ _ hm]
  · intro a ne
    have u (j) (nj : j ≠ (groupOf a.1).getD 0) : d j a = 0 :=
      (p j a (fun k => nj (by rw [k]; rfl))).trans (ite_eq_right ne)
    refine ⟨∑ j, d j a,fun i => ?_⟩
    split
    · rename_i g
      subst i
      exact sum_eq_zero fun _ m => u _ (mem_erase.mp m).1
    · rename_i g
      dsimp only
      rw [sum_erase_eq_sub (mem_univ i),u i g,sub_zero]
  · intro i a
    rw [← invert hm (fun i => y i a) i]
    change _ = ∑ j ∈ _, b j a
    rw [sum_congr rfl (fun j _ => (h j a).symm)]
    simp only [model,sum_mul,sum_add_distrib]
    rw [sum_comm (t := univ.erase _)]

variable [Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω]
  (hx : Transcendental K x)

lemma blocks (hm : (m : Ω) ≠ 0) :
    ∃ (d : I → L → PowerSeries Ω) (q : I → Q → PowerSeries Ω),
      (∀ i, d i (none,S.main) = 1) ∧
      (∀ a, a ≠ (none,S.main) → ∃ (j : I) (u : PowerSeries Ω), ∀ i, d i a = if i = j then 0 else u) ∧
      ∀ i a, G.error hx idΩ a (d i a) (q i) = 0 := by
  obtain ⟨d,q,p,e⟩ := G.solve hx idΩ (n := m*S.r+1)
    (fun k d _ => (∀ i, d i (none,S.main) = coeff k 1) ∧
      (∀ a, a ≠ (none,S.main) → ∃ u, ∀ i, d i a =
        if i = (groupOf a.1).getD 0 then 0 else u))
    (fun _ => G.simultaneous hm _)
  refine ⟨d,q,fun i => PowerSeries.ext (fun k => (p k).1 i),fun a ne => ?_,e⟩
  choose u h using fun k => (p k).2 a ne
  exact ⟨(groupOf a.1).getD 0,PowerSeries.mk u,fun i => PowerSeries.ext fun k =>
    (h k i).trans (by split <;> simp)⟩

theorem collapse {H : Type*} [AddCommGroup H] (hm : (m : Ω) ≠ 0)
    (f : L → PowerSeries Ω → H)
    (kill : ∀ a y, m • f a y = 0)
    (sum : ∀ (d : L → PowerSeries Ω) (q : Q → PowerSeries Ω),
      (∀ a, G.error hx idΩ a (d a) q = 0) → (∑ a, f a (d a)) = ∑ a, f a 0) :
    f (none,S.main) 1 = f (none,S.main) 0 := by
  obtain ⟨d,q,h,s,e⟩ := G.blocks hx hm
  have z : ∑ a, ∑ i, (f a (d i a) - f a 0) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [sum_sub_distrib,sum _ _ (e i),sub_self]
  rw [sum_eq_single_of_mem (none,S.main) (mem_univ _)] at z
  · simpa [h,Slots,add_smul,smul_sub,kill,sub_eq_zero] using z
  intro a _ ne
  obtain ⟨j,u,v⟩ := s a ne
  rw [← add_sum_erase _ _ (mem_univ j),v j, ite_eq_left rfl,sub_self,zero_add]
  have k i (p : i ∈ univ.erase j) : f a (d i a) - f a 0 = f a u - f a 0 := by
    rw [v i, ite_eq_right (mem_erase.mp p).1]
  rw [sum_congr rfl k,sum_const,erased,smul_sub,kill,kill,sub_self]

end Chart
end Stencil
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

