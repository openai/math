module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Algebraic

/-!
# Symmetries of the product

Invariance under reindexing; positive Galois action, even with
ambiguity of sign on the half-mark; singleton calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
namespace Marks

variable (M : Marks Ω)

lemma old_ne : M.old ≠ 0 := by
  intro h; have := M.ord_old; simp [h] at this

lemma old_neg : -M.old = M.old :=
  neg_eq_iff_add_eq_zero.mpr (by
    rw [← two_smul ℕ, ← M.ord_old, addOrderOf_nsmul_eq_zero])

lemma fresh_ne : M.fresh ≠ 0 := by
  intro h; have := M.ord_fresh; simp [h] at this

lemma half_ne : M.half ≠ 0 := by
  intro h; have := M.ord_half; simp [h] at this

lemma apart : x M.old - x M.fresh ≠ 0 := by
  have h := root_discr M.root
  rw [M.x_old, M.x_fresh]
  intro e
  have hz : 2*M.u+1 = 0 := by linear_combination e / 2
  rw [hz] at h
  norm_num at h

def a := -1-M.u

lemma a_root : M.a^2+M.a+2 = 0 := by unfold a; linear_combination M.root

lemma unit_s (J) (k) : M.s J 1 1 0 0 k = M.u^2 := by
  have h : M.ratio 0 = -(M.u^2) := by
    rw [ratio, add_zero, add_zero, div_eq_iff M.apart, M.x_old, M.x_fresh, M.x_half]
    ring
  simp [s,h]

lemma unit_t (J) (k) : M.t J 1 1 0 0 k = M.u := by
  rw [t,unit_s,unit_s]
  linear_combination (M.u^2-M.u) * M.root / 2

lemma bears_lamp (J) : M.Bears J 1 1 0 0 (lamp M.a M.a_root) := by
  have h : M.a * M.u = 2 := by unfold a; linear_combination -M.root
  have hu : M.u ≠ 0 := by intro e; rw [e] at h; norm_num at h
  refine ⟨by rw [unit_t,unit_s], by rw [unit_t,unit_s], lamp_ne _ _, ?_, ?_⟩
  · rw [unit_t,x_lamp,eq_div_iff hu,h]
  · rw [unit_t,unit_t,y_lamp,eq_div_iff (mul_ne_zero hu hu),← sq,← mul_pow,h]
    norm_num

variable {M} {J : AddMonoid.End (C.pts Ω)} {l m : ℕ} [NeZero l] [NeZero m]
    {D R : C.pts Ω} {P Q : E4.pts Ω}

lemma Bears.unique (h : M.Bears J l m D R P) (h' : M.Bears J l m D R Q) : P = Q :=
  xy_ext h.nonzero h'.nonzero (h.xval.trans h'.xval.symm) (h.yval.trans h'.yval.symm)

lemma Bears.swap (h : M.Bears J l m D R P) : M.Bears J m l R D P := by
  have hs (i) : M.s J m l R D i = M.s J l m D R i := by
    unfold s
    rw [Finset.prod_comm]
    simp_rw [add_comm (_ • R)]
  have ht (i) : M.t J m l R D i = M.t J l m D R i := by simp [t,hs]
  exact ⟨by rw [ht,hs,h.sq0], by rw [ht,hs,h.sq1], h.nonzero, by rw [ht,h.xval],
    by rw [ht,ht,h.yval]⟩

lemma action (M : Marks Ω) (g : Γ) (hg : scene.χ g = 1) :
    ∃ ε : ℤˣ, ∀ P, g (M.ratio P) = M.ratio (ε.val • g • P) := by
  have hu := fixed_root M.root hg
  have ex : x (g • M.old) = x M.old := by rw [x_smul,M.x_old]; simp [hu,map_ofNat]
  have ho : g • M.old = M.old :=
    ((x_eq_iff (by simpa only [Ne,smul_eq_zero_iff_eq] using M.old_ne) M.old_ne).mp ex).elim id
      (fun h ↦ h.trans M.old_neg)
  have hf : x (g • M.fresh) = x M.fresh := by rw [x_smul,M.x_fresh]; simp [hu,map_ofNat]
  have hh : x (g • M.half) = x M.half := by rw [x_smul,M.x_half]; simp [hu,map_ofNat]
  rcases (x_eq_iff (by simp [smul_eq_zero_iff_eq,M.half_ne]) M.half_ne).mp hh with h|h
  · exact ⟨1, fun P ↦ by simp [ratio,← x_smul,h,ho,hf]⟩
  refine ⟨-1, fun P ↦ ?_⟩
  have e (A) : x (-A + g • P) = x (A + -(g • P)) := by
    rw [← x_neg_ec]; congr 1; abel
  have hn := ho.trans M.old_neg.symm
  simp [ratio,← x_smul,h,hn,hf,e]

end Marks

/-- Matching signed Galois action by a reindexing of a torsion line. -/
def Rolls (l : ℕ) (g : Γ) (D D' : C.pts Ω) : Prop :=
  ∀ ε : ℤˣ, ∃ e : Equiv.Perm (ZMod l),
    ∀ a, ε.val • g • a.val • D = (e a).val • D'

lemma Rolls.zero (g : Γ) : Rolls 1 g 0 0 := fun _ ↦ ⟨1, fun _ ↦ by simp⟩

abbrev Lines (p ℓ : Nat.Primes) := Frame C scene p ℓ

lemma Frame.rolls {p ℓ : Nat.Primes} (X : Lines p ℓ) (g : Γ) (i) :
    Rolls ℓ.val g (X.d i) (X.d (X.σ g i)) := by
  obtain ⟨u,h⟩ := X.orbit g i
  intro ε
  let v := Units.map (Int.castRingHom (ZMod ℓ.val)) ε * u
  refine ⟨v.mulLeft, fun a ↦ ?_⟩
  rw [smul_comm g,h,← natCast_zsmul, ← natCast_zsmul _ u.val.val, ← mul_smul, ← mul_smul,
    ← natCast_zsmul _ (v.mulLeft a).val]
  refine Gauge.smul_of_eq (p := ℓ)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq (X.exact_order _))) ?_
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  change _ = (ε.val : ZMod ℓ.val) * u.val * a
  ring

variable {l m : ℕ} [NeZero l] [NeZero m]

private lemma s_action (L : Loom) {D R D' R'} (g : Γ) (hg : scene.χ g = 1)
    (hd : Rolls l g D D') (hr : Rolls m g R R') (k : ℕ) :
    g (L.M.s L.J l m D R k) = L.M.s L.J l m D' R' k := by
  obtain ⟨ε,h⟩ := L.M.action g hg
  obtain ⟨e,de⟩ := hd ε
  obtain ⟨f,df⟩ := hr ε
  have hc (P) : g • (L.J^k) P = (L.J^k) (g • P) :=
    commute_iter (f := (g • ·)) (L.plus hg) k P
  unfold Marks.s
  rw [map_neg,map_prod]
  refine congrArg Neg.neg (Fintype.prod_equiv e _ _ fun a ↦ ?_)
  rw [map_prod]
  refine Fintype.prod_equiv f _ _ fun b ↦ ?_
  rw [h,hc,← map_zsmul,smul_add,smul_add,de,df]

abbrev Loom.Bears (L : Loom) := L.M.Bears L.J

lemma Loom.equivariance (L : Loom) {D R D' R' P P'} (g : Γ) (hg : scene.χ g = 1)
    (hd : Rolls l g D D') (hr : Rolls m g R R')
    (h : L.Bears l m D R P) (h' : L.Bears l m D' R' P') :
    g • P = P' := by
  have ht (k) : g (L.M.t L.J l m D R k) = L.M.t L.J l m D' R' k := by
    rw [Marks.t,map_div₀,map_mul,map_add,map_one,map_ofNat,s_action L g hg hd hr,
      s_action L g hg hd hr]; rfl
  apply xy_ext (by simp [smul_eq_zero_iff_eq,h.nonzero]) h'.nonzero
  · rw [x_smul,h.xval,map_div₀,map_ofNat,ht,h'.xval]
  · rw [y_smul,h.yval,map_div₀,map_ofNat,map_mul,ht,ht,h'.yval]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
