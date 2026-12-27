module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Letters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Coordinates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Independence of the eighty classes
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common
public structure Setup (F : EC ℚ) where
  c : Chart (Ω ℚ)
  p : F.pts ℚ
  s : Signed F
  free : IsAddTorsionFree (F.pts H)
  detect (q : F.pts ℚ) (n : ℤ) : (5:ℤ) • q = n • p → 5 ∣ n
  stable : Function.Surjective (F.extend ℚ H)
  test : s.Test
  places (q : Nat.Primes) (d : Chart (Ω ℚ_[q])) :
    Solves d (quintic p d) ∧ Solves d (quadratic s d)

namespace Setup

variable {F : EC ℚ} (d : Setup F)

private lemma fixed (x : Tuple F (Ω ℚ))
    (hx : ∀ g : GalAbs ℚ, d.c.act d.c (onQ g) x = x)
    (n : ℤ) (hn : ∑ i, x i = n • F.extend ℚ _ d.p) :
    5 ∣ n ∧ (n = 0 → x = 0) := by
  obtain ⟨q,rfl⟩ := invariant_tuple F d.stable d.c x hx
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Five = 5 from ZMod.card _,
    ← natCast_zsmul, ← map_zsmul, ← map_zsmul] at hn
  have e : (5:ℤ) • q = n • d.p := F.extend_injective _ _ hn
  refine ⟨d.detect q n e, ?_⟩
  rintro rfl
  have := d.free
  have hz : (5:ℤ) • F.extend ℚ H q = 0 := by rw [←map_zsmul,e,zero_smul,map_zero]
  obtain rfl : q = 0 := F.extend_injective ℚ H (by simpa using hz)
  ext; simp

private lemma quintic_dvd {n : ℤ}
    (h : Solves d.c (n • quintic d.p d.c)) : 5 ∣ n := by
  obtain ⟨x,sum,h⟩ := h
  refine (d.fixed (n • single _ d.p - x) (fun g => ?_) n ?_).1
  · have he := h g
    rw [Pi.smul_apply,quintic,smul_sub] at he
    rw [map_sub,map_zsmul,sub_eq_sub_iff_sub_eq_sub]
    exact he.symm
  · simp [Finset.sum_sub_distrib, sum, ← Finset.smul_sum,single]

open scoped Classical in
public lemma twice (R x : Tuple F (Ω ℚ))
    (sr : ∑ i, R i = 0)
    (hr : ∀ g, d.c.act d.c (onQ g) R = if g d.c.u = d.c.u then R else -R)
    (sum : ∑ i, x i = 0)
    (h : ∀ g, d.c.act d.c (onQ g) x - x = if g d.c.u = d.c.u then 0 else R) :
    -x + -x = R := by
  suffices x + x + R = 0 by rw [← neg_add,neg_eq_iff_add_eq_zero]; exact this
  refine (d.fixed _ (fun g => ?_) 0 (by simp [Finset.sum_add_distrib,sr,sum])).2 rfl
  rw [map_add,map_add,sub_eq_iff_eq_add.mp (h g), hr]
  split <;> abel

private lemma quadratic_nonzero :
    ¬ Solves d.c (quadratic d.s d.c) := by
  classical
  rintro ⟨x,sum,h⟩
  have hh := d.twice _ x (d.s.sum_R _) (fun g => d.s.act_R _ _ (onQ g)) sum h
  obtain ⟨r,i,test⟩ := d.test
  let j := IsScalarTower.toAlgHom ℚ ℝ (Ω ℝ)
  let e := r.map j
  let f : Ω ℚ →ₐ[ℚ] Ω ℝ := by exact GalAbs.lift ℚ ℝ
  -- Move the would-be half to the real closure coordinates.
  let z := d.c.act e f (-x)
  have double : z + z = if f d.c.u = e.u then d.s.R e else -d.s.R e := by
    rw [← map_add (d.c.act e f),hh,d.s.act_R]
  have e_emb (g : GalAbs ℝ) : e.idx e (onQ g) = 0 := by
    refine e.idx_eq _ _ fun a => ?_
    rw [rot_zero]
    exact (g.commutes (r.emb a)).symm
  have hz (g : GalAbs ℝ) : e.act e (onQ g) z = z := by
    let u := GalAbs.restrict f g
    have square : (onQ g).comp f = f.comp (onQ u) :=
      AlgHom.ext fun a => (GalAbs.restrict_apply f g a).symm
    have fixed_u : u d.c.u = d.c.u := by
      apply f.injective
      refine (GalAbs.restrict_apply f g d.c.u).trans ?_
      change g (f d.c.u) = f d.c.u
      have he : g e.u = e.u := g.commutes r.u
      rcases d.c.sign e f with ht|ht <;> simp [ht,he]
    rw [Chart.act_act,square, ← Chart.act_act d.c d.c, map_neg,
      sub_eq_iff_eq_add.mp (h u), quadratic,_root_.ite_eq_left fixed_u,zero_add]
  obtain ⟨y,hy⟩ := F.gal_descend_of_tower (K := ℝ) (z i) (by
    intro g
    have h' := congrFun (hz g) i
    rw [Chart.act_apply,e_emb,sub_zero] at h'
    exact h')
  have R : F.extend ℝ _ (d.s.R r i) = d.s.R e i := by
    have h' := congrFun (d.s.act_R r e j) i
    rw [_root_.ite_eq_left (show j r.u = e.u by rfl), Chart.act_apply,r.idx_map,sub_zero] at h'
    exact h'
  have inj := F.extend_injective ℝ (Ω ℝ)
  split at double
  · apply test y
    apply inj
    rw [map_add,hy,R,← double]
    rfl
  · apply test (-y)
    apply inj
    rw [←neg_add,map_neg,map_add,hy,R,←Pi.add_apply,double,Pi.neg_apply,neg_neg]

private lemma necessary {x} (h : combo d.c d.s x ∈ boundaries d.c) :
    Binary.level x := by
  let U := (boundaries d.c).comap (combo d.c d.s)
  refine Binary.simple U ?_ (fun _ hx => combo_level _ _ hx)
    (fun a y hy => ?_) x h
  · intro hu
    have : Binary.one ∈ U := hu.symm ▸ AddSubgroup.mem_top _
    change combo d.c d.s Binary.one ∈ boundaries d.c at this
    rw [combo_one] at this
    exact d.quadratic_nonzero this
  · change combo d.c d.s (Binary.shift a y) ∈ boundaries d.c
    rw [show combo d.c d.s (Binary.shift a y) = _ from funext (combo_shift d.c d.s y a)]
    exact slide_mem d.c hy a

public lemma independent (b : Code) :
    Solves d.c (write d.c d.p d.s b) ↔ 5 ∣ b.1 ∧ Binary.level b.2 := by
  refine ⟨?_,fun h => writes _ _ _ _ (.inl h.1) (.inl h.2)⟩
  intro h
  let U := boundaries (F := F) d.c
  change b.1 • quintic d.p d.c + combo d.c d.s b.2 ∈ U at h
  have hd : 5 ∣ b.1 + b.1 := by
    apply d.quintic_dvd
    have h' := U.sub_mem (U.add_mem h h) (combo_twice d.c d.s b.2)
    rw [map_add,add_add_add_comm, add_sub_cancel_right,←add_smul] at h'
    exact h'
  have ht : 5 ∣ b.1 := by omega
  refine ⟨ht,d.necessary ?_⟩
  simpa using U.sub_mem h (quintic_five d.c d.p ht)

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
