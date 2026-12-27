module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Artin.Oar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Quarter-turn inertia
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Artin

open Common
open Nat (Primes)

open RayProof
open scoped West

variable {p : Primes} {v w : FPlace gField} {n : ℕ} {a : Gauss ℤ}

private lemma prow (hp : p.val ≠ 2) (C : High p n) :
    ∃ a, MainAt (buoy p ^ n) a ∧ gCast (ZMod p) a = gI ∧
      gCast (ZMod (4^n)) a = 1 ∧ gCast (ZMod (p.val^n)) a = gI := by
  obtain ⟨a,x,y⟩ := lift_pair hp n 1 gI
  have hn := C.pos.ne'
  have m : MainAt (4^n) a := ⟨1,x⟩
  have main : IsMain a := m.of_dvd (gConductor_ref ▸ dvd_pow_self _ hn)
  refine ⟨a,main.mainAt ?_,?_,x,y⟩
  · rw [buoy,mul_pow]
    apply m.coprime.mul_right
    rw [← isUnit_gCast_mod_norm,y];exact gIU.isUnit
  rw [← gMod_cast (dvd_pow_self p.val hn),y]
  simp

private lemma active (C : High p n)
    (m : MainAt (buoy p^n) a) (hi : gCast (ZMod p) a = gI)
    {ε} (he : gNorm ε = 1)
    (off : ∀ v : FPlace gField, v ≠ w → v.p.val ∣ buoy p →
      ∀ χ : GLabel p →* μ, ∀ A : Lift χ, beam A v (land v (a*ε)) = 1) :
    ∃ g ∈ w.inertia, ray p g = gIU := by
  refine probe (w.inertia.map (ray p)) (x:=gIU) (fun χ h => ?_)
  obtain ⟨A⟩ := exists_lift χ
  have id := formula A C m (φ:=gIU) hi he
  rw [Finset.prod_eq_one _,mul_one] at id
  · exact id
  intro v hv
  rw [mem_shore] at hv
  by_cases ne : v = w
  · subst v
    refine (beam_unram A w).mp (fun g hg => h ⟨g,hg,rfl⟩) _ ?_
    apply land_one
    rw [map_mul,he,mul_one]
    exact w.p.prop.coprime_iff_not_dvd.mp (m.coprime.symm.of_dvd_left
      (hv.trans (dvd_pow_self _ C.pos.ne')))
  exact off v ne hv χ A

theorem ray_i_two (hp : p.val ≠ 2) (hw : w.p = evenPrime) :
    ∃ g ∈ w.inertia, ray p g = gIU := by
  obtain ⟨n,C⟩ := high p
  obtain ⟨a,m,i,_,y⟩ := prow hp C
  have he : gNorm (-gI) = 1 := by rw [← Int.ofNat_inj,gNorm_ref];simp
  refine active C m i he ?_
  intro v ne hv
  refine clear_here hp C ((dvd_buoy.mp hv).resolve_left (fun h => ne (same h hw))) ?_
  rw [map_mul,y]; simp [← sq]

theorem ray_i_inert (hp : IsInert p) (hw : w.p = p) :
    ∃ g ∈ w.inertia, ray p g = gIU := by
  obtain ⟨n,C⟩ := high p
  have t := (sound_ref_iff _).mp hp.sound
  obtain ⟨a,m,i,x,_⟩ := prow t C
  refine active C m i (map_one _) ?_
  intro v ne hv
  rw [mul_one]
  refine clear_even t C ((dvd_buoy.mp hv).resolve_right ?_) x
  exact fun h => ne ((degree_inert p hp v h).2.trans (degree_inert p hp w hw).2.symm)


private lemma unit_rotation {ε} (he : gNorm ε = 1) : ∃ k : ℕ, ε = gI ^ k := by
  rw [← Int.ofNat_inj,gNorm_ref,Int.natCast_one] at he
  have lo : -1 ≤ ε.re := by nlinarith
  have hi : ε.re ≤ 1 := by nlinarith
  interval_cases e : ε.re
  · exact ⟨2,by ext <;> simp [e];nlinarith⟩
  · have s : ε.im = 1 ∨ ε.im = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases s with x|x
    · exact ⟨1,by ext <;> simp [e,x]⟩
    · exact ⟨3,by rw [pow_succ];ext <;> simp [e,x]⟩
  exact ⟨0,by ext <;> simp [e];nlinarith⟩

private lemma reach (hp : p.val ≠ 2) (C : High p n) (hw : w.p = evenPrime)
    (x : w.Completion) (hx : ‖x‖ = 1) :
    ∃ a ε, MainAt (buoy p^n) a ∧ gNorm ε = 1 ∧ gCast (ZMod (p.val^n)) (a*ε) = 1 ∧
      ‖land w (a*ε) - x‖ ≤ ‖(↑(buoy p^n) : w.Completion)‖ := by
  let r := ‖(↑(buoy p^n) : w.Completion)‖
  have hr : 0 < r := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))
  obtain ⟨c,hc⟩ := Metric.denseRange_iff.mp w.denseRange_intMap ⟨x,hx.le⟩ r hr
  obtain ⟨c,rfl⟩ := gOrder_surjective c
  have dc : ‖land w c - x‖ < r := by rw [← dist_eq_norm,dist_comm];exact hc
  obtain ⟨b,e,y⟩ := lift_pair hp n (gCast _ c) 1
  have db : ‖land w b - x‖ ≤ r := by
    rw [← sub_add_sub_cancel (land w b) (land w c)]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ dc.le)
    unfold r
    rw [depth_even hp hw]
    exact land_diff w e
  have t : (gNorm b).Coprime gConductor := by
    rw [gConductor_ref,show 4=(2:ℕ)^2 from rfl]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd,← even hw,← land_lt]
    intro h
    have dr : r < 1 := (cast_lt w).mpr ((dvd_buoy.mpr (.inl hw)).trans
      (dvd_pow_self _ C.pos.ne'))
    exact hx.not_lt (by
      rw [← sub_sub_self (land w b) x, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
        (max_lt h (by rw [norm_neg]; exact db.trans_lt dr)))
  have s : (gNorm b).Coprime (p.val^n) := by rw [←isUnit_gCast_mod_norm,y];exact isUnit_one
  obtain ⟨a,ε,_,m,he,rfl,_⟩ := normalize_primary t
  refine ⟨a,ε,m.mainAt ?_,he,y,db⟩
  rw [buoy,mul_pow, ← gConductor_ref]
  apply (m.coprime.pow_right _).mul_right
  rwa [map_mul,he,mul_one] at s

theorem ray_i_only (hp : p.val ≠ 2) (hw : w.p = evenPrime) (g) (hg : g ∈ w.inertia) :
    ray p g ∈ Subgroup.zpowers gIU := by
  obtain ⟨n,C⟩ := high p
  refine probe _ (fun χ h => ?_)
  obtain ⟨A⟩ := exists_lift χ
  refine (beam_unram A w).mpr ?_ hg
  intro x hx
  obtain ⟨a,ε,m,he,y,db⟩ := reach hp C hw x hx
  obtain ⟨φ,i⟩ := m.of_dvd (C.dv.trans (dvd_pow_self _ C.pos.ne'))
  have t : χ φ.val = 1 := by
    obtain ⟨k,rfl⟩ := unit_rotation he
    have t : φ.val * gIU ^ k = 1 := by
      apply Units.ext
      rw [Units.val_mul,← i,Units.val_pow_eq_pow_val,val_gIU,
        ← gCast_gI,← map_pow,← map_mul, ← gMod_cast (dvd_pow_self p.val C.pos.ne'),
        y,map_one];rfl
    apply h
    rw [eq_inv_of_mul_eq_one_left t]
    exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k)
  have d := dvd_buoy (p:=p) |>.mpr (.inl hw)
  rw [← C.tight w d A hx db]
  have f := formula A C m i he
  rw [t,one_mul,Finset.prod_eq_single_of_mem w (mem_shore.mpr d)] at f
  · exact f
  intro v hv ne
  exact clear_here hp C ((dvd_buoy.mp (mem_shore.mp hv)).resolve_left
    (fun h => ne (same h hw))) y χ A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Artin
