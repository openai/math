module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Parcel

/-!
# The norm tables
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Abelian Conductor Polynomial _root_.CategoryTheory CategoryTheory _root_.Function Function
open BSDSpec.P8.Norm

namespace BSD.P8.Voyager
open Common GS Shoal


attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

variable {p q : Nat.Primes} {n m : ℕ} [NeZero n] [NeZero m]
    {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ} {χ : Character q n}
    {Θ : Polynomial ℤ}
local notation "W" => χ.wheel E
local notation "L" => Wheel.absolute W
local notation "H" => Wheel.hub E χ.κ (Wheel.basisEmb _)

namespace Chart
variable (c : Chart P y p χ Θ)
include c

omit [NeZero n] in
lemma change (Θ') (ht : χ.IsTheta E.spec Θ') : Chart P y p χ Θ' :=
  ⟨c.toSea,c.pp,ht⟩

lemma cost_iff (C) (b) :
    (H).IsContact C P.spec y y b ↔ χ.contact P y y = b := by
  rw [Wheel.isContact_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨c.local_y,c.local_y,h⟩⟩

lemma tau_spec (C) :
    (H).IsTauClass y ((shaPSpec (L).A p C).symm c.returnClass).val := by
  rw [Wheel.isTauClass_iff]
  exact congrArg (fun x : (L).A.ShaPrimary p => x.val.val)
    ((shaPSpec (L).A p C).apply_symm_apply c.returnClass).symm

lemma same (hn : 2 < n) (d : keel p ∣ n) :
    SamePoints E.spec q n ↔ Surjective ((χ.layer E d).Δ.onPts ℚ) := by
  rw [← points_iff]
  have en := c.pp.gcd_eq (by omega)
  let B := fun m (d : m ∣ n) => Bijective (E.mapPts (inc q d))
  change B _ _ ↔ B _ _
  congr!

theorem tests (hn : 2 < n) :
    Tests p (χ := χ) P.spec y (H) (Win E p q) := by
  have en : e n = keel p := c.pp.gcd_eq (by omega)
  have d := c.below hn
  constructor
  · rw [en]
    exact fun _ hd lt _ hz ι => c.test hn hd lt ι hz
  · rw [en]
    exact fun _ ht => (c.change _ ht).win_theta hn
  · intro C
    rw [port_iff E χ,c.same hn d]
    exact c.win_points hn d
  · rw [en]
    intro C b hb
    rw [← (c.cost_iff C b).mp hb]
    exact c.win_cost hn
  · rw [en]
    intro hw
    have h := c.diagram
    rw [(c.land_j d).mp ((c.win hn).mp hw)] at h
    exact h
  · rw [en]
    intro hw
    exact ⟨(χ.pier_rank E).symm.trans (c.win_rank hn hw),c.win_rank_A hn hw⟩
  · rw [en]
    intro hw C
    obtain ⟨i,hi⟩ := c.win_class hn hw
    refine ⟨i.trans (shaPSpec (L).A p C).symm,?_⟩
    rw [AddEquiv.trans_apply,hi]
    exact c.tau_spec _

theorem tables (hn : 1 < n) :
    Tables p (χ := χ) P.spec y (H) (Win E p q) := by
  have a := hop c.pp hn
  have d : e n ∣ n := Nat.gcd_dvd_left ..
  have dp := c.pp.of_dvd d
  have : NeZero (e n) := ⟨dp.pos.ne'⟩
  have le : e n ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)
  have : NeZero (n / p.val) := ⟨a.pow.pos.ne'⟩
  have hb : p.val ^ steps E.spec χ = haul p n Θ := by
    rw [haul,c.winds_eq]; rfl
  constructor
  · exact c.prices.sound χ c.good
  · exact ⟨_,c.theta⟩
  · exact fun _ ht => (c.change _ ht).low_theta d le
  · exact fun _ ht _ hz ι => (c.change _ ht).theta_eval hn ι hz
  · exact a.d
  · exact fun _ => ⟨⟨apex a⟩,⟨fun U V => (apex_unique a U).trans (apex_unique a V).symm⟩⟩
  · exact fun _ => c.primitive_spec a
  · exact c.first
  · exact fun _ ht hs => (c.change _ ht).relative hs a
  · intro ee z hz ι f hf hl
    exact c.one_value ⟨dp,ee.trans (mul_comm ..)⟩ le hz hf hl
  · intro C
    simp_rw [c.cost_iff]
    exact ⟨_,rfl,fun _ h => h.symm⟩
  · rw [hb]
    intro C
    exact ⟨_, c.tau_spec _, ((shaPSpec (L).A p C).symm.addOrderOf_eq _).trans c.returnOrder⟩
  · rw [hb]
    exact c.aug_range
  · exact c.tests

end Chart

namespace Beacon

variable (h : Beacon P y eligible) (p : Nat.Primes)
include h

theorem tower :
    Tower p E.spec P.spec y {q | Win E p q} := by
  constructor
  · exact nonempty_padicAlgCl _
  · intro n hp z hz
    refine ⟨fun _ => aeval_zero hp hz, fun hn => ?_⟩
    have hs := size_tip hp hz
    rwa [size,tip, ite_eq_right hn.ne', map_sub, aeval_X, map_one, norm_sub_rev] at hs
  · intro n _ _ q hq
    obtain ⟨χ⟩ := h.character hq
    exact ⟨χ.K_finrank, χ.totalReal, shapiro, ⟨χ⟩⟩
  · intro n hp hn q hq χ hub
    have : NeZero n := χ.neZero
    obtain ⟨_,c⟩ := h.exists_chart hp hn hq χ
    rw [Wheel.hub_unique E χ.κ (Wheel.basisEmb _) hub]
    exact c.tables hn
  · intro n hp hn
    have : NeZero n := ⟨by omega⟩
    exact h.density hp hn

theorem realization : Realization p E.spec := by
  intro D _ _ hp
  obtain ⟨n,q,Z,pp,hn,hq,_,⟨I,f,ne,⟨e⟩⟩,⟨i⟩⟩ := h.prescribe p D hp
  exact ⟨n,q,Z.spec,pp,by omega,hq,Z.spec_isAV,⟨I,f,ne,⟨GS.specIso e⟩⟩,
    fun C => ⟨i.trans (shaPSpec Z p C).symm⟩⟩

theorem result : Result E.spec P.spec y := ⟨h.iso, fun p => ⟨_,h.tower p⟩, h.realization⟩

end Beacon
end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
