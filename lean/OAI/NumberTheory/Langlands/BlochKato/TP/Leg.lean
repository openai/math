module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Axle
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
# Concrete leg calculus

Frequency bands use `Ioc` (a,b].
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Local Studio

open BKF

/-- Relatively prime away from `p`, with explicit denominator. -/
def Coaway (p : ℕ) {A : Type*} [CommRing A] (x y : A) : Prop :=
  ∃ (m : ℕ) (u v : A), (p : A)^m = x*u + y*v

namespace Coaway
variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B] {x y z : A}

lemma symm (h : Coaway p x y) : Coaway p y x := by
  obtain ⟨m,u,v,h⟩ := h
  exact ⟨m,v,u,h.trans (add_comm ..)⟩

lemma map (h : Coaway p x y) (φ : A →+* B) : Coaway p (φ x) (φ y) := by
  obtain ⟨m,u,v,h⟩ := h
  exact ⟨m,φ u,φ v,by simpa using congrArg φ h⟩

lemma of_dvd (h : Coaway p x y) (e : z ∣ x) : Coaway p z y := by
  obtain ⟨a,rfl⟩ := e
  obtain ⟨m,u,v,h⟩ := h
  exact ⟨m,a*u,v,by rwa [← mul_assoc]⟩

local notation "Q" => Localization.Away (p : A)
local notation "ι" => algebraMap A Q

lemma coprime (h : Coaway p x y) (hp : IsUnit (p : A)) : IsCoprime x y := by
  obtain ⟨m,u,v,h⟩ := h
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp (hp.pow m)
  refine ⟨u*r,v*r,?_⟩
  rw [← hr,h]
  ring

lemma unit : IsUnit (p : Q) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Q) (p : A)

lemma iff_away : Coaway p x y ↔ IsCoprime (ι x) (ι y) := by
  refine ⟨fun h => (h.map _).coprime unit, ?_⟩
  rintro ⟨a,b,h⟩
  let M := Submonoid.powers (p : A)
  obtain ⟨u,v,⟨_,m,rfl⟩,hu,hv⟩ := IsLocalization.surj₂ M _ a b
  have eq : ι ((p : A)^m) = ι (x*u + y*v) := by
    rw [← one_mul (ι (_^_)),← h,map_add,map_mul,map_mul,← hu,← hv]
    dsimp
    ring
  obtain ⟨⟨_,n,rfl⟩,w⟩ := (IsLocalization.eq_iff_exists M _).mp eq
  dsimp at w
  refine ⟨n+m,p^n*u,p^n*v,?_⟩
  rw [pow_add,w]
  ring

lemma pow (h : Coaway p x y) (m n : ℕ) : Coaway p (x^m) (y^n) := by
  rw [iff_away,map_pow,map_pow]
  exact (iff_away.mp h).pow

lemma mul (h : Coaway p x z) (k : Coaway p y z) : Coaway p (x*y) z := by
  rw [iff_away,map_mul]
  exact (iff_away.mp h).mul_left (iff_away.mp k)

lemma steps {X : Type} [Raster X] {f g : Steps X A}
    (h : ∀ t, Coaway p (f t) (g t)) : Coaway p f g := by
  classical
  have chooseAll : ∀ x y : A, ∃ (m : ℕ) (u v : A), Coaway p x y → (p : A)^m = x*u+y*v := by
    intro x y
    by_cases k : Coaway p x y
    · obtain ⟨m,u,v,e⟩ := k; exact ⟨m,u,v,fun _ => e⟩
    · exact ⟨0,0,0,fun h => (k h).elim⟩
  choose m u v e using chooseAll
  let k := f.map₂ g m
  obtain ⟨M,hM⟩ := k.step.finite_range.bddAbove
  let z : Steps X A := k.map (fun n => p^(M-n))
  refine ⟨M,f.map₂ g u * z, f.map₂ g v * z, Steps.ext fun t => ?_⟩
  simp [z]
  have w : (p : A)^M = p^(k t) * p^(M-k t) := by
    rw [← pow_add,Nat.add_sub_of_le (hM (Set.mem_range_self t))]
  change (p : A)^M = _
  rw [w, show (p : A)^(k t) = _ from e _ _ (h t)]
  ring

end Coaway

abbrev Local.Light.Apart {p : ℕ} [Fact p.Prime] (f g : Light p) :=
  Coaway p f g

abbrev Local.Light.spike (p : ℕ) [Fact p.Prime] (i : ℤ) : Light p :=
  Light.const (ξ p i)

namespace ENV
open Light

variable (p : ℕ) [Fact p.Prime] {a b c d : ℝ}

@[simp] lemma leg_self (a : ℝ) : leg p a a = 1 :=
  Steps.ext fun _ => jump_self ..

lemma leg_mul_leg (h : a ≤ b) (k : b ≤ c) :
    leg p a b * leg p b c = leg p a c := by
  apply Steps.ext; intro r
  simpa only [Steps.mul_apply,leg_apply] using jump_mul_jump p (ix_mono r h) (ix_mono r k)

lemma leg_dvd_leg (h : a ≤ b) (k : b ≤ c) (j : c ≤ d) :
    leg p b c ∣ leg p a d := by
  rw [← leg_mul_leg p (h.trans k) j, ← leg_mul_leg p h k]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

lemma tv_spike (i : ℤ) (r : Ray p) : tv (red (spike p i) r) = p^i :=
  tv_eq (depth_ξ p i)

lemma fast_spike (i : ℤ) : Fast (spike p i) (p^i) where
  nonneg := by positivity
  ne _ := (depth_ξ p i).ne_zero
  le r := by rw [tv_spike]; exact mul_le_of_le_one_left (by positivity) r.h_le_one

lemma tv_leg (h : a ≤ b) (r : Ray p) :
    tv (red (leg p a b) r) =
      (hz p (ix p b r) - hz p (ix p a r)) / (p - 1) :=
  tv_eq (depth_jump p (ix_mono r h))

lemma fast_leg (h : a ≤ b) :
    Fast (leg p a b) (2 * max b 0) where
  nonneg := by positivity
  ne r := (depth_jump p (ix_mono r h)).ne_zero
  le r := by
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast Fact.out (p := p.Prime) |>.two_le
    rw [tv_leg _ h, ← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < p - 1)]
    have base (i : Cut) : 0 ≤ hz p i := by
      induction i using WithBot.recBotCoe with
      | bot => simp
      | coe i => rw [hz_coe]; positivity
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (base _)) r.h_pos.le).trans ?_
    rcases le_or_gt b 0 with hb|hb
    · simp [ix_bot.mpr hb, max_eq_right hb]
    rw [max_eq_left hb.le, mul_comm r.h]
    refine (ix_freq r hb).2.trans ?_
    nlinarith

lemma spike_apart {i j : ℤ} (h : i ≠ j) : Apart (spike p i) (spike p j) :=
  (Coaway.iff_away.mpr (ξ_ξ_coprime _ Coaway.unit h)).map Light.const

lemma jump_apart {i j k l : Cut} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    Coaway p (jump p i j) (jump p k l) := by
  apply Coaway.iff_away.mpr
  induction k using WithBot.recBotCoe with
  | bot =>
    have eji := le_antisymm ij (jk.trans bot_le)
    subst j
    rw [jump_self,map_one]
    exact ⟨1,0,by simp⟩
  | coe k =>
    induction l using WithBot.recBotCoe with
    | bot => simp at kl
    | coe l =>
      apply IsCoprime.symm
      apply IsCoprime.of_isCoprime_of_dvd_left _
        (map_dvd _ (jump_assoc p (WithBot.coe_le_coe.mp kl)).dvd)
      rw [map_prod]
      refine IsCoprime.prod_left fun r hr => ?_
      have jr := jk.trans (WithBot.coe_le_coe.mpr (Finset.mem_Ico.mp hr).1)
      exact (jump_ξ_coprime _ Coaway.unit ij (.inl jr)).symm

lemma leg_apart (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    Apart (leg p a b) (leg p c d) :=
  Coaway.steps (fun r => jump_apart p (ix_mono r ab) (ix_mono r bc) (ix_mono r cd))

lemma leg_spin (ab : a ≤ b) (j : ℤ) (r : Ray p) :
    leg p (p^j * a) (p^j * b) r = phi p j (leg p a b r) := by
  rw [leg_apply,leg_apply,phi_jump p (ix_mono r ab),ix_scale,ix_scale]

lemma spike_dvd_leg {U : Sector p} {i : ℤ}
    (freq : ∀ r ∈ U, p^i * r.h ∈ Set.Ioc a b) :
    spike p i ∣ U.ind * leg p a b := by
  apply Steps.dvd_iff.mpr
  intro r
  classical
  rw [Steps.mul_apply,Sector.ind_apply]
  split
  · rename_i h
    rw [one_mul,leg_apply]
    have l := ix_le.mpr (freq r h).1
    have r' := lt_ix.mpr (freq r h).2
    obtain ⟨j,H⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt r')
    rw [← jump_mul_jump p l r'.le]
    refine dvd_mul_of_dvd_right ?_ _
    rw [← H] at r' ⊢
    have lt := WithBot.coe_lt_coe.mp r'
    exact (Finset.dvd_prod_of_mem (ξ p) (Finset.mem_Ico.mpr ⟨le_rfl,lt⟩)).trans
      (jump_assoc p lt.le).symm.dvd
  · simp

lemma leg_dvd_spike {U : Sector p} {i : ℤ} (short : b ≤ p*a)
    (freq : ∀ r ∈ U, p^i * r.h ∈ Set.Ioc a b) :
    leg p a b ∣ U.ind * spike p i := by
  apply Steps.dvd_iff.mpr
  intro r
  classical
  rw [Steps.mul_apply,Sector.ind_apply]
  split
  · rename_i h
    have e := ix_step_at short (freq r h)
    rw [leg_apply,e.1,e.2,one_mul]
    exact (jump_assoc_succ p i).dvd
  · simp

lemma leg_dvd_ind {U : Sector p} (ab : a ≤ b)
    (miss : ∀ r ∈ U, ∀ i : ℤ, p^i * r.h ∉ Set.Ioc a b) :
    leg p a b ∣ U.ind := by
  classical
  refine Steps.dvd_iff.mpr fun r => ?_
  rw [leg_apply,Sector.ind_apply]
  split
  · rename_i h
    have e : ix p b r = ix p a r := by
      refine le_antisymm (cut_le fun i w => ?_) (ix_mono r ab)
      by_contra! k
      exact miss r h i ⟨ix_le.mp k, lt_ix.mp w⟩
    rw [e,jump_self]
  · exact dvd_zero _

/-- Coprime on a sector missing a frequency. -/
lemma spike_leg_apart {U : Sector p} {i : ℤ} (ab : a ≤ b)
    (miss : ∀ r ∈ U, p^i * r.h ∉ Set.Ioc a b) :
    Apart (spike p i) (U.ind * leg p a b + (1 - U.ind)) := by
  classical
  apply Coaway.steps
  intro r
  change Coaway p (ξ p i) _
  simp only [Steps.add_apply,Steps.sub_apply,Steps.mul_apply,Sector.ind_apply,Steps.one_apply]
  split
  · rename_i h
    rw [one_mul,sub_self,add_zero,leg_apply]
    refine Coaway.symm (Coaway.iff_away.mpr (jump_ξ_coprime _ Coaway.unit (ix_mono r ab) ?_))
    by_contra! k
    exact miss r h ⟨ix_le.mp k.2,lt_ix.mp k.1⟩
  · rw [zero_mul,sub_zero,zero_add]
    exact ⟨0,0,1,by simp⟩

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
