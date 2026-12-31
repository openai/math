module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stride
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Face.Integral

/-!
# Preparing narrow beats
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

variable {p : ℕ} [Fact p.Prime]

/-- On a sector U, a family of jump test data adequate to shift by a given light.
One choice near each face. -/
def Clef (U : Sector p) (z : Light p) (t a b : ℝ) : Prop :=
  ∀ f : Face p, ∃ V : Spot p, f ∈ V ∧ ∃ J : JumpData p,
    U.ind * Light.teich J.value = U.ind * z ∧
    J.Stride (V.lens t) a b ∧
    ∀ x ∈ U, x.face ∈ V → J.Good t x

namespace Clef

variable {c : TiltO p}

theorem center (hc : c ≠ 0) (f : Face p) (t) :
    ∃ V : Spot p, f ∈ V ∧ ∃ z : Intpt,
      (V.lens t).ge z (tv c) ∧ (V.lens t).le z (tv c) ∧
      ∀ g ∈ V, ‖g.eval z - Tilt.sharp c.val‖ ≤ (p:ℝ)⁻¹ := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have sharp : ‖Tilt.sharp c.val‖ = Real.exp (-tv c * Real.log p) := by
    rw [Tilt.norm_sharp,mul_comm,← Real.rpow_def_of_pos hp]
    exact depth_tv hc
  obtain ⟨z,h⟩ := f.approximate (Tilt.sharp c.val) (by rw [Tilt.norm_sharp]; exact c.property)
    (lt_min (inv_pos.mpr hp) (show 0 < ‖Tilt.sharp c.val‖ by rw [sharp]; positivity))
  have eq : ‖f.eval z‖ = Real.exp (-tv c * Real.log p) := by
    rw [← sharp, ← norm_neg (Tilt.sharp c.val)]
    apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
    rw [norm_neg, ← sub_eq_add_neg]
    exact (lt_min_iff.mp h).2.trans_le (le_max_right ..)
  have nz : z ≠ 0 := by
    intro h
    rw [h,ZeroMemClass.coe_zero,map_zero,norm_zero] at eq
    exact (Real.exp_pos _).ne eq
  obtain ⟨K,k⟩ := (Face.step_iff _).mp (Face.step_eval p z)
  let V : Spot p := Spot.cell K (f.loc K)
  have iv (g : Face p) (hg : g ∈ V) : g.eval z = f.eval z := k hg
  have v (g : Face p) (hg : g ∈ V) : g.abv z = Real.exp (-tv c * Real.log p) := by
    rw [← g.norm_eval,iv g hg,eq]
  refine ⟨V,rfl,z,fun g hg => (v g hg).le, ⟨nz,fun g hg => (v g hg).ge⟩,fun g hg => ?_⟩
  rw [iv g hg]
  exact (lt_min_iff.mp h).1.le

theorem wind_eq (c : TiltO p) (n : ℕ) :
    wind n c = c ^ (p^n) := by
  rw [wind,zpow_natCast]
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ,pow_mul]
    change frobeniusEquiv (TiltO p) p ((frobeniusEquiv (TiltO p) p ^ n) c) = _
    rw [ih,frobeniusEquiv_apply,frobenius_def]

variable {U : Sector p} {z : Light p} {t a b B : ℝ}

/-- A sector confined to a single narrow beat and scalar. -/
theorem narrow (ht : 0 ≤ t) (hc : c ≠ 0) {j : ℤ} (long : t+8 ≤ B)
    (phase : ∀ x ∈ U, |beat j x - B| ≤ 1)
    (fast : a ≤ (B-7) * tv c) (slow : (B+3) * tv c ≤ b)
    (level : U.ind * Light.teich (wind j c) = U.ind * z) :
    Clef U z t a b := by
  obtain ⟨N,hn⟩ := exists_nat_gt (B+3)
  have hN : (0 : ℚ) < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  obtain ⟨i,-,e⟩ := exists_aperture hN 0
  rw [Rat.cast_natCast] at e
  intro f
  obtain ⟨V,hf,Z,lo,hi,v⟩ := center hc f t
  have fit : FitsMark i 0 1 := ⟨le_rfl,zero_le_one,by linarith⟩
  have big : FitsMark i (B-2) 5 := ⟨by linarith,by norm_num,by linarith⟩
  refine ⟨V,hf,⟨i,j,0,1,B-2,5,5,c,Z,fit,big⟩,level,?_,?_⟩
  · refine ⟨rfl,rfl,rfl,by dsimp; norm_num,by dsimp; linarith,⟨N,e⟩,
        tv c,tv_nonneg _,lo,hi,?_,?_⟩
      <;> dsimp <;> linarith only [fast, slow]
  · intro x hx hg
    obtain ⟨lo',hi'⟩ := abs_le.mp (phase x hx)
    refine ⟨?_,?_,?_,?_,v _ hg⟩ <;> dsimp <;> linarith only [lo',hi',long]

theorem phase {K : GField} {s : Finset ℝ} (i : Slab p K s) {j : ℤ}
    (mesh : i.hi - i.lo ≤ ((p : ℝ)^j)⁻¹)
    (x) (hx : x ∈ i.tile) :
    |beat j x - beat j i.sample| ≤ 1 := by
  have hp : 0 < (p : ℝ)^j := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [beat,beat, ← mul_sub,abs_mul,abs_of_pos hp, mul_comm, ← le_div_iff₀ hp,one_div]
  apply le_trans _ (i.speed_gap.trans mesh)
  obtain ⟨a,b⟩ := i.speed_mem hx
  obtain ⟨c,d⟩ := i.speed_mem i.sample_mem
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem slow_root {c : TiltO p} (hc : c ≠ 0) (n : ℕ) (x : Ray p) :
    ∃ d : TiltO p, d ≠ 0 ∧ wind n d = c ∧
      beat n x * tv d = x.h * tv c := by
  obtain ⟨d,rfl⟩ := (wind n).surjective c
  have hd : d ≠ 0 := by rintro rfl; exact hc (map_zero _)
  refine ⟨d,hd,rfl,?_⟩
  rw [wind_eq,tv_pow hd,beat,zpow_natCast,Nat.cast_pow]
  ring

theorem partition (ht : 0 ≤ t)
    {z : Tone p} (paced : Paced z a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K s, ∀ i : Slab p K s, Clef i.tile (Light.lift z) t (a-ε) (b+ε) := by
  let m := max (t+8) (7*b/ε)
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (m*p) hp
  have hp' : 0 < (p : ℝ) := zero_lt_one.trans hp
  obtain ⟨K,s₀,h⟩ := Light.stop (Light.lift z)
  obtain ⟨s,sub,mesh⟩ := Slab.exists_mesh p
    (inv_pos.mpr (zpow_pos hp' (n : ℤ))) s₀
  refine ⟨K,s,fun i => ?_⟩
  obtain ⟨c,hc,eq,r⟩ := slow_root (paced.nz i.sample) n i.sample
  have high : m < beat n i.sample := by
    rw [beat,zpow_natCast]
    exact lt_trans (by simpa [div_eq_mul_inv] using (lt_div_iff₀ hp').mpr hn)
      (mul_lt_mul_of_pos_left i.sample.inv_lt_h (pow_pos hp' n))
  obtain ⟨long,big⟩ := max_lt_iff.mp high
  have pos : 0 < beat n i.sample := by linarith only [ht,long]
  have fast := (paced.fast i.sample).trans_eq r.symm
  have slow := r.trans_le (paced.slow i.sample)
  have small : 7 * tv c ≤ ε :=
    le_of_mul_le_mul_left (by linarith only [(div_lt_iff₀ hε).mp big,slow]) pos
  refine narrow ht hc long.le (phase i (mesh _ (Finset.Subset.refl _) K i)) ?_ ?_ ?_
  · linarith only [fast,small]
  · linarith only [slow,small,tv_nonneg c]
  · rw [h K le_rfl s sub i,eq,Light.lift_apply]
    rfl
