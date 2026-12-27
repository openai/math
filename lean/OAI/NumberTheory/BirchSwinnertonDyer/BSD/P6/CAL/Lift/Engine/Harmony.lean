module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Reg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Maximum

/-!
# The projection and lift, given symmetry of the full kernel (proved separately)
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

def hall (v z : ℍ) := ∑' M : Rack, atom .tone M v z

def Auburn : Prop := ∀ v z, hall v z = hall z v

theorem hall_sum (v z) :
    HasSum (fun M : Rack => atom .tone M v z) (hall v z) :=
  ((atom_sum v z .tone).subtype _).hasSum

theorem hall_roll (γ : SL(2,ℤ)) (hg : γ ∈ grp) (v z : ℍ) :
    hall (γ • v) z = hall v z := by
  unfold hall
  rw [← (rollRack hg).tsum_eq]
  exact tsum_congr (fun _ => atom_roll ..)

theorem beat_half : beat (1/2) = -1 := by
  rw [beat,show 2*π*ii*(1/2) = π*ii by ring, Complex.exp_pi_mul_I]

theorem beat_seven_half (k : ℤ) :
    beat ((7/2)*(k : ℂ)) = if Odd k then -1 else 1 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [show (7/2 : ℂ)*↑(2*m+1) = (1/2) + ↑(7*m+3) by push_cast; ring,
      beat_add_int,beat_half]
  · obtain ⟨m,rfl⟩ := Int.not_odd_iff_even.mp h
    rw [show (7/2 : ℂ)*↑(m+m) = ↑(7*m) by push_cast; ring, beat_int]

private theorem jump (M : Mat) (v z : ℍ) :
    atom .tone M v ((7/2:ℝ) +ᵥ z) =
    atom .tone M v z * (if Odd M.det then -1 else 1) := by
  have e : phase M v ((7/2:ℝ) +ᵥ z) = phase M v z + (7/2)*M.det := by
    rw [phase_z,phase_z]
    simp
    ring
  rw [atom,e,beat_add,beat_seven_half,atom, mul_assoc]
  simp

theorem project (v z : ℍ) :
    hall v z - hall v ((7/2:ℝ) +ᵥ z) = 2 * choir .tone v z := by
  have h (y) : HasSum ({M | level M}.indicator (fun M => atom .tone M v y)) (hall v y) :=
    hasSum_subtype_iff_indicator.mp (hall_sum ..)
  have k : HasSum ({M | live M}.indicator (fun M => atom .tone M v z)) (choir .tone v z) :=
    hasSum_subtype_iff_indicator.mp (choir_sum ..)
  refine ((h z).sub (h ((7/2:ℝ) +ᵥ z))).unique ((k.mul_left _).congr_fun ?_)
  intro M
  by_cases l : level M <;> by_cases o : Odd M.det <;> simp [l,o,live,jump]
  ring

theorem choir_automorphic (ha : Auburn) (v) :
    Invariant grp 0 (choir .tone v) := by
  have h : Invariant grp 0 (hall v) := by
    rw [invariant_zero_iff]
    intro γ hg z
    rw [ha v (γ • z),hall_roll γ hg,ha z v]
  have k := half_invariant (by decide : 4 ∣ (32:ℕ)) h
  rw [invariant_zero_iff] at h k ⊢
  intro γ hg z
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← project, ← project,h γ hg,k γ hg]

variable {v : ℍ} {c : ℂ} {f h : ℍ → ℂ}

theorem safe_at (hv : Clear v) (j) : Safe (fun _ : Unit => choir j v) := by
  obtain ⟨K,n,_,s⟩ := safe_near hv
  exact (s j).comp (fun _ => ⟨v,mem_of_mem_nhds n⟩)

theorem tone_lim (hs : Shadow c f h) (hv : Clear v) :
    Tendsto (fun T => trunc T (fun z => h z * choir .tone v z)) atTop
      (𝓝 (chord h (choir .tone) v)) :=
  reg_tendsto hs (safe_at hv .tone)

theorem tone_mixed (ha : Auburn) (hs : Shadow c f h) (hf : IsCuspForm grp 2 f)
    (hv : Clear v) :
    chord h (choir .vBD) v = 0 :=
  reg_eq_zero_of_scaled (pow_ne_zero _ (im_c_ne v))
    (transfer hs hf (choir_z v) (choir_automorphic ha v) (safe_at hv .tone).toSoft
      (choir_low v) (safe_at hv .zD))

theorem tone_harmonic (ha : Auburn) (hs : Shadow c f h) (hf : IsCuspForm grp 2 f)
    (hv : Clear v) :
    InnerProductSpace.HarmonicAt (chord h (choir .tone) ∘ ofComplex) v := by
  obtain ⟨K,n,k,s⟩ := safe_near hv
  refine writes_harmonic (d := chord h (choir .vD)) (interior_mem_nhds.mpr n) ?_ ?_
  · intro x hx
    exact ⟨_,writes_chord hs (mem_interior_iff_mem_nhds.mp hx)
      (s .tone) (s .vD) (s .vB) choir_v⟩
  · intro x hx
    exact ⟨_,(writes_chord hs (mem_interior_iff_mem_nhds.mp hx)
      (s .vD) (s .vDD) (s .vBD) choir_vv).adjust rfl
        (tone_mixed ha hs hf (k x (interior_subset hx)))⟩

theorem tone_cap (hs : Shadow c f h) (γ : SL(2,ℤ)) :
    ∃ a M, ∀ v ∈ verticalStrip 32 a,
      Clear (γ • v) ∧ ‖chord h (choir .tone) (γ • v)‖ ≤ M / v.im := by
  obtain ⟨a,ha,k⟩ := cusp_gap γ
  obtain ⟨M,b⟩ := safe_bound hs (safe_weighted (Playing.strip γ ha) k .tone)
  refine ⟨a,M,fun v hv => ?_⟩
  let i : verticalStrip 32 a := ⟨v,hv⟩
  have q : Clear (γ • v) := k.clear i
  refine ⟨q,?_⟩

  rw [le_div_iff₀ v.im_pos,mul_comm,
    show v.im = ‖(v.im : ℂ)‖ by simp [abs_of_pos v.im_pos], ← norm_mul, chord,
    ← reg_scale _ (tone_lim hs q)]
  exact b i

theorem tone_sings (hs : Shadow c f h) (v : ℍ) :
    ∃ M, ∀ᶠ y in 𝓝[≠] v, Clear y ∧
      ‖chord h (choir .tone) y + 4 * (charge v : ℂ) * Real.log ‖(y : ℂ) - v‖‖ ≤ M := by
  obtain ⟨K,n,k,g⟩ := local_gap v
  have p := Playing.compact k
  have s : Soft (fun y : K => choir .tone y) := by
    simpa only [Complex.ofReal_one,one_mul] using p.soft .tone
  obtain ⟨A,a⟩ := residual hs s (fun y => accent v y)
    (fun y => (accent_cont v y).continuousOn) (accent_horizontal p g)
  obtain ⟨B,b⟩ := accent_near v
  refine ⟨A + B,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds n,self_mem_nhdsWithin,b] with y hy ne b
  let i : K := ⟨y,hy⟩
  have q : Clear y := g.clear_near i ne
  refine ⟨q,le_of_tendsto ((tone_lim hs q).add_const _).norm ?_⟩
  filter_upwards [eventually_ge_atTop 1,b] with T ht b
  rw [add_comm] at b
  rw [← sub_add_add_cancel _ _ (∫ t : ℝ in 1..T, accent v y t / (t : ℂ)^2)]
  exact (norm_add_le ..).trans (add_le_add (a i T ht) b)

theorem tone_echoes (ha : Auburn) (hs : Shadow c f h) (hf : IsCuspForm grp 2 f) :
    Echoes (chord h (choir .tone)) where
  invariant := by
    intro γ hg v
    simp only [chord,choir_invariant γ hg]
  harmonic _ := tone_harmonic ha hs hf
  sings := tone_sings hs
  cap := tone_cap hs

/-- Evaluation of the lift off its singularities. -/
theorem lift_value (ha : Auburn) (hs : Shadow c f h) (hf : IsCuspForm grp 2 f)
    {G} (hg : Peals G) (hv : Clear v) :
    Tendsto (fun T => trunc T (fun z => h z * choir .tone v z)) atTop
      (𝓝 (4 * (G v : ℂ))) := by
  rw [← (tone_echoes ha hs hf).compare hg hv]
  exact tone_lim hs hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
