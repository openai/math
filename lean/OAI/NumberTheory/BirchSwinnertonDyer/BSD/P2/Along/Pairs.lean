module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Half
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo

/-!
# Paired evaluations for a fine edge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along

open Filter Topology
open scoped Classical

open Real Set

private def depth (F : Level) (R t : ℝ) : ℝ := t * F.degree / (2 * R)

private lemma orthog {X : Tick} {A : Pole} (hA : 0 ≤ A)
    (h : ∀ u ∈ X.cell.set, A (.inr u) ≤ 0) :
    X.pole ⊓ A = 0 := by
  refine le_antisymm ?_ (le_inf X.nonneg hA)
  rintro (w|u)
  · exact (min_le_left ..).trans_eq (X.isAnchor w)
  · by_cases e : 0 < X.pole (.inr u)
    · exact (min_le_right ..).trans (h u (Tick.pole_inr_pos.mp e))
    exact (min_le_left ..).trans (not_lt.mp e)

private lemma ticks (F : Level) (m : Pole) (hm : 0 ≤ m) (D : ℝ) (hD : 0 < D) :
    ∃ c : ℕ → ℝ, ∀ r t : ℝ, 0 < r → r < D → 0 < t →
    ∃ X : ℕ → Tick, (∀ i, (X i).pole.width = t) ∧
      (Pairwise fun i j => (X i).pole ⊓ (X j).pole = 0) ∧
      (∀ i, (X i).pole ⊓ m = 0) ∧
      (∀ i, (X i).depth = depth F r t) ∧
      ∀ i u, u ∈ closure (X i).cell.set →
        u.t ∈ Icc (c i - r) (c i + r) ∧ F.res u.g = 1 ∧ 1 ≤ u.R := by
  obtain ⟨B,hB,bound⟩ := m.exists_timeBound
  let c (i : ℕ) := B + D + i * (2*D)
  refine ⟨c, fun r t hr hrd ht => ?_⟩
  have df : 0 < (F.degree : ℝ) := by exact_mod_cast F.degree_pos
  let X (i : ℕ) : Tick :=
    ⟨⟨F,1,c i - r,c i + r,by linarith⟩, depth F r t, by unfold depth; positivity⟩
  have lo (i) : B ≤ c i - r := by unfold c; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  refine ⟨X, ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · intro i
    simp [X, Tick.pole, TimeCell.mass, TimeCell.dur, depth]
    field_simp; ring
  · suffices ∀ i j, i < j → (X i).pole ⊓ (X j).pole = 0 by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h|h
      · exact this i j h
      · rw [inf_comm]; exact this j i h
    intro i j hij
    apply orthog (X j).nonneg
    intro u hu
    by_contra! h
    have h₁ : u.t < c i + r := hu.1.2
    have h₂ : c j - r ≤ u.t := (Tick.pole_inr_pos.mp h).1.1
    unfold c at h₁ h₂
    nlinarith [show (i:ℝ)+1 ≤ j by exact_mod_cast hij]
  · intro i
    apply orthog hm
    intro u hu
    by_contra! h
    exact (bound u h.ne').not_ge (((lo i).trans hu.1.1).trans (le_abs_self _))
  · intro i u hu
    obtain ⟨h,e⟩ := (TimeCell.mem_closure_set ..).mp hu
    exact ⟨h,e,one_le_exp ((hB.trans (lo i)).trans h.1)⟩


variable {F : Level} {δ z h η t s : ℝ} {m : Pole}

private lemma room (d : 0 < δ) (u : 2*δ ≤ η) (v : η < 1/4) :
    (1-η) + exp (δ/2) * (η/2) < exp (-δ/2) := by
  have : exp (δ/2) < (3:ℝ)/2 := by
    refine (exp_bound_div_one_sub_of_interval' (by linarith) (by linarith)).trans ?_
    rw [div_lt_iff₀ (by linarith)]
    linarith
  nlinarith [add_one_le_exp (-δ/2)]

private lemma depth_le {x : ℝ} (F : Level) (d : 0 < δ) (hx : 0 < x)
    (ht : t ≤ x^2*z) :
    depth F (x*δ/2) t ≤ x * (F.degree*z/δ) := by
  unfold depth
  calc
    _ ≤ x^2*z * F.degree / (2 * (x*δ/2)) := by gcongr
    _ = _ := by field_simp

private lemma pairs {p : Seam} (f : Fine F δ z h p) (u : 2*δ ≤ η) (v : η < 1/4)
    (hm : 0 ≤ m) (ht : 0 < t) (ht' : t ≤ (1-η)^2*z)
    (hs : 0 < s) (hs' : s ≤ (η/2)^2*z) :
    ∃ X Y : ℕ → Tick,
      (∀ i, (X i).pole.width = t) ∧ (∀ i, (Y i).pole.width = s) ∧
      (Pairwise fun i j => (X i).pole ⊓ (X j).pole = 0) ∧
      (Pairwise fun i j => (Y i).pole ⊓ (Y j).pole = 0) ∧
      (∀ i, (X i).pole ⊓ m = 0) ∧ (∀ i, (Y i).pole ⊓ m = 0) ∧
      ∀ i, p.Qual (X i) (Y i) := by
  have d := f.pos
  let D := δ/2
  let R := (1-η)*δ/2
  let S := (η/2)*δ/2
  have hx : 0 < 1-η := by linarith
  have hy : 0 < η/2 := by linarith
  have r : 0 < R := by unfold R; positivity
  have s₀ : 0 < S := half_pos (mul_pos hy d)
  have small : R+S ≤ (1-δ)*δ/2 := by unfold R S; nlinarith
  have small' : R+S ≤ D := small.trans (by unfold D; nlinarith)
  obtain ⟨c,go⟩ := ticks F m hm D (half_pos d)
  obtain ⟨X,wx,dx,fx,depX,cx⟩ := go R t r (by linarith) ht
  obtain ⟨Y,wy,dy,fy,depY,cy⟩ := go S s s₀ (by linarith) hs
  refine ⟨X,Y,wx,wy,dx,dy,fx,fy,fun i => ?_⟩
  let H := F.degree*z/δ
  have pos : 0 < H := div_pos (mul_pos (by exact_mod_cast F.degree_pos) f.z_pos) d
  let L := exp (-δ/2)*H
  have room : (X i).depth + exp D * (Y i).depth < L := by
    rw [depX,depY]
    calc
      _ ≤ (1-η)*H + exp D*((η/2)*H) :=
        add_le_add (depth_le F d hx ht')
          (mul_le_mul_of_nonneg_left (depth_le F d hy hs') (exp_pos _).le)
      _ = ((1-η) + exp D * (η/2))*H := by ring
      _ < _ := mul_lt_mul_of_pos_right (room d u v) pos
  let ε := L - (X i).depth - exp D * (Y i).depth
  have hε : 0 < ε := by unfold ε; linarith only [room]
  refine ⟨ε,hε, fun u hu v hv => ?_⟩
  obtain ⟨⟨ux,xu⟩,ug,hru⟩ := cx i u hu
  obtain ⟨⟨vy,yv⟩,vg,_⟩ := cy i v hv
  have z := f.plateau (u/v) (by rw [TimeType.div_t, abs_le]; constructor <;> linarith)
    (by simp [ug,vg])
  have hv' : v.R ≤ u.R * exp D := by
    rw [TimeType.R, TimeType.R, ← exp_add, exp_le_exp]
    linarith
  calc
    _ ≤ u.R * (X i).depth + u.R * exp D * (Y i).depth + u.R * ε :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hv' (Y i).pos.le))
        (le_mul_of_one_le_left hε.le hru)
    _ = u.R * L := by unfold ε; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left z u.R_pos.le

private lemma round_down {M x : ℝ} (hM : 1 ≤ M) (hx : 0 < x) (hi : x ≤ z) :
    ∃ a : ℕ, 0 < a ∧ ∃ t > 0, a*t = M ∧ t ≤ x ∧ x/(1+z) ≤ t := by
  let a := ⌈M/x⌉₊
  have m : 0 < M := by linarith
  have lo : M/x ≤ a := Nat.le_ceil _
  have ha : 0 < (a:ℝ) := (div_pos m hx).trans_le lo
  refine ⟨a,by exact_mod_cast ha, M/a,div_pos m ha,mul_div_cancel₀ _ ha.ne',?_,?_⟩
  · rwa [div_le_iff₀ ha, mul_comm, ← div_le_iff₀ hx]
  · rw [div_le_div_iff₀ (by linarith : 0 < 1+z) ha]
    calc
      _ ≤ x * (M/x + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_pos m hx).le).le hx.le
      _ = M + x := by field_simp
      _ ≤ _ := by nlinarith

private lemma sample {T : TubeSeq} {n : ℕ} (hm : Pole.H ≤ m)
    (f : Fine F δ (T.z n) h (T.edge n)) (u : 2*δ ≤ η) (v : η < 1/4) :
    ∃ q : T.SampleSet n m,
      q.t / T.z n ∈ Icc ((1-η)^2 / (1 + T.z n)) ((1-η)^2) := by
  have hz := f.z_pos
  have small : T.z n ≤ 1 := f.z_le.trans (f.small.trans (by norm_num))
  have g : 0 < η := by linarith [f.pos]
  have M : 1 ≤ m.width := by simpa using Pole.width_le_width hm
  have x : 1/2 ≤ (1-η)^2 := by nlinarith
  have x' : (1-η)^2 ≤ 1 := by nlinarith
  have y : (η/2)^2 < 1/4 := by nlinarith
  have hi := mul_le_of_le_one_left hz.le x'
  obtain ⟨a,ha,t,ht,e,ht',lo⟩ := round_down M (mul_pos (by linarith) hz) hi
  obtain ⟨b,hb,s,hs,e',hs',_⟩ :=
    round_down M (mul_pos (sq_pos_of_pos (half_pos g)) hz) (mul_le_of_le_one_left hz.le (by linarith))
  have lt : s < t := calc
    _ ≤ _ := hs'
    _ < (1/4)*T.z n := mul_lt_mul_of_pos_right y hz
    _ = (1/2)*(T.z n) / 2 := by ring
    _ ≤ (1-η)^2 * (T.z n) / (1+T.z n) := by gcongr; linarith
    _ ≤ _ := lo
  obtain ⟨X,Y,wx,wy,dx,dy,fx,fy,q⟩ := pairs f u v (Pole.H_nonneg.trans hm) ht ht' hs hs'
  refine ⟨⟨a,b,t,s,X,Y,ha,hb,ht,hs,lt,e,e',ht'.trans hi,
    (smul_le_of_le_one_left Pole.H_nonneg small).trans hm,wx,wy,dx,dy,fx,fy,q⟩,
    (le_div_iff₀ hz).mpr ?_,(div_le_iff₀ hz).mpr ht'⟩
  rwa [div_mul_eq_mul_div]

lemma samples {T : TubeSeq} {F : ℕ → Level} {d h : ℕ → ℝ}
    (lim : Tendsto d atTop (𝓝 0))
    (fine : ∀ n, Fine (F n) (d n) (T.z n) (h n) (T.edge n)) :
    T.Samples := by
  intro m hm η hη v
  let g n := max (2*d n) η
  have small (n) : g n < 1/4 :=
    max_lt (by linarith [(fine n).small]) v
  choose q hq using fun n => sample hm (fine n) (le_max_left _ η) (small n)
  have lg : Tendsto g atTop (𝓝 η) := by
    simpa [hη.le] using (lim.const_mul 2).max (tendsto_const_nhds (x := η))
  have hi := (lg.const_sub 1).pow 2
  refine ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ hi
    (fun n => (hq n).1) (fun n => (hq n).2)⟩
  simpa using! hi.div (T.z_tendsto.const_add 1) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along
