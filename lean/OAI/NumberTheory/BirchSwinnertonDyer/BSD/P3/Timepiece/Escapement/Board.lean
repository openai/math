module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Solo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Ground


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open Ramp P2 _root_.CategoryTheory CategoryTheory SharedCat

variable {p : Nat.Primes} {I : Type}

/-- A complete plane of windows along two rates, with spectator data unchanged. -/
structure Board (s : Quad → State p I) (i j : I) (x y : Duration p) : Prop where
  ne : i ≠ j
  nonneg_x : 0 ≤ x
  nonneg_y : 0 ≤ y
  live_i (Q) : (s Q).Live i
  live_j (Q) : (s Q).Live j
  depth_i (Q) : ((s Q).rim i).depth = Q.x.w • x
  depth_j (Q) : ((s Q).rim j).depth = Q.y.w • y
  pole_i (Q Q') :
    ((s Q).rim i).pole + RefinedPole.ofDuration (Q.x.lo • x) =
    ((s Q').rim i).pole + RefinedPole.ofDuration (Q'.x.lo • x)
  pole_j (Q Q') :
    ((s Q).rim j).pole + RefinedPole.ofDuration (Q.y.lo • y) =
    ((s Q').rim j).pole + RefinedPole.ofDuration (Q'.y.lo • y)
  seam (Q Q') : (s Q).seam = (s Q').seam
  rim {k} : k ≠ i → k ≠ j → ∀ Q Q', (s Q).rim k = (s Q').rim k

namespace Board

variable {s : Quad → State p I} {i j : I} {x y : Duration p} (h : Board s i j x y)
include h

theorem swap : Board (fun Q => s Q.swap) j i y x :=
  ⟨h.ne.symm, h.nonneg_y, h.nonneg_x,
    fun _ => h.live_j _, fun _ => h.live_i _,
    fun _ => h.depth_j _, fun _ => h.depth_i _,
    fun _ _ => h.pole_j .., fun _ _ => h.pole_i ..,
    fun _ _ => h.seam ..,
    fun hk hk' _ _ => h.rim hk' hk ..⟩

theorem live (Q Q') (k : I) : (s Q).Live k ↔ (s Q').Live k := by
  by_cases a : k = i
  · simp [a, h.live_i]
  by_cases b : k = j
  · simp [b, h.live_j]
  unfold State.Live
  rw [h.rim a b Q Q']

theorem allLive (Q Q') : (s Q).AllLive → (s Q').AllLive :=
  fun l k => (h.live Q Q' k).mp (l k)

theorem wd_i (Q) : ((s Q).rim i).wd = Q.x.w * mass x := by
  rw [Rim.wd_live _ (h.live_i Q), h.depth_i, Duration.mass_smul]

theorem wd_j (Q) : ((s Q).rim j).wd = Q.y.w * mass y :=
  h.swap.wd_i Q.swap

theorem lower_i (Q Q') :
    ((s Q).rim i).lower + RefinedPole.ofDuration (Q.x.hi • x) =
    ((s Q').rim i).lower + RefinedPole.ofDuration (Q'.x.hi • x) := by
  unfold Rim.lower
  rw [h.depth_i, h.depth_i, Seg.w, Seg.w]
  simpa only [sub_smul, map_sub, sub_sub_eq_add_sub, sub_add_cancel] using h.pole_i Q Q'

theorem lower_j (Q Q') :
    ((s Q).rim j).lower + RefinedPole.ofDuration (Q.y.hi • y) =
    ((s Q').rim j).lower + RefinedPole.ofDuration (Q'.y.hi • y) :=
  h.swap.lower_i Q.swap Q'.swap

variable {Q Q' : Quad}

theorem pole_i_eq (g : Q.x.lo = Q'.x.lo) : ((s Q).rim i).pole = ((s Q').rim i).pole :=
  add_right_cancel (by simpa only [g] using h.pole_i Q Q')

theorem lower_i_eq (g : Q.x.hi = Q'.x.hi) : ((s Q).rim i).lower = ((s Q').rim i).lower :=
  add_right_cancel (by simpa only [g] using h.lower_i Q Q')

theorem rim_i_eq (g : Q.x = Q'.x) : (s Q).rim i = (s Q').rim i :=
  Rim.ext (h.pole_i_eq (congrArg _ g)) (propext (h.live Q Q' i)) (by rw [h.depth_i, h.depth_i, g])

theorem rim_i_le (g : Q.x ≤ Q'.x) : (s Q').rim i ≤ (s Q).rim i := by
  refine ⟨?_, fun _ => h.live_i _, fun _ => ?_⟩
  · apply le_of_add_le_add_right ((h.pole_i Q' Q).le.trans ?_)
    gcongr
    · exact h.nonneg_x
    · exact g.1
  · apply le_of_add_le_add_right ((h.lower_i Q' Q).le.trans ?_)
    gcongr
    · exact h.nonneg_x
    · exact g.2

theorem antitone : Antitone s := by
  intro Q Q' g
  refine ⟨fun k => ?_, (h.seam ..).le⟩
  by_cases a : k = i
  · exact a ▸ h.rim_i_le g.1
  by_cases b : k = j
  · exact b ▸ h.swap.rim_i_le (Q := Q.swap) (Q' := Q'.swap) g.2
  exact (h.rim a b ..).le

theorem solo_j (g : Q.x = Q'.x) : Solo (s Q) (s Q') j := by
  refine ⟨h.seam .., fun {k} b => ?_⟩
  by_cases a : k = i
  · exact a ▸ h.rim_i_eq g
  exact h.rim a b ..

theorem solo_i (g : Q.y = Q'.y) : Solo (s Q) (s Q') i :=
  h.swap.solo_j (Q := Q.swap) (Q' := Q'.swap) g

theorem tw_eq (gl : Q.x.lo = Q'.x.lo) (gr : Q.y.lo = Q'.y.lo) : (s Q).tw = (s Q').tw := by
  refine Twist.ext (funext fun k => ?_) (h.seam ..)
  rw [State.tw_pole, State.tw_pole]
  by_cases a : k = i
  · exact a ▸ h.pole_i_eq gl
  by_cases b : k = j
  · exact b ▸ h.swap.pole_i_eq (Q := Q.swap) (Q' := Q'.swap) gr
  rw [h.rim a b Q Q']

variable [Fintype I] [DecidableEq I]
variable (R : Realization) (c : Nat.Primes) (n : ℕ)

def tiny : Quad := ⟨⟨0, 0, le_rfl⟩, ⟨0, 0, le_rfl⟩⟩

/-- Price density for these two rates (independent of the window `tiny`). -/
def factor : ℝ :=
  let _ := h
  price R c n I * (∏ k ∈ (Finset.univ.erase i).erase j,
    ((s tiny).rim k).wd) * (mass x * mass y)

theorem factor_eq (Q) :
    h.factor R c n = price R c n I * (∏ k ∈ (Finset.univ.erase i).erase j,
      ((s Q).rim k).wd) * (mass x * mass y) := by
  unfold factor
  rw [Finset.prod_congr rfl (fun k hk => congrArg Rim.wd
    (h.rim (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1 tiny Q))]

theorem factor_nonneg : 0 ≤ h.factor R c n :=
  mul_nonneg (mul_nonneg (price_nonneg ..) (Finset.prod_nonneg fun _ _ => Rim.wd_nonneg _))
    (mul_nonneg (map_nonneg _ h.nonneg_x) (map_nonneg _ h.nonneg_y))

theorem factor_swap : h.swap.factor R c n = h.factor R c n := by
  rw [h.swap.factor_eq R c n tiny, h.factor_eq R c n (Quad.swap tiny), Finset.erase_right_comm]
  ac_rfl

end Board

namespace Drama

variable [Fintype I] [LinearOrder I]
variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable (A : Drama R z c p n) (B : Block z I)

def windows (s : Quad → State p I) (h : Antitone s) : WSys (Cinema R) where
  obj Q := A.obj B (s Q)
  arr g := A.arr B (h g)
  arr_id _ := A.arr_refl B _
  arr_comp g k := A.arr_comp B (h g) (h k)

variable {s : Quad → State p I} {i j : I} {x y : Duration p} (h : Board s i j x y)

theorem board_length (Q) :
    len (A.obj B (s Q)) = h.factor R c n * Q.x.w * Q.y.w := by
  rw [len_obj, ← Finset.univ.mul_prod_erase _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.ne.symm, Finset.mem_univ j⟩),
    h.wd_i, h.wd_j, h.factor_eq R c n Q]
  ring

private theorem suffix_x {Q Q'} (g : Q ≤ Q') (gr : Q.y = Q'.y)
    (gl : Q.x.hi = Q'.x.hi) : Mono (A.arr B (h.antitone g)) :=
  A.mono_suffix B _ (h.solo_i gr.symm) (h.live_i Q') (h.lower_i_eq gl.symm)

theorem windows_exact :
    (A.windows B s h.antitone).Exact (h.factor R c n) where
  nonneg := h.factor_nonneg ..
  length := A.board_length B h
  pre {Q Q'} g := A.epi_press B (h.antitone g.le) (h.live _ _) (h.tw_eq g.1.1.symm g.2.1.symm)
  suf {Q Q'} g := by
    -- Q'.Suf Q, Q ≤ Q'
    let P : Quad := ⟨Q.x, Q'.y⟩
    have l : Q ≤ P := ⟨le_rfl, g.2.le⟩
    have r : P ≤ Q' := ⟨g.1.le, le_rfl⟩
    have hm : Mono (A.arr B (h.antitone r)) := A.suffix_x B h r rfl g.1.2.symm
    have : Mono (A.arr B (h.antitone l)) :=
      A.suffix_x B h.swap (Q := Q.swap) (Q' := P.swap) ⟨g.2.le, le_rfl⟩ rfl g.2.2.symm
    rw [show (A.windows B s h.antitone).arr g.le =
      A.arr B (h.antitone r) ≫ A.arr B (h.antitone l) from (A.arr_comp B ..).symm]
    change Mono (A.arr B (h.antitone r) ≫ A.arr B (h.antitone l))
    infer_instance

end Drama

namespace Board

private def stage (r : Rim p) (x : Duration p) (h : 0 ≤ x) (z : Seg) : Rim p :=
  ⟨r.pole - RefinedPole.ofDuration (z.lo • x), True, z.w • x,
    smul_nonneg z.w_nonneg h, fun e => (e trivial).elim⟩

private theorem on_stage (r : Rim p) (l : r.live) (x : Duration p) (h : 0 ≤ x)
    {a : ℝ} (d : r.depth = a • x) : ∃ z, stage r x h z = r := by
  let z : Seg := ⟨0, max a 0, le_max_right ..⟩
  refine ⟨z, Rim.ext (by simp [stage, z]) (propext (iff_of_true trivial l)) ?_⟩
  simp only [stage, Seg.w, z, sub_zero]
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, d]
  · rw [max_eq_right ha, zero_smul]
    exact le_antisymm r.nonneg (d.trans_le (smul_nonpos_of_nonpos_of_nonneg ha h))

/-- Any single window of the given proportions puts us on some board. -/
theorem through {s : State p I} {i j : I} {x y : Duration p} {a b : ℝ}
    (hij : i ≠ j) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : s.Live i) (hj : s.Live j)
    (dx : (s.rim i).depth = a • x) (dy : (s.rim j).depth = b • y) :
    ∃ t Q, Board t i j x y ∧ t Q = s := by
  classical
  obtain ⟨u, hu⟩ := on_stage _ hi _ hx dx
  obtain ⟨v, hv⟩ := on_stage _ hj _ hy dy
  let t (Q : Quad) : State p I :=
    { rim := fun k => if k = i then stage (s.rim i) x hx Q.x
        else if k = j then stage (s.rim j) y hy Q.y
        else s.rim k
      seam := s.seam
      good := by
        intro k h
        split at h
        · exact False.elim (h trivial)
        split at h
        · exact False.elim (h trivial)
        exact s.good _ h }
  refine ⟨t, ⟨u, v⟩,
    ⟨hij, hx, hy, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩,
    State.ext (funext fun k => ?_) rfl⟩
  · simp [State.Live, t, stage]
  · simp [State.Live, t, stage, hij.symm]
  · simp [t, stage]
  · simp [t, stage, hij.symm]
  · simp [t, stage]
  · simp [t, stage, hij.symm]
  · intro k g f
    simp [t, g, f]
  · simp only [t, hu, hv]
    split_ifs with g f
    · rw [g]
    · rw [f]
    · rfl

end Board
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
