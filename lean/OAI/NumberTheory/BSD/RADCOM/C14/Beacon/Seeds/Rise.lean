module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Seeds.Base

/-!
# Dyadic propagation of movement

Apply the Polar motion estimate to patterns on a grid times a four-choice
letter (and a digit). Depending how we translate, these can realize readings
on this grid or on its double. The digit shear realizes the corresponding
movement in both cases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open OAI.NumberTheory.HeckeWeil.Information OAI.NumberTheory.ShaFiniteness Sheet Real

variable {W : Coh} [W.Metric] {G : Type} [AddCommGroup G] {D : ℕ}
  {σ : Type} {p : Polar W G D σ} {q : Param}
  {K : W.Book} {α α' : Type}

namespace Seed

private abbrev Aux (q : Param) := Digit q × Fin 4

variable (s : Seed p q)
  {U V : Type} [AddCommGroup U] [AddCommGroup V] {n : ℕ}
  (l : Grid G n U)
  (l' : Grid G (2*n) V)

private def z (q : Param) (a : Aux q) (i : Fin 4) : ℤ :=
  if i = a.2 then 1 else 0

private lemma wave_z (g : Fin 4 → G) (x : Aux q × U) :
    wave l (z q) g x = l.val x.2 + g x.1.2 := by
  simp [wave,dot,z,ite_smul]

private def kicked (t : G) (g : Fin 4 → G) (x : Aux q × U) :=
  wave l (z q) g x + kick q t x.1.1

private lemma shear_exists (q : Param) (t : G) (ht : n • t = 0) :
    ∃ f : Equiv.Perm (Aux q × U), ∀ g, wave l (z q) g ∘ f = kicked l t g := by
  obtain ⟨u,rfl⟩ := l.full _ ht
  refine ⟨Pad.shear (fun x => kick q u x.1), fun g => ?_⟩
  funext x
  simp only [Function.comp_apply, Pad.shear_apply, kicked, wave_z, kick, map_add, map_zsmul]
  exact add_right_comm _ _ _

private def smallEq (a : Fin 4 → U) : Aux q × U ≃ Fin 4 × Digit q × U where
  toFun x := (x.1.2,x.1.1,x.2 + a x.1.2)
  invFun y := ((y.2.1,y.1),y.2.2 - a y.1)
  left_inv x := by simp
  right_inv y := by simp

private def bigEq (a : Fin 4 → U) (j : Fin 4 × U ≃ V) : Aux q × U ≃ Digit q × V :=
  (Pad.shear (fun x => a x.2)).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.refl _).prodCongr j))

private lemma binary_four : Binary (Fin 4) := ⟨2, by simp⟩

variable [BackAPI] [Coh.Book.Enc.Laws K] [Fintype U] [Fintype V]

private def contrast (e : K.Enc (Aux q × U)) (t : G) (g : Fin 4 → G) : ℝ :=
  (s.image e (wave l (z q) g)).d₁ (s.image e (kicked l t g))

private lemma contrast_small (hn : n ∣ D) (hH : H q ∣ n)
    (e : K.Enc (Aux q × U)) (b : K.Enc (Digit q × U)) (t : G) (a : Fin 4 → U) :
    s.contrast l e t (Polar.site l 0 a) = s.gap l b t := by
  refine s.dist_pad b e (s.usable_digit l hn hH) (s.usable_joint l hn hH (kick q t))
    (K.encode binary_four) (smallEq a) ?_ ?_
  all_goals
    funext x
    simp [smallEq,kicked,wave_z,Polar.site]

omit [Fintype U] in
private lemma contrast_big (hn : 2*n ∣ D) (hH : H q ∣ 2*n)
    (j : Fin 4 × U ≃ V) (rep : Fin 4 → G)
    (hj : ∀ i u, l'.val (j (i,u)) = l.val u + rep i)
    (e : K.Enc (Aux q × U)) (b' : K.Enc (Digit q × V)) (t : G) (a : Fin 4 → U) :
    s.contrast l e t (Polar.site l rep a) = s.gap l' b' t := by
  refine s.dist_recode b' e (s.usable_digit l' hn hH) (s.usable_joint l' hn hH (kick q t))
    (bigEq a j) ?_ ?_
  all_goals
    funext x
    simp [bigEq,kicked,wave_z,Polar.site,hj,add_assoc]

private lemma step [NeZero n] (hn' : 2*n ∣ D) (hH : H q ∣ n)
    (v : σ) {J w} (motion : p.Motion J w 4)
    (hd : depth 4 w n ∈ Set.Ioc 0 0.1)
    (b : K.Enc (Digit q × U)) (b' : K.Enc (Digit q × V))
    (t : G) (ht : n • t = 0) :
    s.gap l b t ≤ s.gap l' b' t + 4 * fee q J 4 1 w n := by
  have dn : n ∣ 2*n := dvd_mul_left _ _
  have hn := dn.trans hn'
  obtain ⟨j,rep,hj,hr⟩ := dyad_equiv (p.c v) l l' hn'
  obtain ⟨f,hf⟩ := shear_exists l q t ht
  let e := K.encode ((binary_four.prod b.binary).equiv (smallEq 0).symm)
  let S := {g : Fin 4 → G | ∀ i, (2*n) • g i = 0}
  have glow := s.glow l hn hH (z q) e (by decide) le_rfl
    (by intro a i; unfold z; split <;> norm_num) S (fun _ h => h)
  have move (g) :
      let y := s.image e (wave l (z q) g)
      y.d₁ ((W.Harr (e.arrow e f)).act y) = s.contrast l e t g := by
    dsimp only
    rw [s.act_image e e (s.usable_wave l hn hH (z q) g), hf]
    rfl
  have small (a) : Polar.site l 0 a ∈ S := by
    intro i
    simpa [Polar.site] using Grid.enlarge dn (l.kill (a i))
  have big (a) : Polar.site l rep a ∈ S := by
    intro i
    rw [Polar.site, smul_add, Grid.enlarge dn (l.kill (a i)), hr, zero_add]
  simpa only [Nat.cast_ofNat] using
    motion.transfer glow l hn (by simpa using hd) (W.Harr (e.arrow e f)) (by wt) (by wt)
      0 rep _ _ small big
      (fun a => (move _).trans (s.contrast_small l hn hH e b t a))
      (fun a => (move _).trans (s.contrast_big l l' hn' (hH.trans dn) j rep hj e b' t a))

include l in
omit [BackAPI] [Fintype U] in
lemma grid_binary (hn : n ∣ D) {j} (eqn : N q j = n) (c : Chart G D) :
    Binary U := by
  subst n
  refine ⟨(initialExp q + j) * 2, ?_⟩
  rw [l.card c hn, N_dyadic, pow_mul]

lemma rise (b : K.Enc (Digit q × U))
    (v : σ) {J : ℝ} (hJ : J ≤ q.t) (ready : p.Ready J)
    (hn : n ∣ D) {j} (eqn : N q j = n) :
    ∃ t, B q • t = 0 ∧ 1e-17 + 1e-23 / (j+1) ≤ s.gap l b t := by
  induction j generalizing n U with
  | zero =>
    rw [N_zero] at eqn
    subst n
    obtain ⟨t,ht,h⟩ := s.base l b hn v
    exact ⟨t,ht,le_trans (by norm_num) h⟩
  | succ j ih =>
    rw [N_succ] at eqn
    subst n
    have hn' : N q j ∣ D := dvd_of_mul_left_dvd hn
    obtain ⟨ll,_⟩ := (p.c v).sub_exists (torGrid (N q j)) hn'
    let bb := K.encode ((digit_binary q).prod (grid_binary ll hn' rfl (p.c v)))
    obtain ⟨t,ht,h⟩ := ih ll bb hn' rfl
    refine ⟨t,ht,?_⟩
    have hb := B_dvd_N q j
    have leap := s.step ll l hn ((H_dvd_B q).trans hb) v (ready.motion _ (width_one q j))
      (depth_step q j) bb b t (Grid.enlarge hb ht)
    have fee := fee_step q j ⟨ready.one,hJ⟩
    have e : (1e-23 : ℝ) / (j+1) = 1e-23 / ((j+1)*(j+2)) + 1e-23 / (j+2) := by field_simp; ring
    push_cast
    rw [show (j:ℝ)+1+1 = j+2 by ring]
    rw [e] at h
    linarith only [h,leap,fee]

end Seed
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
