module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.EchoGap

/-!
# Light: plateau and detection

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


open scoped NNReal

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


open TimeGroup

variable {c : Bool → Pole K} {q : Pins K} {e : Echo K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  [Group K] [GalCompact K] [BorelSpace K] in
private lemma double_plateau (h : MaxPlateau F q.v q.x q.y) :
    MaxPlateau ((2:ℝ≥0) • F) q.v (2*q.x) (2*q.y) := by
  obtain ⟨k,b,m⟩ := h
  refine ⟨k,b,fun a t => ?_⟩
  rw [mul_div_assoc,Profile.smul_apply]
  rw [NNReal.coe_ofNat,mul_left_comm _ (2:ℝ)]
  obtain ⟨x,y⟩ := max_le_iff.mp (m a t)
  exact max_le (mul_le_mul_of_nonneg_left x (by norm_num))
    (mul_le_mul_of_nonneg_left y (by norm_num))

namespace Lit
variable (l : p.Lit R)
include l

variable [R.Valid]

lemma pool_plateau (f : Gentle F) (h : MaxPlateau F q.v q.x q.y) (d) :
    p.channel q ((2:ℝ≥0) • F) d = p.base q d := by
  have g := f.smul (2:ℝ≥0)
  obtain ⟨r,t⟩ := g.exists_rated R
  let u := r + 2*q.x + 2*q.y
  have guard : R.catalog.PulseGuard (0,Pi.single false q.a) (0,Pi.single true q.b)
      ((2:ℝ≥0) • F,0) u := by
    have a := Rates.pulse_plateau (show (1:ℝ≥0)/2 + 1/2 = 1 by norm_num)
      (mul_nonneg (by norm_num) q.nx) (mul_nonneg (by norm_num) q.ny)
      (double_plateau h) t le_rfl
    simpa [← mul_assoc,Pins.a,Pins.b,coin] using a
  refine le_antisymm (sup_le (l.drift_high (l.grows_z g) u (fun c s w => ?_)) le_rfl)
    base_le_channel
  have i := l.guard guard Gentle.zero Gentle.zero g w.1 w.2
  simp only [l.z_zero,cut_zero,cut_x,cut_y,sub_zero] at i
  rw [← l.move_base s d]
  exact i.trans le_base

private lemma dense_le (law : SealLaw R) (g : e.Chamber R q.v)
    (h : MaxPlateau e.P q.v q.x q.y) {T} (t : Peb T) (tw : T ≤ p.w d)
    (tc : ∀ i, T ≤ p.tooth q d e i) (ε : ℝ) (pos : 0 < ε) :
    spanLen T - spanLen (T ⊓ p.base q d) ≤ 2 * ε * q.y * p.f d := by
  have f := g.comb.large.gentle
  obtain ⟨n,z⟩ := g.dense ε pos
  let H i := (2:ℝ≥0) • (e.P ⊓ e.deep i n)
  have k i : Gentle (H i) := (f.inf (g.gentle i n)).smul _
  have r (i a) (h : 0 < H i a) : 0 < e.deep i n a := by
    rw [show H i = (2:ℝ≥0) • _ from rfl, Profile.smul_apply] at h
    have j : e.P ⊓ e.deep i n ≤ e.deep i n := inf_le_right
    exact (pos_of_mul_pos_right h (by norm_num)).trans_le (j a)
  have mono {U V : Profile K} (i : U ≤ V) : (2:ℝ≥0) • U ≤ (2:ℝ≥0) • V :=
    fun z => mul_le_mul_of_nonneg_left (i z) (NNReal.coe_nonneg _)
  rw [← l.pool_plateau f h]
  refine (l.channel_gap law (f.smul (2:ℝ≥0)) k ?_ ?_ t tw ?_).trans ?_
  · rintro i j n' ⟨x,t,a,b,u,v,w⟩
    exact g.apart n n' ⟨x,t,a,b,r i a u,r j b v,w⟩
  · intro i
    exact mono inf_le_left
  · intro i
    obtain ⟨m,u⟩ := g.stretch i n (2:ℝ≥0)
    have v : H i ≤ _ := (mono inf_le_right).trans u
    exact (tc i).trans (iInf_le_of_le m (l.channel_anti (k i) (g.gentle i m) v q d))
  · apply mul_le_mul_of_nonneg_right _ (l.f_nonneg d)
    apply mul_le_mul_of_nonneg_right _ q.ny
    simp_rw [H,Profile.mass_smul,NNReal.coe_ofNat,← Finset.mul_sum,← mul_sub]
    exact mul_le_mul_of_nonneg_left z.le (by norm_num)

private lemma detect_here (law : SealLaw R) (g : e.Chamber R q.v)
    (h : MaxPlateau e.P q.v q.x q.y) (d) :
    p.w d ⊓ ⨅ i, p.tooth q d e i ≤ p.base q d := by
  have := l.clear
  let T := p.w d ⊓ ⨅ i, p.tooth q d e i
  have t : Peb T := by
    unfold T
    cases isEmpty_or_nonempty e.I
    · simpa using l.small d
    · rw [inf_iInf]
      exact Peb.iInf (l.small_tooth g d)
  have u : Peb (T ⊓ p.base q d) := by
    rw [← inf_eq_left.mpr (show T ≤ p.w d from inf_le_left),inf_assoc]
    exact t.inf (l.small_base _ _)
  apply inf_eq_left.mp
  apply u.eq t inf_le_left
  by_contra! lt
  have pos : 0 < 2*q.y*p.f d + 1 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (by norm_num) q.ny) (l.f_nonneg d)) one_pos
  obtain ⟨ε,k,j⟩ := exists_between (div_pos (sub_pos.mpr lt) pos)
  have z := l.dense_le law g h t inf_le_left (fun i => inf_le_right.trans (iInf_le _ i)) ε k
  linarith only [z,k,(lt_div_iff₀ pos).mp j]

lemma detect_tooth (law : SealLaw R) (g : e.Chamber R q.v)
    (h : MaxPlateau e.P q.v q.x q.y) (d) :
    p.pool q d ⊓ ⨅ i, p.tooth q d e i ≤ p.base q d := by
  rintro x ⟨a,b⟩
  obtain ⟨_,s,w⟩ := l.grows_w.drift_mem a
  rw [← l.move_base s d]
  refine l.detect_here law g h _ ⟨w,?_⟩
  simpa only [l.move_tooth g s] using! b

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
