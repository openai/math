module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tune


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open H SharedCat

variable {A : Arith}

open MeasureTheory

private lemma trim {p : Profile} (hp : 0 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ r : Profile, 0 ≤ r ∧ r ≤ p ∧ p.mu - r.mu ≤ ε ∧
      ∀ x, 0 < r x → δ ≤ (p x - r x) * x.R := by
  obtain ⟨d,_,hd,hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let f n (x : TimeAxis) := max 0 (p x - d n / x.R)
  have nn n x : 0 ≤ f n x := le_max_left ..
  have le n x : f n x ≤ p x :=
    max_le (hp _) (sub_le_self _ (div_nonneg (hd n).le x.R_pos.le))
  obtain ⟨F,hF⟩ := p.level
  let r (n) : Profile :=
    { toFun := f n
      level' := ⟨F,fun {x y} e => by
        have eq : x.R = y.R := by simpa using congrArg TimeType.R e
        simp only [f,hF e,eq]⟩
      meas := fun g => measurable_const.max ((p.meas g).sub (measurable_const.div
        (show Measurable Real.exp from by fun_prop)))
      tail := p.tail.mono (fun x => by rw [abs_of_nonneg (nn ..)]; exact (le n x).trans (le_abs_self _)) }
  have h : Tendsto (fun n => (r n).mu) atTop (𝓝 p.mu) := by
    refine tendsto_integral_of_dominated_convergence p (fun n => (r n).measurable.aestronglyMeasurable)
      p.integrable (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (nn ..)]
      exact le n x
    · simpa only [zero_div, sub_zero, max_eq_right (show 0 ≤ p x from hp _)] using
        (tendsto_const_nhds (x := (0 : ℝ))).max ((hd0.div_const x.R).const_sub (p x))
  obtain ⟨n,hn⟩ := (h.eventually_const_le (sub_lt_self p.mu he)).exists
  refine ⟨d n,hd n,r n,nn n,le n,sub_le_comm.mp hn,fun x hx => ?_⟩
  have e : r n x = p x - d n / x.R := (max_choice ..).resolve_left hx.ne'
  rw [e, sub_sub_cancel, div_mul_cancel₀ _ x.R_ne_zero]

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] (w : ℝ)

lemma collision {p q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (G : Germ) (z : TimeAxis), ∀ b > 0, b / z.R ≤ δ →
      dirDist
        (G.bar b (fun n => T.kernel w (p.right z) ⊓
          T.kernel w (q.right (z * G.θ⁻¹ * low n))))
        (G.bar b (fun _ => T.kernel w ((p+q).right z))) ≤ b * ε := by
  have hpq := add_nonneg hp hq
  obtain ⟨δ,hδ,r,hr,le,hμ,h⟩ := trim hpq he
  refine ⟨δ,hδ,fun G z b hb hle => ?_⟩
  have rz := (r.right_nonneg z).mpr hr
  have cz := ((p+q).right_nonneg z).mpr hpq
  have d := G.dir_bar_const hb.le (T.visible_kernel w rz) (T.visible_kernel w cz)
  apply le_trans (dirDist_mono _ le_rfl) (d.le.trans ?_)
  · simp only [← Profile.right_right]
    apply G.fuse T w hb.le ((p.right_nonneg _).mpr hp)
      ((Profile.right_nonneg _ _).mpr ((q.right_nonneg _).mpr hq)) rz
    intro x hx
    simp only [Profile.right_apply]
    rw [inv_inv, inv_mul_cancel_right]
    rw [← div_le_div_iff_of_pos_right z.R_pos, mul_div_assoc]
    simpa only [TimeType.mul_R, TimeType.inv_R, div_eq_mul_inv, Profile.add_apply]
      using hle.trans (h (x * z⁻¹) hx)
  · refine mul_le_mul_of_nonneg_left ((T.dirDist_kernel_le _ rz cz).trans ?_) hb.le
    rw [posPart_of_nonneg (sub_nonneg.mpr ((Profile.right_le_right ..).mpr le)),
      Profile.mu_sub, Profile.mu_right, Profile.mu_right]
    exact hμ

open scoped Profile.MassTopology in
lemma Act.kernel {p : Profile} (hp : 0 ≤ p) : Act (fun z => T.kernel w (p.right z)) where
  continuous := by
    have nn z := (p.right_nonneg z).mpr hp
    refine continuous_iff_continuousAt.mpr fun z => T.tendsto_kernel w (nn z) (.of_forall nn) ?_
    simpa only [Profile.dist_mass] using
      tendsto_iff_dist_tendsto_zero.mp (p.track_continuous.tendsto z)
  cheap y := by
    simp only [lo_def, ← Profile.right_right]
    exact T.cheap_kernel w ((p.right_nonneg _).mpr hp)
  match' ε he := by
    have nn z := (p.right_nonneg z).mpr hp
    obtain ⟨δ,hδ,h⟩ := collision T w le_rfl hp (half_pos he)
    refine ⟨δ,hδ,fun G z b hb hle => ?_⟩
    specialize h G z b hb hle
    simp only [zero_add, Profile.right_zero, kernel_zero, top_inf_eq] at h
    have s (y : ℝ → TimeAxis) : size (G.bar b (fun n => T.kernel w (p.right (y n)))) =
        b * (w - p.mu)⁺ := by
      apply G.size_bar hb.le (fun _ => T.visible_kernel _ (nn _))
      simp_rw [T.size_kernel w (nn _), Profile.mu_right]
      exact tendsto_const_nhds
    rw [dist_eq_dirDist_add, ← add_halves ε, mul_add]
    refine add_le_add ?_ h
    refine le_trans (le_of_eq ?_) h
    rw [dirDist, dirDist, inf_comm, lo_def, s, s]

variable {X Y : A.C} [Neutral X] [Neutral Y]

/-- A fixed mask, a further orbit condition, and a target after collision. -/
structure Fuse (M : Cut X) (f : TimeAxis → Cut X) (C : Cut X) : Prop where
  mask : Visible M
  act : Act f
  target : Visible C
  bound : ∀ (G : Germ), G.θ = 1 → ∀ ε > 0, ∀ᶠ b in 𝓝[>] (0 : ℝ),
    dirDist (G.bar b (fun n => M ⊓ f (low n))) (G.bar b (fun _ => C)) ≤ b * ε

lemma Fuse.kernel {p q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Fuse (T.kernel w p) (fun z => T.kernel w (q.right z)) (T.kernel w (p+q)) where
  mask := T.visible_kernel w hp
  act := Act.kernel T w hq
  target := T.visible_kernel w (add_nonneg hp hq)
  bound G hG ε he := by
    obtain ⟨δ,hδ,h⟩ := collision T w hp hq he
    filter_upwards [Ioc_mem_nhdsGT hδ] with b hb
    simpa only [Profile.right_one,hG,inv_one,one_mul] using
      h G 1 b hb.1 (by simpa using hb.2)

variable {f : TimeAxis → Cut X}

omit [H.Good A] in
lemma Act.blank (hf : Act f) : Fuse ⊤ f (f 1) where
  mask := visible_top _
  act := hf
  target := hf.visible 1
  bound G hG ε he := by
    obtain ⟨δ,hδ,h⟩ := hf.match' ε he
    filter_upwards [Ioc_mem_nhdsGT hδ] with b hb
    simp only [top_inf_eq]
    apply (dirDist_le_dist ..).trans
    rw [dist_comm]; simpa [lo_def,hG] using h G 1 b hb.1 (by simpa using hb.2)

lemma Fuse.transfer {M C : Cut X} {N D : Cut Y} {g : TimeAxis → Cut Y}
    (hf : Fuse M f C) (hg : Fuse N g D) {Z : Cut (X ⊗ Y)} (hZ : Clear Z) :
    dirDist (Z ⊓ (M ⊗ₖ N)) (box C D) ≤ dirDist Z (box (f 1) (g 1)) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨G,hG,_⟩ := exists_germ 1 _ (Ultrafilter.of_le _)
  obtain ⟨d,hd,hd'⟩ := shrink (mass Y + mass X) he
  obtain ⟨b,hf',hg',hb⟩ := ((hf.bound G hG d hd).and ((hg.bound G hG d hd).and
    (eventually_mem_nhdsWithin))).exists
  change 0 < b at hb
  have v := hZ.1.visible.inf (hf.mask.tensor hg.mask)
  apply le_of_mul_le_mul_left _ hb
  rw [← G.dir_bar_const hb.le v (hf.target.box hg.target), mul_add]
  have x n := hf.mask.inf (hf.act.visible (low n))
  have y n := hg.mask.inf (hg.act.visible (low n))
  refine (dirDist_triangle ..).trans (add_le_add ?_
    ((G.dir_pair b x (fun _ => hf.target) y (fun _ => hg.target)).trans ?_))
  · refine G.dir_bar_le hb.le (fun _ => v) (fun n => (x n).box (y n)) (fun n => ?_)
    rw [inf_comm]
    exact (dirDist_mono le_rfl (box_mask ..)).trans ((dirDist_inf_left_le ..).trans
      ((Act.clear hZ).dir (hf.act.pair hg.act) (low n)).le)
  · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hf' (mass_nonneg _))
      (mul_le_mul_of_nonneg_left hg' (mass_nonneg _))) ?_
    convert mul_le_mul_of_nonneg_left hd' hb.le using 1
    ring

lemma Act.transfer (hf : Act f) {Z : Cut (T.obj w ⊗ X)} (hZ : Clear Z)
    {m p : Profile} (hm : 0 ≤ m) (hp : 0 ≤ p) (z) :
    dirDist (Z ⊓ cylL (T.kernel w m) X) (box (T.kernel w (m+p)) (f z)) ≤
      dirDist Z (box (T.kernel w p) (f z)) := by
  simpa only [Profile.right_one,mul_one,cylL] using (Fuse.kernel T w hm hp).transfer (hf.move z).blank hZ

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
