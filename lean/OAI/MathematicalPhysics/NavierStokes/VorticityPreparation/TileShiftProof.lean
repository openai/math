module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic

/-! # Tile translation proof

Chamber and probe use canonical solution selectors; the PDE itself
translates directly, then we use time-local uniqueness to see it is
the selected solution in the translated problem.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Filter
open scoped FastVector ContDiff

namespace VorticityPreparation

variable {k : ℕ∞ω} {L : ℝ} {I : Set ℝ} {z : R3}

section Regularity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → R3 → E}

theorem CxPer.pullSub (h : CxPer k L f I) (z : R3) :
    CxPer k L (fun t x => f t (x - z)) I := by
  simp only [sub_eq_add_neg]
  exact ⟨h.toSpatialContDiffOn.comp (cxOn_id.add (cxOn_const (-z))) (fun _ ht => ⟨ht.1, trivial⟩),
    fun _ ht => (h.per _ ht).comp_add_right _⟩

theorem bc_pullSub (f : R3 → E) (z : R3) (m : ℕ) :
    bcNorm m (fun x => f (x - z)) = bcNorm m f := by
  simp only [sub_eq_add_neg, ← add_comm (-z), bcNorm, jetSupNorm, jetNorm_shift]
  rw [image_univ, image_univ]
  exact (Equiv.addLeft (-z)).iSup_comp (g := jetNorm m 1 1 f)

theorem CxRPer.pullSub (h : CxRPer k L f I) (z : R3) :
    CxRPer k L (fun t x => f t (x - z)) I where
  slice t ht := by
    simp only [sub_eq_add_neg]
    exact ⟨(h.slice _ ht).smooth.comp (contDiff_id.add contDiff_const),
      (h.slice _ ht).per.comp_add_right _⟩
  bdd m hm := by simpa only [bc_pullSub] using h.bdd m hm
  tendsto m hm t ht := by
    change Tendsto (fun s => bcNorm m (fun x => (f s - f t) (x - z))) _ _
    simp_rw [bc_pullSub]
    exact h.tendsto m hm t ht

theorem divg_pullSub {𝕜 : Type} [RCLike 𝕜] {g : R3 → V 3 𝕜}
    (h : coordDivergence g = 0) (z : R3) : coordDivergence (fun x => g (x - z)) = 0 := by
  funext x; simp [sub_eq_add_neg, coordDivergence_op.comp_add_right, h]

end Regularity

namespace LocalizedVorticity

open Transport

variable {ν : ℝ → ℂ} {v v' W : ℝ → VF} {f : VF} {A a b : ℝ}

abbrev path (z : R3) (f : ℝ → VF) := fun t => shift z (f t)

theorem shift_leftInv (z : R3) (f : VF) : shift (-z) (shift z f) = f := by
  funext x; simp [shift]

theorem path_leftInv (h : EqOn v' (path z v) I) : EqOn v (path (-z) v') I :=
  fun _ ht => by rw [path, h ht, path, shift_leftInv]

theorem translatePde (h : VorticityEquation ν v 0 W I) (eq : EqOn v' (path z v) I) :
    VorticityEquation ν v' 0 (path z W) I := by
  refine VorticityEquation.congr ?_ (fun _ _ => rfl) eq (fun _ _ => rfl) (fun _ _ => rfl)
  intro x
  unfold path shift
  simpa only [sub_eq_add_neg, ← add_comm (-z), coordLaplacian_comp_add_left,
    BUCBil.lieTwo.shift, Pi.zero_apply] using h (-z + x)

theorem SupLe.shift (h : SupLe f A) (z : R3) : SupLe (shift z f) A := fun _ => h _

theorem Advects.translate (h : Advects L ν v W I) (eq : EqOn v' (path z v) I) :
    Advects L ν v' (path z W) I :=
  ⟨CxPer.pullSub h.reg z, fun _ ht => divg_pullSub (h.sol _ ht) z, translatePde h.pde eq⟩

theorem Gain.translate (hg : Gain L ν v a b A) (eq : EqOn v' (path z v) (Icc a b)) :
    Gain L ν v' a b A := by
  refine ⟨hg.one_le, ?_⟩
  intro s t B W hs hst ht hw hB x
  have h := hg.bound (w := path (-z) W) hs hst ht
    (hw.translate ((path_leftInv eq).mono (Icc_subset_Icc hs ht))) (hB.shift _)
  simpa only [path, shift, sub_neg_eq_add, sub_add_cancel] using h (x - z)

/-- Endpoint vorticity selector translates even on bad initial data:
failure to find a solution is invariant too. -/
theorem vorts_translate [Chamber.ExistCore] (f : VF)
    (eq : EqOn v' (path z v) (Icc a b))
    (c : Course L ν v a b) :
    vorts L ν v' 0 a (shift z f) b = shift z (vorts L ν v 0 a f b) := by
  by_cases h : ∃ W, (CxPer 2 L W (Icc a b) ∧ VorticityEquation ν v 0 W (Icc a b)) ∧ W a = f
  · obtain ⟨W, ⟨hw, hpde⟩, h0⟩ := h
    have hv := c.reg.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
    have hs : CxRPer 2 L (0 : ℝ → VF) (Icc a b) := CxRPer.zero
    rw [← Chamber.eq_vorts c.pos c.le c.vis hv hs hw hpde h0 c.right,
        ← Chamber.eq_vorts (w := path z W) c.pos c.le c.vis ((CxRPer.pullSub hv _).congr eq) hs
          (CxPer.pullSub hw z) (translatePde hpde eq) (congrArg (shift z) h0) c.right]
  · have h' : ¬∃ W, (CxPer 2 L W (Icc a b) ∧ VorticityEquation ν v' 0 W (Icc a b)) ∧
      W a = shift z f := by
      rintro ⟨W, ⟨hw, hpde⟩, h0⟩
      exact h ⟨path (-z) W, ⟨CxPer.pullSub hw _, translatePde hpde (path_leftInv eq)⟩,
        by rw [path, h0, shift_leftInv]⟩
    have bad : vorts L ν v 0 a f b = f := dite_eq_right h
    rw [bad]
    exact dite_eq_right h'

theorem bs_shift (L z f) : biotSavart L (shift z f) = shift z (biotSavart L f) := by
  funext x
  unfold shift
  simp only [sub_eq_add_neg, ← add_comm (-z), chamber_biotSavart_shift]

open _root_.MeasureTheory in
theorem WeakSize.translate (h : WeakSize L f A) (hL : 0 < L) (hp : IsPer L f) (z : R3) :
    WeakSize L (shift z f) A := by
  intro Y _ _ _ g hg hd M hb hf
  have he : IsPer L (shift z f) := by
    unfold shift; simp only [sub_eq_add_neg]; exact hp.comp_add_right _
  have hw : IsPer L (fun x => g x (shift z f x)) := by
    intro i x
    dsimp only
    rw [hg i, he i]
  rw [← integral_perBox_comp_add_right hL hw z]
  simp only [shift, add_sub_cancel_right]
  exact h (hg.comp_add_right z) (hd.comp (contDiff_id.add contDiff_const)) (fun _ => hb _)
    (fun x => by rw [fderiv_comp_add_right]; exact hf _)

theorem Through.translate {s w} (h : Through L A s w f) (hL : 0 < L) (hp : IsPer L f) (z : R3) :
    Through L A s w (shift z f) :=
  ⟨h.size.shift z, bs_shift L z f ▸ h.speed.shift z, h.weak.translate hL hp z⟩

variable {S : MotionSchedule} {e : Env} {r : Room} {c : Caps}

/-- Chamber translation; `e` is weather after translating. -/
theorem Plays.translate [Chamber.ExistCore]
    (h : Plays r S (e.shifted (-z)) f)
    (c : Course r.L e.ν (S.drift (e.shifted (-z))) S.a S.b) :
    Plays r (S.shifted z) e (shift z f) ∧
    EqOn (run r (S.shifted z) e (shift z f)) (path z (run r S (e.shifted (-z)) f)) S.I ∧
    EqOn (wind r (S.shifted z) e (shift z f)) (path z (wind r S (e.shifted (-z)) f)) S.I := by
  let H := S.drift (e.shifted (-z))
  let H' := (S.shifted z).drift e
  let W := run r S (e.shifted (-z)) f
  let W' := path z W
  let A := run r (S.shifted z) e (shift z f)
  have hd : H' = path z H := by
    funext t x
    simp [H', H, MotionSchedule.drift, Env.shifted, MotionSchedule.shifted, path, shift]
  have hv : induced r.L H' W' = path z (induced r.L H W) := by
    rw [hd]
    funext t x
    change _ + biotSavart r.L (shift z (W t)) x = _
    rw [bs_shift]; rfl
  have hp : Advects r.L e.ν (induced r.L H' W') W' S.I :=
    Advects.translate h (hv ▸ (fun _ _ => rfl))
  have hdr : CxRPer 2 r.L H' S.I := by
    rw [hd]
    exact (CxRPer.pullSub c.reg z).of_le (by decide)
  have he : EqOn A W' S.I :=
    (Chamber.eq_chamber c.pos c.le c.vis hdr .zero hp.reg₂ hp.pde
      (congrArg (shift z) (run_start ..))).symm
  have hu := induced_congr r.L (v := H') (fun _ _ => rfl) he
  exact ⟨hp.congr (eqOn_refl ..) hu he, he, hv ▸ hu⟩

theorem Env.Regular.translate (h : e.Regular r I) (z : R3) :
    (e.shifted z).Regular r I :=
  ⟨CxRPer.pullSub h.reg z, fun _ ht => divg_pullSub (h.div _ ht) _, h.ν⟩

theorem fderiv_shift (z f x) :
    fderiv ℝ (shift z f) x = fderiv ℝ f (x - z) := by
  unfold shift
  simp only [sub_eq_add_neg, fderiv_comp_add_right]

public theorem Env.Charged.shifted {ζ w g} {B B' : Set R3}
    (h : e.Charged r B ζ w g I) (hb : ∀ x ∈ B, z + x ∈ B') :
    (e.shifted z).Charged r B' ζ w g I := by
  refine ⟨h.toRegular.translate z, ⟨fun _ ht => (h.speed _ ht).shift _, ?_, ?_⟩, h.viscosity⟩
  · intro s t hs ht hst x
    change ‖fderiv ℝ (shift z (e.w t)) x‖ ≤ _
    rw [fderiv_shift]; exact h.grad hs ht hst _
  intro s t hs ht hst x hx
  change ‖fderiv ℝ (shift z (e.w t)) x‖ ≤ _
  rw [fderiv_shift]
  exact h.far hs ht hst _ (fun he => hx (by simpa using hb _ he))

theorem Grade.translate (h : Grade c S) (z : R3) : Grade c (S.shifted z) := by
  refine ⟨⟨CxRPer.pullSub h.reg _, fun _ ht => divg_pullSub (h.div _ ht) _, ?_⟩, h.length⟩
  intro k t ht
  simpa only [MotionSchedule.shifted, sub_eq_add_neg, add_comm (-z)] using
    (h.jet k t ht).shift (-z)

public theorem Grade.of_shifted {S : MotionSchedule} {c : Caps} {z}
    (h : Grade c (S.shifted z)) : Grade c S := by
  simpa [MotionSchedule.shifted] using h.translate (-z)

variable {ι κ σ : Type}

theorem Board.OK.translate {B : Board ι} (h : B.OK c)
    (hb : ∀ i, ‖z + (B.port i).center‖ ≤ c.L / 8) : (B.shifted z).OK c :=
  ⟨h.h, h.rad, hb, h.fee, h.card⟩

theorem Board.Apart.translate {B : Board ι} (h : B.Apart) (z : R3) : (B.shifted z).Apart := by
  intro i j hne
  simpa only [Board.shifted, dist_add_left] using h i j hne

theorem Board.load_translate [Finite ι] (B : Board ι) (c : Caps) (z α x) :
    (B.shifted z).load c α x = shift z (B.load c α x) := by
  let := Fintype.ofFinite ι
  rw [Board.load_eq, Board.load_eq]
  funext y
  simp only [shift, Finset.sum_apply, Pi.smul_apply, Port.packet, Port.raw, periodize, Board.shifted]
  simp_rw [← sub_sub, add_sub_right_comm y _ z]

theorem Board.extract_translate (B : Board ι) (z K) (f : VF) :
    (B.shifted z).extract K (shift z f) = B.extract K f := by
  funext i
  simp only [Board.shifted, Board.extract, Port.extract, shift, add_assoc, add_sub_cancel_left]

namespace Tile
variable {T : Tile ι κ σ}

public theorem Ready.shifted (h : T.Ready c)
    (ha : ∀ i, ‖z + (T.A.port i).center‖ ≤ c.L / 8)
    (hb : ∀ j, ‖z + (T.B.port j).center‖ ≤ c.L / 8) :
    (T.shifted z).Ready c :=
  ⟨h.grade.translate z, h.inlet.translate ha, h.outlet.translate hb,
    h.apart.translate z, h.card⟩

public theorem Fires.move [KernelTheory] [Chamber.ExistCore]
    [Finite ι] [Finite κ] [fund : c.Funds] {x α E}
    (h : T.Fires c (e.shifted (-z)) x α E)
    (hg : Grade c T.score) (he : c.Calm T.score.I e) :
    T.Moved c e z x α E := by
  let e₀ := e.shifted (-z)
  let U := T.shifted z
  let b := T.score.b
  have hL : 0 < c.L := lt_of_lt_of_le (by norm_num) fund.space.1
  have d : Course c.L e.ν (T.score.drift e₀) T.score.a b :=
    ⟨hL, hg.lt.le, he.near.visc, hg.drift_reg (he.toRegular.translate _)⟩
  have hi : U.inp c x α = shift z (T.inp c x α) := Board.load_translate ..
  have hs := Plays.translate h.plays d
  rw [← hi] at hs
  obtain ⟨hp, hm, hu⟩ := hs
  change EqOn (U.emit c e x α) (path z (T.emit c e₀ x α)) _ at hm
  change EqOn (U.velocity c e x α) (path z (T.velocity c e₀ x α)) _ at hu
  have hprobe (f) := vorts_translate f hu (d.with_solution h.plays.reg)
  have ht (i) : U.test c e x α i b = shift z (T.test c e₀ x α i b) := by
    let f := T.A.load c (select T.src i) x
    have hl : U.A.load c (select U.src i) x = shift z f := Board.load_translate ..
    rw [test, hl]
    exact hprobe f
  have ho : U.out c e x α = T.out c e₀ x α := by
    funext j
    change (T.B.shifted z).extract 1 (U.test c e x α (T.dst j) b) j = _
    rw [ht, Board.extract_translate]
    rfl
  refine ⟨⟨hp, ?_, h.gain.translate hu, ?_⟩, ho, fun _ ht => hm ht, hprobe⟩
  · intro t ht
    change Through _ _ _ _ (U.emit c e x α t)
    rw [hm ht]
    exact (h.through _ ht).translate hL (h.plays.reg.per _ ht) _
  · intro i
    change SupLe (U.test c e x α i b -
      (T.B.shifted z).load c (select T.dst i) (U.out c e x α)) _
    rw [ht, ho, Board.load_translate]
    exact (h.close i).shift z

public theorem Fires.shifted [KernelTheory] [Chamber.ExistCore]
    [Finite ι] [Finite κ] [c.Funds] {x α E}
    (h : T.Fires c (e.shifted (-z)) x α E)
    (hg : Grade c T.score) (he : c.Calm T.score.I e) :
    (T.shifted z).Fires c e x α E ∧
      (T.shifted z).out c e x α = T.out c (e.shifted (-z)) x α :=
  have m := h.move hg he
  ⟨m.fires, m.out_eq⟩

end Tile

end LocalizedVorticity
end VorticityPreparation

end

end OAI.MathematicalPhysics.NavierStokes
