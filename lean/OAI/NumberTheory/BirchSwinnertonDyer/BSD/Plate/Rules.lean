module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integral rules

Stokes, products and calibration. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff ComplexOrder ComplexConjugate

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {n m : ℕ}

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

section Stokes
variable [MeasurableSpace E] [BorelSpace E]

private theorem integral_partial {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (μ : Measure E) [μ.IsAddHaarMeasure] (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ ∧ (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x v) μ :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ..)
  refine ⟨hi,?_⟩
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => 1) (g := f) (μ := μ) (v := v)
    (by simp) (by simpa) (by simpa using hf.continuous.integrable_of_hasCompactSupport hs)
    (by intros; fun_prop) (fun x _ => hf.differentiable (by simp) x)

theorem roomInt_d (b : Basis (Fin n) ℝ E) {a : (Room E).Form} (ha : (Room E).Test a) :
    roomInt b ((Room E).d a) = 0 := by
  unfold roomInt
  cases n with
  | zero =>
    simp_rw [fun x => (ha.good x).d_room b]
    simp
  | succ n =>
    let f (i : Fin (n+1)) (x : E) :=
      Blade.eval (List.ofFn (b ∘ i.succAbove)) (a x)
    have h (i : Fin (n+1)) := integral_partial (f := f i)
      (smooth_room_iff.mp fun x => (ha.good x).eval _)
      (ha.hasCompactSupport.comp_left (map_zero (Blade.eval _))) b.addHaar (b i)
    simp_rw [fun x => (ha.good x).eval_d b]
    rw [integral_finsetSum _ (fun i _ => (h i).1.const_mul _)]
    exact Finset.sum_eq_zero fun i _ => (integral_const_mul _ _).trans
      (by rw [(h i).2,mul_zero])

theorem Orientation.integral_d (o : M.Orientation) {a : M.Form} (ha : M.Test a) :
    o.integral (M.d a) = 0 := by
  refine o.localize_test (fun a => o.integral (M.d a) = 0) (by simp)
    (fun _ _ _ _ h k => by rw [map_add,map_add,h,k,add_zero]) ?_ ha
  intro n f w hf b hb hs
  rw [o.integral_tuple w hf hb.d ((M.supp_d _).trans hs),
    ← d_pull _ w.smooth (fun _ => hb.good _)]
  exact roomInt_d _ (w.test_pull hb hs)

theorem Orientation.integral_d_mul (o : M.Orientation) {a b : M.Form}
    (ha : ∀ x, M.Good a x) (hb : ∀ x, M.Good b x) (h : IsCompact (M.supp (a*b))) :
    o.integral (M.d a * b) = -o.integral (M.odd a * M.d b) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add, ← M.d_mul ha hb]
  exact o.integral_d ⟨fun x => (ha x).mul (hb x),h⟩

end Stokes

section Product

theorem eval_external (M : Stage X) (N : Stage Y) (a : M.Form) (c : N.Form)
    (p : X × Y) (vs : List (M.Tx p.1)) (us : List (N.Tx p.2)) :
    Blade.eval (vs.map (·,0) ++ us.map (0,·))
      (((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd c) p) =
      Blade.eval vs (a p.1) * Blade.eval us (c p.2) := by
  rw [Pi.mul_apply,pull_apply,pull_apply,D_fst,D_snd]
  exact Blade.eval_prod ..

theorem Smooth.pull_external {f : Z → X} {g : W → Y}
    (hf : P.Smooth M f) (hg : Q.Smooth N g) (a : M.Form) (c : N.Form) :
    (P.prod Q).pull (M.prod N) (fun z => (f z.1,g z.2))
      ((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd c) =
      (P.prod Q).pull P Prod.fst (P.pull M f a) * (P.prod Q).pull Q Prod.snd (Q.pull N g c) := by
  rw [map_mul, (hf.prodMap hg).pull_pull (M.smooth_fst N),
    (hf.prodMap hg).pull_pull (M.smooth_snd N),
    (P.smooth_fst Q).pull_pull hf, (P.smooth_snd Q).pull_pull hg]

theorem roomInt_prod [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (b : Basis (Fin n) ℝ E) (d : Basis (Fin m) ℝ F) (a : (Room E).Form) (c : (Room F).Form) :
    roomInt (Axis.prodBasis b d)
      (((Room E).prod (Room F)).pull (Room E) Prod.fst a *
       ((Room E).prod (Room F)).pull (Room F) Prod.snd c) = roomInt b a * roomInt d c := by
  unfold roomInt
  rw [Axis.ofFn_prodBasis,Axis.prodBasis,Basis.addHaar_reindex,Basis.prod_addHaar,
    ← integral_prod_mul]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    eval_external (Room E) (Room F) a c z (List.ofFn b) (List.ofFn d))

theorem Orientation.integral_prod (o : M.Orientation) (p : N.Orientation)
    {a : M.Form} {c : N.Form} (ha : M.Test a) (hc : N.Test c) :
    (o.prod p).integral ((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd c) =
      o.integral a * p.integral c := by
  let goal (a : M.Form) (c : N.Form) :=
    (o.prod p).integral ((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd c) =
      o.integral a * p.integral c
  refine o.localize_test (goal · c) (by simp [goal])
    (fun _ _ _ _ h k => by unfold goal at *; rw [map_add,add_mul,map_add,h,k,map_add,add_mul]) ?_ ha
  intro n f w hf a ha hs
  refine p.localize_test (goal a) (by simp [goal])
    (fun _ _ _ _ h k => by unfold goal at *; rw [map_add,mul_add,map_add,h,k,map_add,mul_add]) ?_ hc
  intro m g v hg c hc ht
  have sub : (M.prod N).supp ((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd c)
      ⊆ range (fun z : _ × _ => (f z.1, g z.2)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨h₁,h₂⟩ := M.supp_external N a c h
    obtain ⟨u,hu⟩ := hs h₁
    obtain ⟨z,hz⟩ := ht h₂
    exact ⟨(u,z),Prod.ext hu hz⟩
  have hfg := hf.prod hg
  unfold Axis.tuple at hfg
  rw [prod_room,Axis.prod_ofBasis] at hfg
  unfold goal
  rw [(o.prod p).integral_window _ (w.prod v) hfg (ha.external hc) sub,
    o.integral_tuple w hf ha hs, p.integral_tuple v hg hc ht]
  erw [w.smooth.pull_external v.smooth]
  exact roomInt_prod ..

end Product

section Calibration

theorem addHaar_tuple (n : ℕ) : (Pi.basisFun ℝ (Fin n)).addHaar = volume := by
  rw [Basis.addHaar_def,Basis.parallelepiped_basisFun,addHaarMeasure_eq_volume_pi]

theorem roomInt_tuple (a : (Room (Fin n → ℝ)).Form) :
    roomInt (Pi.basisFun ℝ (Fin n)) a = ∫ x,
      Blade.eval (List.ofFn (Pi.basisFun ℝ (Fin n))) (a x) := by
  rw [roomInt,addHaar_tuple]

theorem roomInt_orthonormal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (b : OrthonormalBasis (Fin n) ℝ H) (a : (Room H).Form) :
    roomInt b.toBasis a = ∫ x, Blade.eval (List.ofFn b) (a x) := by
  rw [roomInt,b.addHaar_eq_volume]; rfl

theorem integral_tuple_zero (f : (Fin 0 → ℝ) → ℂ) : (∫ x, f x) = f 0 := by
  rw [integral_unique]
  simp [Measure.real,volume_pi]
  exact congrArg f (Subsingleton.elim ..)

theorem dim_zero_iff (M : Stage X) (x : X) : M.dim x = 0 ↔ {x} ∈ 𝓝 x := by
  constructor
  · intro h
    have w := M.exists_window (x := x) univ_mem
    rw [h] at w
    obtain ⟨f,w,hf,_⟩ := w
    refine mem_of_superset (w.isOpen_range.mem_nhds ⟨0,hf⟩) ?_
    rintro _ ⟨y,rfl⟩
    rw [show y = 0 from Subsingleton.elim ..,hf]
    exact rfl
  · intro hx
    obtain ⟨f,w,hf,hs⟩ := M.exists_window hx
    by_contra hn
    have he : (0 : Fin (M.dim x) → ℝ) = 1 :=
      w.inj (hf.trans (mem_singleton_iff.mp (hs (mem_range_self 1))).symm)
    exact zero_ne_one (congrFun he ⟨0, Nat.pos_of_ne_zero hn⟩)

theorem good_dim_zero (M : Stage X) (hx : M.dim x = 0) (a : M.Form) : M.Good a x := by
  obtain ⟨b,hb,he,_⟩ := M.exists_test_value univ_mem (a x)
  refine (hb.good x).congr ?_
  filter_upwards [(M.dim_zero_iff x).mp hx] with y hy
  rwa [mem_singleton_iff.mp hy]

theorem Orientation.integral_point (o : M.Orientation) (hx : M.dim x = 0)
    {a : M.Form} (hs : M.supp a ⊆ {x}) :
    o.integral a = Blade.scalar (a x) := by
  have ha : M.Test a := test_of_subset isCompact_singleton hs
    (by rintro _ rfl; exact M.good_dim_zero hx _)
  have w := o.exists_tuple (x := x) univ_mem
  rw [hx] at w
  obtain ⟨f,w,hf,h0,_⟩ := w
  rw [o.integral_tuple w hf ha (hs.trans (singleton_subset_iff.mpr ⟨0,h0⟩)),
    roomInt_tuple, integral_tuple_zero,pull_apply, List.ofFn_zero, Blade.eval_nil]
  exact (Blade.scalar_pull ((Room (Fin 0 → ℝ)).D M f 0) (a (f 0))).trans (by rw [h0])

theorem Orientation.integral_subsingleton [Subsingleton X] (o : M.Orientation)
    (x : X) (a : M.Form) : o.integral a = Blade.scalar (a x) :=
  o.integral_point ((M.dim_zero_iff x).mpr (by simp)) (fun _ _ => Subsingleton.elim ..)

theorem addHaar_line : (Basis.singleton (Fin 1) ℝ).addHaar = volume := by
  have he : Basis.singleton (Fin 1) ℝ = (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis := by
    ext; simp
  rw [he]; exact (OrthonormalBasis.singleton (Fin 1) ℝ).addHaar_eq_volume

theorem roomInt_line (a : (Room ℝ).Form) :
    roomInt (Basis.singleton (Fin 1) ℝ) a = ∫ x, Blade.eval [(1:ℝ)] (a x) := by
  rw [roomInt,addHaar_line]
  simp

theorem Orientation.integral_line {a : (Room ℝ).Form} (ha : (Room ℝ).Test a) :
    Axis.line.room.integral a = ∫ x, Blade.eval [(1:ℝ)] (a x) := by
  rw [Axis.line,integral_room _ ha,roomInt_line]

theorem notMem_supp_df (M : Stage X) {f : X → ℂ} {c : ℂ}
    (h : ∀ᶠ y in 𝓝 x, f y = c) : x ∉ M.supp (M.df f) := by
  rw [notMem_supp, ← M.df_const c]
  filter_upwards [h.eventually_nhds] with y hy
  exact M.df_congr hy

theorem SmoothAt.line_hasDerivAt {f : ℝ → ℂ} {x : ℝ} (h : (Room ℝ).SmoothAt (Room ℂ) f x) :
    HasDerivAt f (Blade.eval [(1:ℝ)] ((Room ℝ).df f x)) x := by
  rw [h.df_apply]
  change HasDerivAt f (Blade.eval [(1 : ℝ)] (Blade.of (fderiv ℝ f x).toLinearMap)) x
  simpa using h.differentiableAt.hasFDerivAt.hasDerivAt

theorem supp_df_line {f : ℝ → ℂ} {a b : ℝ} {c d : ℂ}
    (h : ∀ x < a, f x = c) (k : ∀ x, b < x → f x = d) :
    (Room ℝ).supp ((Room ℝ).df f) ⊆ Icc a b :=
  fun _ hx => ⟨le_of_not_gt fun l => notMem_supp_df _
      ((eventually_lt_nhds l).mono h) hx,
    le_of_not_gt fun l => notMem_supp_df _ ((eventually_gt_nhds l).mono k) hx⟩

theorem integral_df_line {f : ℝ → ℂ} (hf : (Room ℝ).Smooth (Room ℂ) f) {c d : ℂ}
    (h : ∀ᶠ x in atBot, f x = c) (k : ∀ᶠ x in atTop, f x = d) :
    (Room ℝ).Test ((Room ℝ).df f) ∧ Axis.line.room.integral ((Room ℝ).df f) = d - c := by
  obtain ⟨a,ha⟩ := eventually_atBot.1 h
  obtain ⟨b,hb⟩ := eventually_atTop.1 k
  have ht := test_of_subset isCompact_Icc (supp_df_line (a := a) (b := b)
      (fun x l => ha x l.le) (fun x l => hb x l.le))
    (fun x _ => (hf x).good_df)
  refine ⟨ht,?_⟩
  rw [Orientation.integral_line ht]
  exact integral_of_hasDerivAt_of_tendsto (fun x => (hf x).line_hasDerivAt)
    (ht.integrable_eval ..)
    (tendsto_const_nhds.congr' (EventuallyEq.symm h))
    (tendsto_const_nhds.congr' (EventuallyEq.symm k))

theorem exists_paint {a b : ℝ} (h : a < b) :
    ∃ f, (Room ℝ).Smooth (Room ℂ) f ∧ (∀ x ≤ a, f x = 0) ∧ (∀ x, b ≤ x → f x = 1) ∧
      (Room ℝ).supp ((Room ℝ).df f) ⊆ Icc a b ∧
      (Room ℝ).Test ((Room ℝ).df f) ∧ Axis.line.room.integral ((Room ℝ).df f) = 1 := by
  obtain ⟨g,hg,_,hs,he⟩ := (Room ℝ).cutoff (s := Ici b) (t := Ioi a) isClosed_Ici
    (fun _ hx => Ioi_mem_nhds (h.trans_le hx))
  let f := fun x => (g x : ℂ)
  have hf : (Room ℝ).Smooth (Room ℂ) f := hg.clm Complex.ofRealCLM
  have ha (x) (hx : x ≤ a) : f x = 0 := by
    simp [f,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from fun k => hx.not_gt (hs k))]
  have hb (x) (hx : b ≤ x) : f x = 1 := by simp [f,(he x hx).self_of_nhds]
  refine ⟨f,hf,ha,hb,supp_df_line (fun x l => ha x l.le) (fun x l => hb x l.le),?_⟩
  simpa using integral_df_line hf (eventually_atBot.mpr ⟨a,ha⟩) (eventually_atTop.mpr ⟨b,hb⟩)

end Calibration
end Stage

namespace Scene

theorem integral_d (M : Scene X) {a : M.Form} (ha : M.Test a) : M.integral (M.d a) = 0 :=
  M.orientation.integral_d ha

theorem integral_prod (M : Scene X) (N : Scene Y)
    {a : M.Form} {c : N.Form} (ha : M.Test a) (hc : N.Test c) :
    (M.prod N).integral ((M.prod N).pull M.toStage Prod.fst a *
      (M.prod N).pull N.toStage Prod.snd c) = M.integral a * N.integral c := by
  unfold integral
  rw [orientation_prod]
  exact M.orientation.integral_prod N.orientation ha hc

end Scene
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
