module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.StageIntegral

/-! Forms on a cylinder; integration along the interval. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set MeasureTheory
open scoped Topology

namespace BSD.Plate.Stage

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : Stage X) (N : Stage Y) (P : Stage Z)

/-- Place for a path of maps. -/
abbrev tube := (Room ℝ).prod M

/-- Restriction at fixed time. -/
def slice (t : ℝ) : M.tube.Form →ₐ[ℂ] M.Form :=
  M.pull M.tube (fun x => (t,x))

/-- Part with dt at fixed time. -/
def snip (t : ℝ) : M.tube.Form →ₗ[ℂ] M.Form where
  toFun α x := Blade.pull (LinearMap.inr ℝ ℝ (M.Tx x)) (Blade.cut (1,0) (α (t,x)))
  map_add' a b := by funext x; simp only [Pi.add_apply, map_add]
  map_smul' c a := by funext x; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- Interval integration. -/
def thread (α : M.tube.Form) (a b : ℝ) : M.Form :=
  fun x => ∫ t in a..b, M.snip t α x

theorem smoothAt_slice (t : ℝ) (x : X) :
    M.SmoothAt M.tube (fun y => (t,y)) x :=
  (M.smoothAt_const (Room ℝ)).prodMk M.smoothAt_id

theorem D_slice (t : ℝ) (x : X) :
    M.D M.tube (fun y => (t,y)) x = LinearMap.inr ℝ ℝ (M.Tx x) := by
  rw [(M.smoothAt_const (Room ℝ)).D_prodMk M.smoothAt_id, D_const, D_id]
  rfl

theorem slice_apply (t) (α) (x) :
    M.slice t α x = Blade.pull (LinearMap.inr ℝ ℝ (M.Tx x)) (α (t,x)) := by
  rw [slice, pull_apply, D_slice]
  rfl

theorem snip_apply (t) (α) (x) :
    M.snip t α x = Blade.pull (LinearMap.inr ℝ ℝ (M.Tx x)) (Blade.cut (1,0) (α (t,x))) := rfl

theorem snip_eq_slice (t) (α) :
    M.snip t α = M.slice t (fun p => Blade.cut ((1:ℝ),0) (α p)) := by
  funext x; rw [snip_apply, slice_apply]

theorem slice_part (t) (i) (α) :
    M.slice t (M.tube.part i α) = M.part i (M.slice t α) :=
  M.pull_part _ _ _ _

theorem snip_part (t) (i) (α) :
    M.snip t (M.tube.part i α) = M.part (i-1) (M.snip t α) := by
  funext x
  simp only [snip_apply, part_apply]
  erw [Blade.cut_part, Blade.pull_part]

theorem snip_mul (t) (α β) :
    M.snip t (α * β) = M.snip t α * M.slice t β + M.odd (M.slice t α) * M.snip t β := by
  funext x
  simp only [snip_apply, Pi.mul_apply, Blade.cut_mul, map_add, map_mul, Pi.add_apply,
    slice_apply, odd_apply, Blade.pull_odd]

theorem slice_snd (t) (α) :
    M.slice t (M.tube.pull M (fun p => p.2) α) = α := by
  funext x
  exact ((M.smoothAt_slice t x).pull_pull ((Room ℝ).smoothAt_snd M) α).trans
    (congrFun (M.pull_id α) x)

theorem snip_snd (t) (α) :
    M.snip t (M.tube.pull M (fun p => p.2) α) = 0 := by
  funext x
  erw [snip_apply, pull_apply, Blade.cut_pull, D_snd]
  erw [show LinearMap.snd ℝ ℝ (M.Tx x) (1,0) = 0 from rfl]
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply]

theorem thread_apply (α) (a b) (x) :
    M.thread α a b x = ∫ t in a..b, M.snip t α x := rfl

theorem thread_zero (a b) : M.thread 0 a b = 0 := by
  funext x
  simp [thread_apply]

theorem thread_neg (α) (a b) : M.thread (-α) a b = - M.thread α a b := by
  funext x
  simp [thread_apply, intervalIntegral.integral_neg]

theorem thread_smul (c : ℂ) (α) (a b) : M.thread (c • α) a b = c • M.thread α a b := by
  funext x
  simp [thread_apply, intervalIntegral.integral_smul]

theorem thread_symm (α) (a b) : M.thread α a b = - M.thread α b a := by
  funext x; exact intervalIntegral.integral_symm _ _

theorem snip_congr {α β : M.tube.Form} {t : ℝ} {x : X} (h : α (t,x) = β (t,x)) :
    M.snip t α x = M.snip t β x := by rw [snip_apply, h, snip_apply]

theorem thread_congr {α β : M.tube.Form} {a b : ℝ} {x : X}
    (h : ∀ t ∈ uIcc a b, α (t,x) = β (t,x)) :
    M.thread α a b x = M.thread β a b x :=
  intervalIntegral.integral_congr (fun t ht => M.snip_congr (h t ht))

theorem agree_thread {α β : M.tube.Form} {a b : ℝ} {x : X}
    (h : ∀ t ∈ uIcc a b, M.tube.Agree (t,x) α β) :
    M.Agree x (M.thread α a b) (M.thread β a b) :=
  (eventually_tube isCompact_uIcc h).mono fun _ => M.thread_congr

variable {M N P}

theorem Good.slice {α : M.tube.Form} {t : ℝ} {x : X}
    (h : M.tube.Good α (t,x)) : M.Good (M.slice t α) x :=
  h.pull (M.smoothAt_slice t x)

theorem Good.d_slice {α : M.tube.Form} {t : ℝ} {x : X}
    (h : M.tube.Good α (t,x)) :
    M.d (M.slice t α) x = M.slice t (M.tube.d α) x :=
  h.d_pull (M.smoothAt_slice t x)

theorem SmoothAt.slice_pull {f : ℝ × X → Y} {t : ℝ} {x : X}
    (hf : M.tube.SmoothAt N f (t,x)) (α) :
    M.slice t (M.tube.pull N f α) x = M.pull N (fun y => f (t,y)) α x :=
  (M.smoothAt_slice t x).pull_pull hf α

theorem SmoothAt.snip_pull {f : ℝ × X → Y} {t : ℝ} {x : X}
    (hf : M.tube.SmoothAt N f (t,x)) (α) :
    M.snip t (M.tube.pull N f α) x =
      Blade.pull (M.D N (fun y => f (t,y)) x)
        (Blade.cut (M.tube.D N f (t,x) ((1:ℝ),0)) (α (f (t,x)))) := by
  erw [snip_apply, pull_apply, Blade.cut_pull, Blade.pull_pull,
    (M.smoothAt_slice t x).D_trans hf, D_slice]
  rfl

namespace SmoothAt

variable {f : X → Y} {x : X}

theorem tubeMap (hf : M.SmoothAt N f x) (t : ℝ) :
    M.tube.SmoothAt N.tube (fun p => (p.1,f p.2)) (t,x) :=
  (Room ℝ).smoothAt_id.prodMap hf

theorem pull_slice (hf : M.SmoothAt N f x) (t : ℝ) (α) :
    M.pull N f (N.slice t α) x =
    M.slice t (M.tube.pull N.tube (fun p => (p.1,f p.2)) α) x :=
  (hf.pull_pull (N.smoothAt_slice _ _) α).trans ((hf.tubeMap t).slice_pull _).symm

theorem pull_snip (hf : M.SmoothAt N f x) (t : ℝ) (α) :
    M.pull N f (N.snip t α) x =
    M.snip t (M.tube.pull N.tube (fun p => (p.1,f p.2)) α) x := by
  rw [snip_eq_slice, hf.pull_slice, snip_eq_slice, slice_apply, slice_apply,
    pull_apply, pull_apply]
  erw [Blade.cut_pull]
  rw [(Room ℝ).smoothAt_id.D_prodMap hf, D_id]
  erw [LinearMap.prodMap_apply, map_zero]
  rfl

end SmoothAt

theorem Good.snip_room {α : (Room E).tube.Form} {p : ℝ × E}
    (h : (Room E).tube.Good α p) :
    (Room E).tube.SmoothAt (Room (Blade E)) (fun p => (Room E).snip p.1 α p.2) p := by
  change (Room (ℝ × E)).Good α p at h
  exact (h.cut_const (1,0)).smooth.linear
    ((Blade.pull (LinearMap.inr ℝ ℝ E)).toLinearMap.restrictScalars ℝ)

theorem Good.snip_time {α : M.tube.Form} {t : ℝ} {x : X}
    (h : M.tube.Good α (t,x)) :
    (Room ℝ).SmoothAt (Room (Blade (M.Tx x))) (fun s => M.snip s α x) t := by
  obtain ⟨f,g,u,-⟩ := M.exists_chart x
  have h' := (h.pull_of_eq (u.smooth_inv.tubeMap t) (Prod.ext rfl u.eq)).snip_room
  have k := ((Room ℝ).smoothAt_id.prodMk ((Room ℝ).smoothAt_const _)).trans h'
  refine (k.linear ((Blade.pull (M.dv f x)).toLinearMap.restrictScalars ℝ)).congr
    (Eventually.of_forall fun s => ?_)
  simp only [← u.smooth_inv.pull_snip]
  exact u.pull_left _

/-- Smooth along the vertical interval. -/
def TubeGood (M : Stage X) (α : M.tube.Form) (a b : ℝ) (x : X) : Prop :=
  ∀ t ∈ uIcc a b, M.tube.Good α (t,x)

namespace TubeGood

variable {α β : M.tube.Form} {a b : ℝ} {x : X}

theorem eventually (h : M.TubeGood α a b x) :
    ∀ᶠ y in 𝓝 x, M.TubeGood α a b y :=
  eventually_tube isCompact_uIcc (fun t ht => (h t ht).eventually)

theorem d (h : M.TubeGood α a b x) :
    M.TubeGood (M.tube.d α) a b x := fun t ht => (h t ht).d

theorem pull {f : Y → X} {y : Y} (h : M.TubeGood α a b (f y)) (hf : N.SmoothAt M f y) :
    N.TubeGood (N.tube.pull M.tube (fun p => (p.1,f p.2)) α) a b y :=
  fun t ht => (h t ht).pull_of_eq (hf.tubeMap t) rfl

theorem integrable (h : M.TubeGood α a b x) :
    IntervalIntegrable (fun t => M.snip t α x) volume a b :=
  ContinuousOn.intervalIntegrable (fun t ht => (h t ht).snip_time.continuousAt.continuousWithinAt)

theorem map_thread (h : M.TubeGood α a b x) (L : Blade (M.Tx x) →ₗ[ℝ] E) :
    L (M.thread α a b x) = ∫ t in a..b, L (M.snip t α x) :=
  (L.toContinuousLinearMap.intervalIntegral_comp_comm h.integrable).symm

theorem thread_add (h : M.TubeGood α a b x) (k : M.TubeGood β a b x) :
    M.thread (α + β) a b x = M.thread α a b x + M.thread β a b x := by
  simp only [thread_apply, map_add, Pi.add_apply]
  exact intervalIntegral.integral_add h.integrable k.integrable

theorem thread_adjacent {c : ℝ} (h : M.TubeGood α a b x) (k : M.TubeGood α b c x) :
    M.thread α a b x + M.thread α b c x = M.thread α a c x :=
  intervalIntegral.integral_add_adjacent_intervals h.integrable k.integrable

theorem thread_part (h : M.TubeGood α a b x) (i : ℤ) :
    M.thread (M.tube.part i α) a b x = M.part (i-1) (M.thread α a b) x := by
  rw [thread_apply]
  simp only [snip_part, part_apply]
  exact (h.map_thread ((Blade.part _).restrictScalars ℝ)).symm

theorem pull_thread {f : Y → X} {y : Y} (h : M.TubeGood α a b (f y)) (hf : N.SmoothAt M f y) :
    N.pull M f (M.thread α a b) y =
    N.thread (N.tube.pull M.tube (fun p => (p.1,f p.2)) α) a b y := by
  rw [thread_apply (M := N)]
  simp only [← hf.pull_snip, pull_apply]
  exact h.map_thread ((Blade.pull _).toLinearMap.restrictScalars ℝ)

theorem agree_pull_thread {f : Y → X} {y : Y} (h : M.TubeGood α a b (f y))
    (hf : N.SmoothAt M f y) :
    N.Agree y (N.pull M f (M.thread α a b))
      (N.thread (N.tube.pull M.tube (fun p => (p.1,f p.2)) α) a b) := by
  filter_upwards [hf.eventually, hf.continuousAt.eventually h.eventually] with z hf h
  exact h.pull_thread hf

theorem thread_mul (h : M.TubeGood α a b x) (γ : M.Form) :
    M.thread (α * M.tube.pull M (fun p => p.2) γ) a b x = M.thread α a b x * γ x := by
  rw [thread_apply]
  simp only [snip_mul, slice_snd, snip_snd, mul_zero, add_zero, Pi.mul_apply]
  exact (h.map_thread (LinearMap.mulRight ℝ _)).symm

theorem mul_thread (h : M.TubeGood α a b x) (γ : M.Form) :
    M.thread (M.tube.pull M (fun p => p.2) γ * α) a b x = M.odd γ x * M.thread α a b x := by
  rw [thread_apply]
  simp only [snip_mul, slice_snd, snip_snd, zero_mul, zero_add, Pi.mul_apply]
  exact (h.map_thread (LinearMap.mulLeft ℝ _)).symm

section

variable {α : (Room E).tube.Form} {x : E}

theorem snip_path (h : (Room E).TubeGood α a b x) :
    (Room E).PathAt (Room (Blade E)) (fun p => (Room E).snip p.1 α p.2) a b x :=
  fun t ht => (h t ht).snip_room

theorem thread_room (h : (Room E).TubeGood α a b x) :
    (Room E).Good ((Room E).thread α a b) x :=
  good_room_iff.mpr h.snip_path.integral

end

theorem thread (h : M.TubeGood α a b x) : M.Good (M.thread α a b) x := by
  obtain ⟨f,g,u,-⟩ := M.exists_chart x
  rw [← u.good_inv_iff]
  rw [← u.eq] at h
  exact (h.pull u.smooth_inv).thread_room.congr (h.agree_pull_thread u.smooth_inv).symm

end TubeGood

variable {α : M.tube.Form} {a b : ℝ} {x : X}

/-- Exterior differentiation as a constant-coefficient differential operator. -/
theorem exists_d_op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ L : (E →L[ℝ] Blade E) →L[ℝ] Blade E, ∀ α : E → Blade E, ∀ x,
      (Room E).Good α x → (Room E).d α x = L (fderiv ℝ α x) := by
  let b := Module.finBasis ℝ E
  let L : (E →L[ℝ] Blade E) →ₗ[ℝ] Blade E :=
    { toFun := fun f => ∑ i, Blade.of (Blade.realDual b i) * f (b i)
      map_add' := by intro f g; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c f; simp [Finset.smul_sum] }
  exact ⟨L.toContinuousLinearMap, fun _ _ h => h.d_room b⟩

theorem PathAt.d_integral {f : ℝ × E → Blade E} {x : E}
    (h : (Room E).PathAt (Room (Blade E)) f a b x) :
    (Room E).d (fun y => ∫ t in a..b, f (t,y)) x =
    ∫ t in a..b, (Room E).d (fun y => f (t,y)) x := by
  obtain ⟨L,hL⟩ := exists_d_op E
  rw [hL _ _ (good_room_iff.mpr h.integral), h.hasFDerivAt_integral.fderiv]
  refine (L.intervalIntegral_comp_comm h.partial_fderiv.intervalIntegrable).symm.trans ?_
  exact intervalIntegral.integral_congr fun t ht => (hL _ _ (good_room_iff.mpr (h.slice ht))).symm

section

variable {α : (Room E).tube.Form} {t : ℝ} {x : E}

theorem TubeGood.slice_path (h : (Room E).TubeGood α a b x) :
    (Room E).PathAt (Room (Blade E)) (fun p => (Room E).slice p.1 α p.2) a b x := by
  intro t ht
  have g : (Room (ℝ × E)).Good α (t,x) := h t ht
  simp only [slice_apply]
  exact g.smooth.linear ((Blade.pull (LinearMap.inr ℝ ℝ E)).toLinearMap.restrictScalars ℝ)

theorem Good.snip_cartan (h : (Room E).tube.Good α (t,x)) :
    (Room E).snip t ((Room E).tube.d α) x + (Room E).d ((Room E).snip t α) x =
    deriv (fun s => (Room E).slice s α x) t := by
  have g : (Room (ℝ × E)).Good α (t,x) := h
  have k : (Room E).tube.Good _ (t,x) := g.cut_const (1,0)
  erw [snip_apply, snip_eq_slice, k.d_slice]
  simp only [slice_apply]
  rw [← map_add]
  erw [g.cartan]
  have q : (Room E).tube.SmoothAt (Room (Blade (ℝ × E))) α (t,x) := g.smooth
  have ht : (Room ℝ).SmoothAt (Room (Blade (ℝ × E))) (fun s => α (s,x)) t :=
    ((Room ℝ).smoothAt_id.prodMk ((Room ℝ).smoothAt_const (Room E))).trans q
  let L := (Blade.pull (LinearMap.inr ℝ ℝ E)).toLinearMap.restrictScalars ℝ
  change _ = (Room ℝ).dv (fun s => L (α (s,x))) t (1:ℝ)
  rw [ht.dv_linear L, LinearMap.comp_apply, q.dv_fst_arg]
  rfl

theorem TubeGood.homotopy_room (h : (Room E).TubeGood α a b x) :
    (Room E).slice b α x - (Room E).slice a α x =
    (Room E).thread ((Room E).tube.d α) a b x + (Room E).d ((Room E).thread α a b) x := by
  rw [← sub_eq_iff_eq_add']
  refine ((congrArg₂ _ h.slice_path.integral_dt.symm rfl).trans
    (intervalIntegral.integral_sub h.slice_path.dt.intervalIntegrable h.d.integrable).symm).trans ?_
  refine Eq.trans ?_ h.snip_path.d_integral.symm
  exact intervalIntegral.integral_congr fun t ht =>
    sub_eq_iff_eq_add'.mpr (h t ht).snip_cartan.symm

end

theorem TubeGood.homotopy (h : M.TubeGood α a b x) :
    M.slice b α x - M.slice a α x =
    M.thread (M.tube.d α) a b x + M.d (M.thread α a b) x := by
  obtain ⟨f,g,u,-⟩ := M.exists_chart x
  change (M.slice b α - M.slice a α) x =
    (M.thread (M.tube.d α) a b + M.d (M.thread α a b)) x
  have v := u.smooth_inv
  rw [← u.eq] at h ⊢
  apply u.symm.pull_eq_iff.mp
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, v.pull_slice, v.pull_slice,
    h.d.pull_thread v, ← h.thread.d_pull v, (h.agree_pull_thread v).d.eq,
    (h.pull v).homotopy_room]
  congr 1
  apply thread_congr
  intro t ht
  exact Good.d_pull (hf := v.tubeMap t) (h t ht)

end BSD.Plate.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
