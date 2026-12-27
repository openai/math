module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SceneInverse

/-! The homotopy operator; smooth and holomorphic Poincaré lemma.

`Stage.PathAt.homotopy` expresses the difference of the endpoint
pullbacks as d ∘ sweep + sweep ∘ d. The local Poincaré lemmas are
`Stage.Good.poincare` and `Scene.Holo.poincare`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set MeasureTheory
open scoped Topology

namespace BSD.Plate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {C : Scene X} {D : Scene Y}

variable {x : X} {f : ℝ × X → Y} {a b : ℝ}

namespace Stage.PathAt

/-- Integrating the velocity contraction preserves right-degree zero
when path slices are holomorphic. -/
theorem sweep_right (hf : C.PathAt D.toStage f a b x)
    (hh : ∀ t ∈ uIcc a b, C.HolAt D (fun y => f (t,y)) x)
    {α : D.Form} (ha : ∀ t ∈ uIcc a b, D.Good α (f (t,x)))
    (hr : ∀ t ∈ uIcc a b, (D.J (f (t,x))).Right 0 (α (f (t,x)))) :
    (C.J x).Right 0 (C.sweep D.toStage f α a b x) := by
  rw [Turn.Right, Tint.deg_iff]
  refine ((hf.tubeGood ha).map_thread (((C.J x).right 0).restrictScalars ℝ)).trans ?_
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [(hf t ht).snip_pull]
  exact ((hh t ht).respects.right ((D.J _).right_cut _ (hr t ht))).eq

/-- Homotopy operator for a path through holomorphic maps
carries holomorphic forms to holomorphic forms.
Both the output and (by homotopy) its derivative have right-degree zero.
No holomorphic extension in time is needed. -/
theorem holo_sweep (hf : C.PathAt D.toStage f a b x)
    (hh : ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc a b, C.HolAt D (fun y => f (t,y)) z)
    {α : D.Form} (ha : ∀ t ∈ uIcc a b, D.Holo α (f (t,x))) :
    C.Holo (C.sweep D.toStage f α a b) x := by
  have h := hf.eventually_along fun t ht => (ha t ht).eventually
  rw [Scene.holo_iff_d_right]
  refine ⟨hf.good_sweep (fun t ht => (ha t ht).good), ?_, ?_⟩
  · filter_upwards [hf.eventually,hh,h] with z hf hh ha
    exact hf.sweep_right hh (fun t ht => (ha t ht).good) (fun t ht => (ha t ht).right)
  · filter_upwards [hf.eventually,hh,h] with z hf hh ha
    rw [hf.d_sweep fun t ht => (ha t ht).good]
    have k (t) (ht : t ∈ uIcc a b) := ((ha t ht).pull (f := fun y => f (t,y)) (hh t ht)).right
    exact ((k b right_mem_uIcc).sub (k a left_mem_uIcc)).sub
      (hf.sweep_right hh (fun t ht => (ha t ht).d.good) (fun t ht => (ha t ht).d.right))

end Stage.PathAt

namespace Scene

/-- Path through holomorphic pointed germs. -/
structure HolUnwind (C : Scene X) (x : X) (g : X → X) (f : ℝ × X → X) : Prop
    extends C.Unwind x g f where
  hol (s : ℝ) : ∀ᶠ p in 𝓝 (s,x), C.HolAt C (fun y => f (p.1,y)) p.2

theorem HolUnwind.holo_sweep {g : X → X} {f : ℝ × X → X} (h : C.HolUnwind x g f)
    {α : C.Form} (ha : C.Holo α x) :
    C.Holo (C.sweep C.toStage f α 0 1) x :=
  h.pathAt.holo_sweep (eventually_tube isCompact_uIcc (fun s _ => h.hol s)) (h.along ha)

theorem LocalIso.holUnwind {c : X → E} {p : E → X}
    (hc : C.LocalIso (Salon E) c p x) (he : c x = 0) :
    C.HolUnwind x (fun _ => x) (fun z => p (z.1 • c z.2)) where
  toUnwind := hc.unwind he
  hol s := by
    have ht : Tendsto (fun z : ℝ × X => z.1 • c z.2) (𝓝 (s,x)) (𝓝 (c x)) := by
      have q : ContinuousAt (fun z : ℝ × X => z.1 • c z.2) (s,x) :=
        continuousAt_fst.smul (hc.continuousAt.comp continuousAt_snd)
      simpa only [ContinuousAt, he, smul_zero] using q
    filter_upwards [continuousAt_snd.eventually hc.hol.eventually, ht.eventually hc.hol_inv.eventually]
      with z h k
    exact (h.const_smul _).trans k

variable (C) in
theorem exists_holUnwind (x : X) : ∃ f, C.HolUnwind x (fun _ => x) f := by
  obtain ⟨_,_,h,he⟩ := C.exists_chart x
  exact ⟨_,h.holUnwind he⟩

/-- Holomorphic Poincaré lemma. -/
theorem Holo.poincare {α : C.Form} (ha : C.Holo α x) (hc : C.Agree x (C.d α) 0) :
    ∃ β, C.Holo β x ∧ C.Agree x α (C.scalar α x • 1 + C.d β) := by
  obtain ⟨_,h⟩ := C.exists_holUnwind x
  exact ⟨_,h.holo_sweep ha,h.poincare ha.good hc⟩

theorem Holo.exists_primitive {α : C.Form} (ha : C.Holo α x) (hc : C.Agree x (C.d α) 0)
    (hz : C.scalar α x = 0) :
    ∃ β, C.Holo β x ∧ C.Agree x α (C.d β) := by
  simpa only [hz, zero_smul, zero_add] using ha.poincare hc

end Scene

/-! ### Unwinding over a submersion -/

open Function

theorem Turn.Respects.exists_partner
    {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] {I : Turn V} {J : Turn W} {L : V →ₗ[ℝ] W}
    (h : I.Respects J L) (hs : Surjective L) :
    ∃ (n : ℕ) (P : V →ₗ[ℝ] (Fin n → ℂ)), I.Respects (Turn.std _) P ∧ Bijective (L.prod P) := by
  let := I.module
  let := J.module
  let := I.isScalarTower
  let := J.isScalarTower
  have : FiniteDimensional ℂ V := I.finite
  have h' : (Turn.std V).Respects (Turn.std W) L := by
    rw [I.std_module, J.std_module]; exact h
  obtain ⟨L,rfl⟩ := respects_std_iff.mp h'
  let e := (Module.finBasis ℂ (LinearMap.ker L)).equivFun
  obtain ⟨P,hP⟩ := e.toLinearMap.exists_extend
  have hr := respects_std P
  rw [I.std_module] at hr
  refine ⟨_,_,hr,(show Bijective (L.prod P) from ?_)⟩
  have q (v : LinearMap.ker L) : P v = e v := LinearMap.congr_fun hP v
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    let x : LinearMap.ker L := ⟨v,LinearMap.mem_ker.mpr (congrArg Prod.fst hv)⟩
    exact congrArg Subtype.val (e.injective (show e x = e 0 by
      rw [map_zero, ← q]; exact congrArg Prod.snd hv))
  · rintro ⟨y,z⟩
    obtain ⟨v,hv⟩ := hs y
    obtain ⟨x,hx⟩ := e.surjective (z - P v)
    refine ⟨x.1 + v, ?_⟩
    change (L _,P _) = _
    rw [map_add, LinearMap.mem_ker.mp x.2, zero_add,
      map_add, q, hx, sub_add_cancel]
    exact Prod.ext hv rfl

namespace Scene
variable {t : X → Y}

/-- Relative coordinates for a holomorphic submersion. -/
theorem HolAt.submersion (ht : C.HolAt D t x) (hs : Surjective (C.D D t x)) :
    ∃ (n : ℕ) (c : X → (Fin n → ℂ)) (p : Y × (Fin n → ℂ) → X),
      C.LocalIso (D.prod (Salon _)) (fun y => (t y, c y)) p x ∧ c x = 0 := by
  obtain ⟨n,P,hP,h⟩ := ht.respects.exists_partner hs
  obtain ⟨c,hc,hx,hP⟩ := C.exists_holAt (Salon (Fin n → ℂ)) x 0 P hP
  subst P
  obtain ⟨p,hp⟩ := (ht.prodMk hc).localIso (by erw [ht.smooth.D_prodMk hc.smooth]; exact h)
  exact ⟨_,_,_,hp,hx⟩

theorem HolAt.relativeUnwind (ht : C.HolAt D t x) (hs : Surjective (C.D D t x)) :
    ∃ (u : Y → X) (f : ℝ × X → X), D.HolAt C u (t x) ∧ u (t x) = x ∧
      (fun y => t (u y)) =ᶠ[𝓝 (t x)] (fun y => y) ∧
      C.HolUnwind x (fun y => u (t y)) f ∧
      ∀ s : ℝ, (fun p => t (f p)) =ᶠ[𝓝 (s,x)] (fun p => t p.2) := by
  obtain ⟨n,c,p,h,hx⟩ := ht.submersion hs
  let S := Salon (Fin n → ℂ)
  have hc : C.HolAt S c x := h.hol.snd
  let r (z : ℝ × X) := (t z.2, z.1 • c z.2)
  have hr (s : ℝ) : C.tube.SmoothAt (D.prod S).toStage r (s,x) :=
    (((Room ℝ).smoothAt_snd C.toStage).trans ht.smooth).prodMk
      (((Room ℝ).smoothAt_fst C.toStage).smul
        (((Room ℝ).smoothAt_snd C.toStage).trans hc.smooth))
  have er (s : ℝ) : r (s,x) = (t x,c x) := by simp [r,hx]
  have tr (s : ℝ) : Tendsto r (𝓝 (s,x)) (𝓝 (t x,c x)) :=
    er s ▸ (hr s).continuousAt
  have k := D.holAt_id.prodMk (D.holAt_const S (x := t x) (c := c x))
  refine ⟨fun y => p (y,c x), fun z => p (r z), k.trans h.hol_inv, h.eq,
    (k.continuousAt.eventually h.right).mono (fun _ => congrArg Prod.fst), ?_,
    fun s => ((tr s).eventually h.right).mono (fun _ => congrArg Prod.fst)⟩
  exact {
    smooth := fun s => (hr s).trans_of_eq h.smooth_inv (er s)
    center := fun s => (congrArg p (er s)).trans h.eq
    start := Eventually.of_forall (fun y => by simp [r,hx])
    finish := h.left.mono (fun y hy => by simpa [r] using hy)
    hol := fun s => by
      filter_upwards [continuousAt_snd.eventually ht.eventually,
        continuousAt_snd.eventually hc.eventually, (tr s).eventually h.hol_inv.eventually]
        with z ht hc hp
      exact (ht.prodMk (hc.const_smul _)).trans hp
  }

variable {t : X → ℂ}

theorem HolAt.surjective_dv (ht : C.HolAt (Salon ℂ) t x) (hn : C.df t x ≠ 0) :
    Surjective (C.dv t x) := by
  have q : ∃ v, C.dv t x v ≠ 0 := by
    by_contra! h
    exact hn (ht.smooth.df_eq_zero.mpr (LinearMap.ext h))
  obtain ⟨v,hv⟩ := q
  intro z
  exact ⟨_,(ht.blue_dv.map_act (z / C.dv t x v) v).trans (div_mul_cancel₀ _ hv)⟩

theorem Holo.top_mul {α : C.Form} (ha : C.Holo α x)
    {z : Blade (C.Tx x)} (hz : (C.J x).High (C.cdim x) z) :
    z * α x = z * C.fn (C.scalar α) x := by
  rw [← Stage.part_zero, ← ha.left_eq, left_apply, ← sub_eq_zero, ← mul_sub]
  have h := ((C.J x).leftTint.high_of_nonpos le_rfl (α x)).sub_part
  exact (C.J x).zero_of_high (hz.mul h) (lt_add_of_pos_right _ (by decide))

theorem HolAt.df_mul_pull (ht : C.HolAt (Salon ℂ) t x)
    {α : (Salon ℂ).Form} (ha : (Salon ℂ).Holo α (t x)) :
    C.df t x * C.pull (Salon ℂ).toStage t α x =
    C.df t x * C.fn (fun y => (Salon ℂ).scalar α (t y)) x := by
  have hi := (Salon ℂ).holAt_id (x := t x)
  rw [← C.pull_fn (Salon ℂ).toStage, ← ht.smooth.pull_df hi.smooth]
  simp only [Stage.pull_apply, ← map_mul]
  rw [ha.top_mul]
  simpa [cdim_salon] using hi.both_df.left.high

/-- Relative holomorphic Poincaré lemma over the line.
We test the relative equality by multiplying by dt. -/
theorem HolAt.poincare (ht : C.HolAt (Salon ℂ) t x) (hn : C.df t x ≠ 0)
    {α : C.Form} (ha : C.Holo α x) (hc : C.Agree x (C.df t * C.d α) 0) :
    ∃ (g : ℂ → ℂ) (β : C.Form), (Salon ℂ).HolAt (Salon ℂ) g (t x) ∧ C.Holo β x ∧
      C.Agree x (C.df t * α) (C.df t * (C.fn (fun y => g (t y)) + C.d β)) := by
  obtain ⟨u,f,hu,eu,-,h,he⟩ := ht.relativeUnwind (ht.surjective_dv hn)
  have q : (Salon ℂ).Holo ((Salon ℂ).pull C.toStage u α) (t x) :=
    Holo.pull (by rw [eu]; exact ha) hu
  refine ⟨_,_,q.scalar,h.holo_sweep ha,(h.homotopy_relative ht.smooth he ha.good hc).trans ?_⟩
  filter_upwards [ht.eventually, ht.smooth.agree_pull_pull hu.smooth α,
    ht.continuousAt.eventually q.eventually] with y ht e q
  simp only [Pi.mul_apply, Pi.add_apply, mul_add, ← e]
  rw [ht.df_mul_pull q]

theorem Holo.cut_const {α : E → Blade E} {z : E} (ha : (Salon E).Holo α z) (v : E) :
    (Salon E).Holo (fun y => Blade.cut v (α y)) z :=
  holo_salon_iff.mpr
    ⟨((Blade.cut v).toContinuousLinearMap.analyticAt _).comp ha.analyticAt,
      ha.eventually_right.mono fun _ => Turn.right_cut _ v⟩

private theorem quotient_in_chart {c : X → E} {p : E → X} (h : C.LocalIso (Salon E) c p x)
    (l : Cov E) (v : E) (hv : l v = 1)
    {α : C.Form} (ha : C.Holo α x)
    (hz : C.Agree x (C.df (fun y => l (c y)) * α) 0) :
    ∃ β, C.Holo β x ∧ C.Agree x α (C.df (fun y => l (c y)) * β) := by
  have k := h.smooth.agree_pull_df (Stage.smooth_linear l _)
  erw [Stage.df_linear l] at k
  have q := h.holo_inv_iff.mpr ha
  let S := (Salon E).toStage
  let A := S.pull C.toStage p α
  let B : S.Form := fun y => Blade.cut v (A y)
  let ω : S.Form := fun _ => Blade.of l
  have a : S.Agree (c x) (ω * A) 0 := by
    apply h.agree_iff.mpr
    rw [map_mul,map_zero]
    exact (k.mul (h.agree_left α)).trans hz
  have b : S.Agree (c x) A (ω * B) := by
    filter_upwards [a] with y e
    change Blade.of l * A y = 0 at e
    have d := Blade.cut_of_mul v l (A y)
    rw [e, map_zero, hv, one_smul] at d
    exact sub_eq_zero.mp d.symm
  refine ⟨_,(q.cut_const v).pull h.hol,(h.agree_left α).symm.trans ((b.pull h.smooth).trans ?_)⟩
  rw [map_mul]
  exact k.mul (.refl _)

/-- Testing relative zero by multiplication by dt is exact. -/
theorem HolAt.exists_quotient (ht : C.HolAt (Salon ℂ) t x) (hn : C.df t x ≠ 0)
    {α : C.Form} (ha : C.Holo α x) (hz : C.Agree x (C.df t * α) 0) :
    ∃ β, C.Holo β x ∧ C.Agree x α (C.df t * β) := by
  obtain ⟨n,c,p,h,-⟩ := ht.submersion (ht.surjective_dv hn)
  rw [prod_salon] at h
  exact quotient_in_chart h (LinearMap.fst ..) (1,0) rfl ha hz

end Scene

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
