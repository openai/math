module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Orientation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Jacobian

/-!
Integration of forms on an oriented manifold. Construction and chart formula.
Use linear extension to arbitrary forms (commuting with conjugation and
factoring through top degree).
-/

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

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}
variable {m n : ℕ}

section Room

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Integral over a vector space, using coordinates of a basis. -/
def roomInt (b : Basis (Fin n) ℝ E) (a : (Room E).Form) : ℂ :=
  ∫ x, Blade.eval (List.ofFn b) (a x) ∂b.addHaar

/-- Change of variables for forms on regions in vector spaces. -/
theorem roomInt_change {b : Basis (Fin m) ℝ E} {c : Basis (Fin n) ℝ F}
    {U : Set E} {f : E → F} {s : ℝ} (hu : MeasurableSet U) (hi : InjOn f U)
    (hf : ∀ x ∈ U, (Axis.ofBasis b).room.SignedAt (Axis.ofBasis c).room f x s)
    {a : (Room E).Form} {d : (Room F).Form}
    (ha : ∀ x ∉ U, a x = 0) (hd : ∀ y ∉ f '' U, d y = 0)
    (he : ∀ x ∈ U, a x = (Room E).pull (Room F) f d x) :
    roomInt c d = s • roomInt b a := by
  rcases U.eq_empty_or_nonempty with rfl|⟨x₀,hx₀⟩
  · simp only [image_empty] at hd
    simp [roomInt, fun x => ha x (notMem_empty _), fun y => hd y (notMem_empty _)]
  have hmn := (hf x₀ hx₀).dim_eq
  simp [finrank_eq_card_basis b,finrank_eq_card_basis c] at hmn
  subst n
  let e := (b.equiv c (Equiv.refl _)).toContinuousLinearEquiv
  have hc : b.map e.toLinearEquiv = c := by ext; simp [e]
  have hmap : Measure.map e b.addHaar = c.addHaar := by
    rw [b.map_addHaar e,hc]
  have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let g := fun x => e.symm (f x)
  let g' := fun x => e.symm.toContinuousLinearMap.comp (fderiv ℝ f x)
  have hg : InjOn g U := e.symm.injective.injOn.comp hi (mapsTo_univ _ _)
  have hg' (x) (hx : x ∈ U) : HasFDerivWithinAt g (g' x) U x :=
    (e.symm.hasFDerivAt.comp x (hf x hx).smooth.differentiableAt.hasFDerivAt).hasFDerivWithinAt
  let A := fun x => Blade.eval (List.ofFn b) (a x)
  let B := fun x => Blade.eval (List.ofFn c) (d (e x))
  unfold roomInt
  rw [← hmap, hem.integral_map, ← integral_smul]
  calc
    _ = ∫ x in g '' U, B x ∂b.addHaar := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
      intro x hx
      rw [hd, map_zero]
      rintro ⟨z,hz,h⟩
      exact hx ⟨z,hz,by simp [g,h]⟩
    _ = ∫ x in U, |(g' x).det| • B (g x) ∂b.addHaar :=
      integral_image_eq_integral_abs_det_fderiv_smul _ hu hg' hg _
    _ = ∫ x in U, s • A x ∂b.addHaar := by
      apply setIntegral_congr_fun hu
      intro x hx
      dsimp only [A,B,g]
      rw [he x hx, pull_apply, D_room]
      erw [Axis.eval_basis_pull b c (fderiv ℝ f x).toLinearMap (d (f x)),
        e.apply_symm_apply, smul_smul]
      congr 1
      let L := (fderiv ℝ f x).toLinearMap
      have de : c.det (L ∘ b) = (g' x).det := by
        rw [← hc,Basis.det_map]
        change b.det ((g' x).toLinearMap ∘ b) = _
        rw [Basis.det_comp, Basis.det_self,mul_one]
      have hp : 0 < s * c.det (L ∘ b) :=
        ((Axis.frame_ofBasis b).signed_iff_det (Axis.frame_ofBasis c) (hf x hx).abs).mp
          (hf x hx).signed
      rw [← de, ← abs_of_pos hp, abs_mul,(hf x hx).abs,one_mul]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [A, ha x hx]

variable {a a' : (Room E).Form}

theorem Test.integrable_eval (ha : (Room E).Test a) (vs : List E) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun x => Blade.eval vs (a x)) μ :=
  ((Blade.eval vs).continuous_of_finiteDimensional.comp ha.continuous).integrable_of_hasCompactSupport
    (ha.hasCompactSupport.comp_left (map_zero _))

theorem roomInt_add (b : Basis (Fin n) ℝ E) (ha : (Room E).Test a) (ha' : (Room E).Test a') :
    roomInt b (a+a') = roomInt b a + roomInt b a' := by
  simp only [roomInt, Pi.add_apply,map_add]
  exact integral_add (ha.integrable_eval ..) (ha'.integrable_eval ..)

theorem roomInt_smul (b : Basis (Fin n) ℝ E) (z : ℂ) (a) :
    roomInt b (z • a) = z • roomInt b a := by
  simp only [roomInt, Pi.smul_apply,map_smul, integral_smul]

theorem roomInt_topPart (b : Basis (Fin n) ℝ E) (a) :
    roomInt b ((Room E).topPart a) = roomInt b a := by
  simp only [roomInt, topPart_apply]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  exact (Blade.eval_part (List.ofFn b) _ (a x)).trans
    (_root_.ite_eq_left (by simp [finrank_eq_card_basis b]))

theorem roomInt_bar (b : Basis (Fin n) ℝ E) (a) :
    roomInt b ((Room E).bar a) = conj (roomInt b a) := by
  simp only [roomInt, bar_apply]
  rw [← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    Blade.eval_bar (List.ofFn b) (a x))

theorem roomInt_extension (b : Basis (Fin n) ℝ E) :
    ∃ L : (Room E).Form →ₗ[ℂ] ℂ, ∀ a, (Room E).Test a → L a = roomInt b a :=
  exists_extend_test _ (fun _ _ => roomInt_add b) (fun z a _ => roomInt_smul b z a)

end Room

namespace Orientation

variable {o : M.Orientation} {s t : ℝ} {a : M.Form}

section
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

private theorem overlap {b : Basis (Fin m) ℝ E} {c : Basis (Fin n) ℝ F}
    {f : E → X} {g : F → X}
    (w : (Room E).Window M f) (v : (Room F).Window M g)
    (hf : ∀ x, (Axis.ofBasis b).room.SignedAt o f x s)
    (hg : ∀ y, (Axis.ofBasis c).room.SignedAt o g y t)
    (hs : M.supp a ⊆ range f) (ht : M.supp a ⊆ range g) :
    s • roomInt b ((Room E).pull M f a) = t • roomInt c ((Room F).pull M g a) := by
  let k := fun x => invFun g (f x)
  let U := f ⁻¹' range g
  have hu : IsOpen U := v.isOpen_range.preimage w.continuous
  have eqn (x) (hx : x ∈ U) : g (k x) = f x := invFun_eq hx
  have hi : InjOn k U := fun x hx y hy he =>
    w.inj (by rw [← eqn x hx,← eqn y hy,he])
  have hk (x) (hx : x ∈ U) : (Axis.ofBasis b).room.SignedAt
      (Axis.ofBasis c).room k x (s*t) := by
    apply (hf x).trans
    have h := (hg (k x)).symm (v.localIso _)
    rwa [eqn x hx] at h
  have eq : roomInt c ((Room F).pull M g a) =
      (s*t) • roomInt b ((Room E).pull M f a) := by
    apply roomInt_change hu.measurableSet hi hk
    · intro x hx
      rw [pull_apply,M.eq_zero_of_notMem_supp (mt (@ht _) hx),map_zero]
    · intro y hy
      have : g y ∉ M.supp a := by
        intro h
        obtain ⟨x,hx⟩ := hs h
        have hm : x ∈ U := ⟨y,hx.symm⟩
        exact hy ⟨x,hm,v.inj ((eqn x hm).trans hx)⟩
      rw [pull_apply,M.eq_zero_of_notMem_supp this,map_zero]
    · intro x hx
      rw [(hk x hx).smooth.pull_pull (v.smooth _)]
      exact (Room E).pull_congr M (by
        filter_upwards [hu.mem_nhds hx] with y hy using (eqn y hy).symm) _
  rw [eq,smul_smul,mul_left_comm t,(hg 0).sq,mul_one]

end

def Normalized (o : M.Orientation) (I : M.Form →ₗ[ℂ] ℂ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} (b : Basis (Fin n) ℝ E) {f : E → X},
    (Room E).Window M f → ∀ {s : ℝ}, (∀ x, (Axis.ofBasis b).room.SignedAt o f x s) →
      ∀ {a}, M.Test a → M.supp a ⊆ range f →
        I a = s • roomInt b ((Room E).pull M f a)

private structure Parcel (o : M.Orientation) where
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  n : ℕ
  b : Basis (Fin n) ℝ E
  f : E → X
  w : (Room E).Window M f
  s : ℝ
  hf : ∀ x, (Axis.ofBasis b).room.SignedAt o f x s

attribute [local instance] Parcel.normed Parcel.space Parcel.finite Parcel.meas Parcel.borel

private theorem exists_normalized (o : M.Orientation) : ∃ I, o.Normalized I := by
  have cov (x : X) : ∃ i : Parcel o, x ∈ range i.f := by
    obtain ⟨f,w,hf,h0,_⟩ := o.exists_tuple (x := x) univ_mem
    exact ⟨⟨_,_,Pi.basisFun ..,f,w,1,hf⟩,0,h0⟩
  have aux (i : Parcel o) : ∃ L : M.Form →ₗ[ℂ] ℂ, ∀ a, M.Test a →
      M.supp a ⊆ range i.f → L a = i.s • roomInt i.b ((Room i.E).pull M i.f a) := by
    obtain ⟨R,hR⟩ := roomInt_extension i.b
    exact ⟨i.s • (R ∘ₗ ((Room _).pull M i.f).toLinearMap), fun a ha hs =>
      congrArg (i.s • ·) (hR _ (i.w.test_pull ha hs))⟩
  choose L hL using aux
  obtain ⟨I,hI⟩ := glue_test _ (fun i => i.w.isOpen_range) cov L
    (fun i j a ha hs ht => by
      rw [hL i a ha hs,hL j a ha ht]
      exact overlap i.w j.w i.hf j.hf hs ht)
  refine ⟨I,?_⟩
  intro E _ _ _ _ _ n b f w s hf a ha hs
  let i : Parcel o := ⟨E,n,b,f,w,s,hf⟩
  exact (hI i a ha hs).trans (hL i a ha hs)

structure Law (o : M.Orientation) (I : M.Form →ₗ[ℂ] ℂ) : Prop where
  normalized : o.Normalized I
  top (a : M.Form) : I (M.topPart a) = I a
  bar (a : M.Form) : I (M.bar a) = conj (I a)

theorem exists_law (o : M.Orientation) : ∃ I, o.Law I := by
  obtain ⟨I,hI⟩ := exists_normalized o
  let G : M.Form →ₗ[ℂ] ℂ := {
    toFun := fun a => (I a + conj (I (M.bar a))) / 2
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp [M.bar_smul]; ring
  }
  have hG : o.Normalized G := by
    intro E _ _ _ _ _ n b f w s hf a ha hs
    dsimp only [G,LinearMap.coe_mk,AddHom.coe_mk]
    rw [hI b w hf ha hs,hI b w hf ha.bar (by rwa [supp_bar]),pull_bar,roomInt_bar]
    simp
  refine ⟨G ∘ₗ M.topPart,?_,?_,?_⟩
  · intro E _ _ _ _ _ n b f w s hf a ha hs
    rw [LinearMap.comp_apply,hG b w hf ha.topPart ((M.supp_topPart _).trans hs),
      pull_topPart w.dim_eq, roomInt_topPart]
  · intro a
    simp only [LinearMap.comp_apply,topPart_idem]
  · intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply, ← M.bar_topPart]
    simp [G,bar_bar,add_comm]
    rw [map_ofNat]

/-- Integral, canonically determined on test forms. -/
def integral (o : M.Orientation) : M.Form →ₗ[ℂ] ℂ := (exists_law o).choose

theorem law (o : M.Orientation) : o.Law o.integral := (exists_law o).choose_spec

theorem integral_topPart (o : M.Orientation) (a) : o.integral (M.topPart a) = o.integral a :=
  o.law.top _

theorem integral_bar (o : M.Orientation) (a) : o.integral (M.bar a) = conj (o.integral a) :=
  o.law.bar _

theorem integral_congr (o : M.Orientation) {a b : M.Form} (h : ∀ x,
      Blade.part (M.dim x) (a x) = Blade.part (M.dim x) (b x)) :
    o.integral a = o.integral b := by
  rw [← o.integral_topPart a, ← o.integral_topPart b]
  exact congrArg _ (show M.topPart a = M.topPart b from funext h)

theorem integral_eq_zero (o : M.Orientation) {a : M.Form}
    (h : ∀ x, Blade.part (M.dim x) (a x) = 0) : o.integral a = 0 := by
  rw [← o.integral_topPart a, show M.topPart a = 0 from funext h,map_zero]

variable [MeasurableSpace E] [BorelSpace E]

theorem integral_window_signed (o : M.Orientation) (b : Basis (Fin n) ℝ E)
    {f : E → X} (w : (Room E).Window M f)
    (hf : ∀ x, (Axis.ofBasis b).room.SignedAt o f x s)
    (ha : M.Test a) (hs : M.supp a ⊆ range f) :
    o.integral a = s • roomInt b ((Room E).pull M f a) :=
  o.law.normalized b w hf ha hs

theorem integral_window (o : M.Orientation) (b : Basis (Fin n) ℝ E)
    {f : E → X} (w : (Room E).Window M f)
    (hf : (Axis.ofBasis b).room.Preserves o f)
    (ha : M.Test a) (hs : M.supp a ⊆ range f) :
    o.integral a = roomInt b ((Room E).pull M f a) := by
  rw [o.integral_window_signed b w hf ha hs,one_smul]

theorem integral_room (b : Basis (Fin n) ℝ E) {a : (Room E).Form}
    (ha : (Room E).Test a) :
    (Axis.ofBasis b).room.integral a = roomInt b a := by
  rw [integral_window _ b (Window.refl _) (preserves_id _) ha (fun x _ => ⟨x,rfl⟩),pull_id]

theorem integral_tuple (o : M.Orientation)
    {f : (Fin n → ℝ) → X} (w : (Room _).Window M f)
    (hf : (Axis.tuple n).room.Preserves o f) (ha : M.Test a) (hs : M.supp a ⊆ range f) :
    o.integral a = roomInt (Pi.basisFun ..) ((Room _).pull M f a) :=
  o.integral_window _ w hf ha hs

/-- Localize a goal to test forms supported in tuple windows. -/
theorem localize_test (o : M.Orientation) (goal : M.Form → Prop)
    (zero : goal 0) (add : ∀ a b, M.Test a → M.Test b → goal a → goal b → goal (a+b))
    (step : ∀ (n : ℕ) (f : (Fin n → ℝ) → X), (Room _).Window M f →
      (Axis.tuple n).room.Preserves o f → ∀ a, M.Test a → M.supp a ⊆ range f → goal a)
    (ha : M.Test a) : goal a := by
  refine Stage.localize_test ha goal zero add (fun x _ => ?_)
  obtain ⟨f,w,hf,h0,_⟩ := o.exists_tuple (x := x) univ_mem
  exact ⟨_,w.isOpen_range.mem_nhds ⟨_,h0⟩,step _ f w hf⟩

theorem Normalized.eq_integral {I : M.Form →ₗ[ℂ] ℂ} (h : o.Normalized I) (ha : M.Test a) :
    I a = o.integral a :=
  o.localize_test (fun a => I a = o.integral a) (by simp)
    (fun _ _ _ _ h k => by rw [map_add,map_add,h,k])
    (fun n f w hf _ ht hs => (h (Pi.basisFun ..) w hf ht hs).trans
      (o.law.normalized (Pi.basisFun ..) w hf ht hs).symm) ha

variable {f : X → Y}

theorem integral_push_signed (o : M.Orientation) (p : N.Orientation)
    (w : M.Window N f) (hf : ∀ x, o.SignedAt p f x s) (ha : M.Test a) :
    p.integral (w.push a) = s • o.integral a := by
  refine o.localize_test (fun a => p.integral (w.push a) = s • o.integral a) (by simp)
    (fun _ _ _ _ h k => by rw [map_add,map_add,map_add,h,k,smul_add]) ?_ ha
  intro n g v hg b hb hs
  have hsign : ∀ x, (Axis.tuple n).room.SignedAt p (fun x => f (g x)) x s :=
    fun x => by simpa using SignedAt.trans (hg x) (hf _)
  have hsub : N.supp (w.push b) ⊆ range (fun x => f (g x)) := by
    rw [w.supp_push_of_compact hb.compact]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := hs hx
    exact ⟨y,rfl⟩
  rw [p.integral_window_signed (Pi.basisFun ..) (v.trans w) hsign (w.test_push hb) hsub,
    o.integral_tuple v hg hb hs, ← v.smooth.pull_pull w.smooth,w.pull_push]

theorem integral_push (o : M.Orientation) (p : N.Orientation)
    (w : M.Window N f) (hf : o.Preserves p f) (ha : M.Test a) :
    p.integral (w.push a) = o.integral a := by
  rw [o.integral_push_signed p w hf ha,one_smul]

theorem integral_pull_signed (o : M.Orientation) (p : N.Orientation)
    (w : M.Window N f) (hf : ∀ x, o.SignedAt p f x s)
    {c : N.Form} (hc : N.Test c) (hs : N.supp c ⊆ range f) :
    p.integral c = s • o.integral (M.pull N f c) := by
  rw [← o.integral_push_signed p w hf (w.test_pull hc hs),w.push_pull hs]

theorem integral_pull (o : M.Orientation) (p : N.Orientation)
    (w : M.Window N f) (hf : o.Preserves p f)
    {c : N.Form} (hc : N.Test c) (hs : N.supp c ⊆ range f) :
    o.integral (M.pull N f c) = p.integral c := by
  rw [o.integral_pull_signed p w hf hc hs,one_smul]

theorem integral_cut (o : M.Orientation) (U : Opens X) (ha : M.Test a)
    (hs : M.supp a ⊆ U) :
    (o.cut U).integral (fun x => a x) = o.integral a := by
  rw [← M.pull_cut]
  exact integral_pull _ _ (M.window_cut U) (o.preserves_cut U) ha
    (fun x h => ⟨⟨x,hs h⟩,rfl⟩)

/-- Change of variables in an open set. -/
theorem integral_change_signed (o : M.Orientation) (p : N.Orientation)
    {U : Set X} (hu : IsOpen U) (hi : InjOn f U)
    (hf : ∀ x ∈ U, o.SignedAt p f x s)
    {c : N.Form} (ha : M.Test a) (hc : N.Test c)
    (hs : M.supp a ⊆ U) (ht : N.supp c ⊆ f '' U)
    (he : ∀ x ∈ U, a x = M.pull N f c x) :
    p.integral c = s • o.integral a := by
  let V : Opens X := ⟨U,hu⟩
  have h : ∀ x, (o.cut V).SignedAt p (fun x => f x) x s := fun x => by
    simpa using SignedAt.trans (o.preserves_cut V x) (hf x x.prop)
  have w : (M.cut V).Window N (fun x => f x) :=
    ⟨fun x y e => Subtype.ext (hi x.prop y.prop e), fun x => (h x).localIso⟩
  have sub : N.supp c ⊆ range (fun x : V => f x) := by
    intro y hy
    obtain ⟨x,hx,e⟩ := ht hy
    exact ⟨⟨x,hx⟩,e⟩
  have eq : (fun x : V => a x) = fun x : V => M.pull N f c x :=
    funext fun x => he x x.prop
  rw [(o.cut V).integral_pull_signed p w h hc sub,pull_fromCut, ← o.integral_cut V ha hs, eq]

theorem integral_change (o : M.Orientation) (p : N.Orientation)
    {U : Set X} (hu : IsOpen U) (hi : InjOn f U)
    (hf : ∀ x ∈ U, o.PreservesAt p f x)
    {c : N.Form} (ha : M.Test a) (hc : N.Test c)
    (hs : M.supp a ⊆ U) (ht : N.supp c ⊆ f '' U)
    (he : ∀ x ∈ U, a x = M.pull N f c x) :
    o.integral a = p.integral c := by
  rw [o.integral_change_signed p hu hi hf ha hc hs ht he,one_smul]

end Orientation
end Stage

namespace Scene

/-- Integral with respect to the complex orientation. -/
abbrev integral (M : Scene X) : M.Form →ₗ[ℂ] ℂ := M.orientation.integral

theorem integral_change (M : Scene X) (N : Scene Y)
    {f : X → Y} {U : Set X} (hu : IsOpen U) (hi : InjOn f U)
    (hf : ∀ x ∈ U, M.HolAt N f x) (hd : ∀ x ∈ U, Bijective (M.D N f x))
    {a : M.Form} {c : N.Form} (ha : M.Test a) (hc : N.Test c)
    (hs : M.supp a ⊆ U) (ht : N.supp c ⊆ f '' U)
    (he : ∀ x ∈ U, a x = M.pull N f c x) :
    M.integral a = N.integral c :=
  M.orientation.integral_change N.orientation hu hi
    (fun x hx => (hf x hx).preservesAt (hd x hx)) ha hc hs ht he

end Scene
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
