module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Plus
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.PreRen
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Det

/-!
# Basic operations for standard systems
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob

variable {C : Sheet} {s t : Finset ℕ} {rw : Bool} {A : HMat ℕ} {f : HMat ℕ → C.Arr}
  {r : ℕ → ℕ}

section Standard
variable {J : Type} {W W' : WallRep C J} [C.Length] {c c' : ℝ}

theorem IsStd.toDet (h : W.IsStd s rw c) : W.IsDet (.axes s rw) (Length.loc C) s c where
  laws := h.laws
  cover := h.cover
  isLocal := fun _ _ => trivial
  len a := h.rk a

theorem IsDet.toStd (h : W.IsDet (.axes s rw) (Length.loc C) s c) :
    W.IsStd s rw c :=
  ⟨h.laws, h.cover, fun a => h.len a⟩

theorem IsStd.typed (h : W.IsStd s rw c) : W.Typed (.axes s rw) := h.laws.typed

theorem IsStd.rk_diagId (h : W.IsStd s rw c) :
    (W.X (.diagId s)).rk = c := by
  rw [h.rk (WallDom.valid_diagId ..)]
  simp

theorem IsStd.nonneg (h : W.IsStd s rw c) : 0 ≤ c := h.rk_diagId ▸ rk_nonneg _

theorem IsStd.preRen (h : W.IsStd t rw c) (hr : Set.BijOn r s t) :
    (W.preRen r).IsStd s rw c where
  laws := h.laws.preRen (WallDom.axes_ren _ hr.mapsTo hr.injOn)
  cover := h.cover.preRen (WallDom.axes_ren _ hr.mapsTo hr.injOn)
  rk hA := by
    rw [preRen_X, h.rk (hA.ren hr.mapsTo),
      HMat.detP_restr_of_bijOn hr (fun _ i _ j => hA.on.ren_apply hr.injOn i j)]

theorem Iso.isStd (i : W.Iso (.axes s rw) W' f)
    (h : W.IsStd s rw c) (t' : W'.Typed (.axes s rw)) :
    W'.IsStd s rw c where
  laws := i.laws (WallDom.axes_closed ..) t' h.laws
  cover := i.cover (WallDom.axes_closed ..) t' h.cover
  rk hA := by rw [← (i.on hA).tgt, ← (i.iso hA).rk_eq, (i.on hA).src, h.rk hA]

theorem Agree.isStd (i : W.Agree (.axes s rw) W') (h : W.IsStd s rw c) : W'.IsStd s rw c :=
  (i.iso h.typed).isStd h (i.typed (WallDom.axes_closed ..) h.typed)

variable [C.Ranked]

theorem IsStd.nonzero (h : W.IsStd s rw c) (hA : (WallDom.axes s rw).Valid A) :
    (W.X A).full ≠ ⊥ ↔ c ≠ 0 ∧ A.PosDefOn s := by
  rw [Ne, ← rk_eq_zero, h.rk hA, mul_eq_zero, HMat.detP_eq_zero, HMat.posDef_restr_iff]
  simp

theorem IsStd.zero_of_not_posDef (h : W.IsStd s rw c) (hA : (WallDom.axes s rw).Valid A)
    (hpd : ¬A.PosDefOn s) : (W.X A).full = ⊥ := by
  by_contra hneq
  exact hpd ((h.nonzero hA).mp hneq).2

theorem IsStd.joint (h : W.IsStd s rw c) (h' : W'.IsStd s rw c') :
    W.JointSupport W' (.axes s rw) := by
  intro A B hA hB nz
  have pd : A.PosDefOn s := by
    by_contra hh
    apply nz
    rw [plus_X, ← box_full_full, h.zero_of_not_posDef hA hh, h'.zero_of_not_posDef hA hh, box_bot_bot]
  constructor
  · by_cases e : (W.X B).full = ⊥
    · exact .inr e
    · exact .inl ((h.nonzero hA).mpr ⟨((h.nonzero hB).mp e).1, pd⟩)
  · by_cases e : (W'.X B).full = ⊥
    · exact .inr e
    · exact .inl ((h'.nonzero hA).mpr ⟨((h'.nonzero hB).mp e).1, pd⟩)

theorem IsStd.plus (h : W.IsStd s rw c) (h' : W'.IsStd s rw c') :
    (W.plus W').IsStd s rw (c+c') where
  laws := h.laws.plus h'.laws (WallDom.axes_closed ..)
  cover := h.cover.plus h'.cover (WallDom.axes_closed ..) h.typed h'.typed (h.joint h')
  rk hA := by rw [plus_X, rk_plus, h.rk hA, h'.rk hA, add_mul]

end Standard

section Triangle
open WallDom
variable {W W' : WallRep C ℤ} {i j : ℕ}

private theorem pair_sub (hi : i ∈ s) (hj : j ∈ s) : ({i,j} : Finset ℕ) ⊆ s :=
  Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩

theorem valid_triWidth (rw : Bool) (hi : i ∈ s) (hj : j ∈ s) :
    (axes s rw).Valid (triWidth s i j) :=
  (valid_diagId ..).add (((valid_diagId ..).mono (pair_sub hi hj)).smul
    ((axes_closed ..).rat (RatReal.ofNat 3)))

theorem ren_triWidth (hr : Set.BijOn r s t) (hi : i ∈ s) (hj : j ∈ s) :
    (triWidth s i j).ren r = triWidth t (r i) (r j) := by
  have e : s.image r = t := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hr.image_eq]
  have hi' : Set.InjOn r ↑({i,j} : Finset ℕ) := hr.injOn.mono (pair_sub hi hj)
  simp [triWidth, HMat.ren_diagId hr.injOn, HMat.ren_diagId hi', e]

theorem TriangleAt.preRen (h : W.TriangleAt (r i) (r j) (A.ren r)) :
    (W.preRen r).TriangleAt i j A := by
  intro k a ha h₀ h₁
  simpa only [preRen_im, Wall.ren, QMat.renR_add, QMat.renR_unitRow] using h k ha h₀ h₁

theorem Triangle.preRen (h : W.Triangle t) (hr : Set.BijOn r s t) :
    (W.preRen r).Triangle s := by
  intro i j hi hj hij
  apply TriangleAt.preRen
  rw [ren_triWidth hr hi hj]
  exact h (hr.mapsTo hi) (hr.mapsTo hj) (mt (hr.injOn hi hj) hij)

/-- Builder for triangle incidence at a width, providing domain witnesses. -/
theorem triangleAt_intro (rw : Bool) (hi : i ∈ s) (hj : j ∈ s)
    (H : ∀ (k : ℤ) ⦃a : ℝ⦄, RatReal a → 0 < a → a < 1 →
      let p : Wall ℤ := ⟨QMat.unitRow i + QMat.unitRow j, 0, 1⟩
      let q : Wall ℤ := ⟨QMat.unitRow i, k, a⟩
      let r : Wall ℤ := ⟨QMat.unitRow j, -k, 1-a⟩
      (axes s rw).Step p → (axes s rw).Step q → (axes s rw).Step r →
      W.im p A ≤ W.im q A ⊔ W.im r A) : W.TriangleAt i j A := by
  intro k a ha h₀ h₁
  exact H k ha h₀ h₁
    ⟨ray_unitRow_add rw hi hj, (axes_closed ..).one, zero_le_one⟩
    ⟨ray_unitRow rw hi, (axes_closed ..).rat ha, h₀.le⟩
    ⟨ray_unitRow rw hj, (axes_closed ..).rat (RatReal.one.sub ha), sub_nonneg.mpr h₁.le⟩

theorem Hom.triangleAt (h : W.Hom (axes s rw) W' f)
    (e : ∀ ⦃B⦄, (axes s rw).Valid B → (f B).Epi) (t' : W'.Typed (axes s rw))
    (hi : i ∈ s) (hj : j ∈ s) (hA : (axes s rw).Valid A)
    (tr : W.TriangleAt i j A) : W'.TriangleAt i j A := by
  apply triangleAt_intro rw hi hj
  intro k a ha h₀ h₁ p q r hp hq hr
  have dc := axes_closed s rw
  rw [← h.map_im dc t' hA hp (e (dc.back hA hp))]
  refine ((f A).map_mono (show W.im p A ≤ W.im q A ⊔ W.im r A from tr k ha h₀ h₁)).trans ?_
  rw [map_sup]
  exact sup_le_sup (h.map_im_le dc hA hq) (h.map_im_le dc hA hr)

theorem Hom.triangle (h : W.Hom (axes s rw) W' f)
    (e : ∀ ⦃B⦄, (axes s rw).Valid B → (f B).Epi) (t' : W'.Typed (axes s rw))
    (tr : W.Triangle s) : W'.Triangle s :=
  fun _ _ hi hj hij =>
    h.triangleAt e t' hi hj (valid_triWidth rw hi hj) (tr hi hj hij)

theorem Iso.triangle (h : W.Iso (axes s rw) W' f)
    (t' : W'.Typed (axes s rw)) (tr : W.Triangle s) : W'.Triangle s :=
  h.toHom.triangle (fun _ => h.epi) t' tr

theorem TriangleAt.plus (h : W.TriangleAt i j A) (h' : W'.TriangleAt i j A)
    (t : W.Typed (axes s rw)) (t' : W'.Typed (axes s rw))
    (hi : i ∈ s) (hj : j ∈ s) (hA : (axes s rw).Valid A) :
    (W.plus W').TriangleAt i j A := by
  apply triangleAt_intro rw hi hj
  intro k a ha h₀ h₁ p q r hp hq hr
  have dc := axes_closed s rw
  rw [t.plus_im t' dc hA hp, t.plus_im t' dc hA hq, t.plus_im t' dc hA hr, ← box_sup]
  exact box_mono _ _ (h k ha h₀ h₁) (h' k ha h₀ h₁)

theorem Triangle.plus (h : W.Triangle s) (h' : W'.Triangle s)
    (t : W.Typed (axes s rw)) (t' : W'.Typed (axes s rw)) :
    (W.plus W').Triangle s :=
  fun _ _ hi hj hij =>
    (h hi hj hij).plus (h' hi hj hij) t t' hi hj (valid_triWidth rw hi hj)

end Triangle
end OAI.NumberTheory.BSD.RADCOM.WallRep
