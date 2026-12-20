module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescSection

/-!
# Gluing horizontal frames for fpqc descent

Let `f : Y → X` be fpqc and `L` a line on `Y` with descent datum.
Suppose we know there are local (on `X`) horizontal frames.
Ratios of horizontal frames descend to regular units on `X`, and
give a line on `X`.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LineDescent

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence LineBundle

variable {X Y W T : Scheme.{0}} {f : Y ⟶ X}

structure Datum (f : Y ⟶ X) where
  L : Y.Line
  δ : (pullback f f).Rawˣ
  reg : ((pullback.fst f f).lineMap L / (pullback.snd f f).lineMap L).Reg δ.val
  cocycle : ∀ {Z : Scheme.{0}} (a b c : Z ⟶ Y)
    (h : a ≫ f = b ≫ f) (k : b ≫ f = c ≫ f),
    (pullback.lift a b h).rawMap δ * (pullback.lift b c k).rawMap δ =
      (pullback.lift a c (h.trans k)).rawMap δ

variable (D : Datum f)

abbrev d {a b : W ⟶ Y} (h : a ≫ f = b ≫ f) : W.Raw :=
  (pullback.lift a b h).rawMap D.δ

lemma d_unit {a b : W ⟶ Y} (h : a ≫ f = b ≫ f) : IsUnit (d D h) := D.δ.isUnit.map _


lemma raw_comp (a : T ⟶ W) (b : W ⟶ Y) (s : Y.Raw) :
    (a ≫ b).rawMap s = a.rawMap (b.rawMap s) := by simp

lemma line_comp (a : T ⟶ W) (b : W ⟶ Y) (M : Y.Line) :
    (a ≫ b).lineMap M = a.lineMap (b.lineMap M) := by simp

lemma d_reg {a b : W ⟶ Y} (h : a ≫ f = b ≫ f) :
    (a.lineMap D.L / b.lineMap D.L).Reg (d D h) := by
  simpa only [map_div, ← line_comp, pullback.lift_fst, pullback.lift_snd] using
    D.reg.pull (pullback.lift a b h)

lemma d_id (a : W ⟶ Y) : d D (a := a) rfl = 1 :=
  (d_unit D (a := a) rfl).mul_left_cancel ((D.cocycle a a a rfl rfl).trans (mul_one _).symm)

lemma pull_d (g : T ⟶ W) {a b : W ⟶ Y} (h : a ≫ f = b ≫ f)
    {i j : T ⟶ Y} (hi : g ≫ a = i) (hj : g ≫ b = j) (k : i ≫ f = j ≫ f) :
    g.rawMap (d D h) = d D k := by
  have : g ≫ pullback.lift _ _ h = pullback.lift _ _ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hi]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hj]
  unfold d
  rw [← raw_comp, this]

structure Local where
  U : X.Opens
  e : Y.Rawˣ
  reg : D.L.RegOn (f ⁻¹ᵁ U) e.val
  hor : ∀ {W : Scheme.{0}} (a b : W ⟶ Y) (h : a ≫ f = b ≫ f)
    (w : W), f (a w) ∈ U → a.rawMap e w = d D h w * b.rawMap e w

def diagonal (t : X → X.Rawˣ) : X.Rawˣ :=
  (show IsUnit (fun x => (t x).val x) from
   Pi.isUnit_iff.mpr (fun x => Pi.isUnit_iff.mp (t x).isUnit x)).unit

lemma unit_surj (a : T ⟶ W) [IsOpenImmersion a] (u : T.Rawˣ) :
    ∃ v : W.Rawˣ, a.rawMap v = u := by
  obtain ⟨s,h⟩ := a.rawMap_surjective u.val
  have hu : IsUnit (a.rawMap s) := h.symm ▸ u.isUnit
  refine ⟨unitize s, ?_⟩
  rw [← h]
  funext t
  rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply,
    unitize_apply ((a.isUnit_rawMap ..).mp (Pi.isUnit_iff.mp hu t))]

lemma surj_restrict [Surjective f] (U : X.Opens) : Surjective (f ∣_ U) :=
  IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance U

attribute [local instance] surj_restrict

variable [Flat f] [Surjective f] [QuasiCompact f]

lemma descend_regOn (U : X.Opens) (s : X.Raw)
    (h : (1 : Y.Line).RegOn (f ⁻¹ᵁ U) (f.rawMap s)) :
    (1 : X.Line).RegOn U s := by
  rw [← reg_pull_ι, ← (f ∣_ U).fpqc_reg_iff, ← raw_comp,
    morphismRestrict_ι, raw_comp, map_one, map_one]
  simpa only [map_one] using h.pull_ι

lemma descend_unit (U : X.Opens) (s : Y.Rawˣ)
    (reg : (1 : Y.Line).RegOn (f ⁻¹ᵁ U) s.val)
    (hor : ∀ {W : Scheme.{0}} (a b : W ⟶ Y), a ≫ f = b ≫ f →
      ∀ w : W, f (a w) ∈ U → a.rawMap s w = b.rawMap s w) :
    ∃ t : X.Rawˣ, ∀ y, f y ∈ U → f.rawMap t y = s.val y := by
  let j := (f ⁻¹ᵁ U).ι
  have r : ((f ∣_ U).lineMap 1).Reg (j.rawMap s) := by
    simpa only [map_one] using reg.pull_ι
  let g := f ∣_ U
  obtain ⟨v,_,e⟩ := (f ∣_ U).fpqc_frame
    (u := Units.map j.rawMap.toMonoidHom s) r (by
      change (pullback.fst g g).rawMap (j.rawMap s) = (pullback.snd g g).rawMap (j.rawMap s)
      rw [← raw_comp, ← raw_comp]
      funext w
      exact hor _ _ (by
        dsimp [j]
        rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
          ← Category.assoc, pullback.condition, Category.assoc]) w
        (by rw [Scheme.Hom.comp_apply]; exact (pullback.fst g g w).2))
  obtain ⟨t,h⟩ := unit_surj U.ι v
  rw [← h, ← raw_comp, morphismRestrict_ι, raw_comp] at e
  refine ⟨t, fun y hy => ?_⟩
  exact (j.bijective_mapOs ⟨y,hy⟩).injective (congrFun e ⟨y,hy⟩)

lemma ratio (A B : Local D) :
    ∃ t : X.Rawˣ, ∀ y, f y ∈ A.U → f y ∈ B.U →
      f.rawMap t y * B.e.val y = A.e.val y := by
  let s := A.e * B.e⁻¹
  have e : s.val * B.e.val = A.e.val := by simp [s]
  have ea {W : Scheme.{0}} (a : W ⟶ Y) (w : W) :
      a.rawMap s w * a.rawMap B.e w = a.rawMap A.e w := by
    rw [← e, map_mul]; rfl
  obtain ⟨t,ht⟩ := descend_unit (f := f) (A.U ⊓ B.U) s
    (fun y hy => by
      have h := (A.reg (x := y) hy.1).mul (B.reg (x := y) hy.2).inv
      rw [mul_inv_cancel] at h; exact h)
    (fun a b h w hw => by
      apply (Pi.isUnit_iff.mp (B.e.isUnit.map a.rawMap) w).mul_right_cancel
      rw [ea, A.hor a b h w hw.1, B.hor a b h w hw.2, ← ea b, mul_left_comm])
  refine ⟨t, fun y hy ky => ?_⟩
  rw [ht y ⟨hy,ky⟩]; exact congrFun e y

lemma descend_line (N : Y.Line)
    (h : ∀ x : X, ∃ u : X.Rawˣ, ∃ U : X.Opens, x ∈ U ∧
      N.RegOn (f ⁻¹ᵁ U) (f.rawMap u.val)) :
    ∃ M : X.Line, f.lineMap M = N := by
  let A : Atlas X.𝒪 := {
    Frame x u := ∃ U : X.Opens, x ∈ U ∧ N.RegOn (f ⁻¹ᵁ U) (f.rawMap u.val)
    cover := h
    eventually := by
      rintro x u ⟨U,hx,hu⟩
      exact Filter.eventually_of_mem (U.isOpen.mem_nhds hx) (fun _ hy => ⟨U,hy,hu⟩)
    compat := by
      rintro x u v ⟨U,hx,hu⟩ ⟨V,kx,hv⟩
      refine descend_regOn (f := f) (U ⊓ V) _ ?_ (x := x) ⟨hx,kx⟩
      intro y hy
      let w := Units.map f.rawMap.toMonoidHom u
      rw [map_mul]
      exact (RegAt.frame_iff (u := w) (hu hy.1)).mp (hv hy.2)
  }
  refine ⟨A.line, ext_frame fun y => ?_⟩
  obtain ⟨u,U,hx,hu⟩ := h (f y)
  exact ⟨Units.map f.rawMap.toMonoidHom u,
    (A.regAt_line ⟨U,hx,hu⟩).pull f y, hu hx⟩

lemma glue (h : ∀ x : X, ∃ A : Local D, x ∈ A.U) :
    ∃ M : X.Line, ∃ e : Y.Rawˣ, (D.L / f.lineMap M).Reg e.val ∧
      (pullback.fst f f).rawMap e = ↑D.δ * (pullback.snd f f).rawMap e := by
  choose A ha using h
  let e := diagonal (fun y => (A (f y)).e)
  obtain ⟨M,hM⟩ := descend_line (f := f) (D.L / Y.principalLine e) (by
    intro x
    choose t ht using fun z => ratio D (A x) (A z)
    let V := f ⁻¹ᵁ (A x).U
    have hr : D.L.RegOn V (e.val * f.rawMap (diagonal t)) :=
      (A x).reg.congr V.isOpen (by
        intro y hy
        rw [Pi.mul_apply, mul_comm]
        exact (ht (f y) y hy (ha _)).symm)
    refine ⟨diagonal t, (A x).U, ha x, fun y hy => regAt_principal_mul (u := e) |>.mp ?_⟩
    rw [mul_comm, div_mul_cancel]
    exact hr hy)
  refine ⟨M,e,?_,?_⟩
  · rw [hM, div_div_cancel]
    exact Y.reg_principalLine e
  · let a := pullback.fst f f
    let b := pullback.snd f f
    have k : a ≫ f = b ≫ f := pullback.condition
    have ed : d D k = D.δ := by
      have : pullback.lift a b k = 𝟙 _ :=
        pullback.hom_ext (by rw [pullback.lift_fst, Category.id_comp]) (by rw [pullback.lift_snd, Category.id_comp])
      simp [d,this]
    funext w
    have ew : f (a w) = f (b w) := by rw [← Scheme.Hom.comp_apply, k, Scheme.Hom.comp_apply]
    have he := (A (f (a w))).hor a b k w (ha _)
    change a.rawMap (A (f (a w))).e w = D.δ.val w * b.rawMap (A (f (b w))).e w
    rw [← ew, he, ed]

end OAI.AlgebraicGeometry.FunctionFieldBSD.LineDescent
