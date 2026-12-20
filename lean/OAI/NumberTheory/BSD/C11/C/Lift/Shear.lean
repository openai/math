module

public import OAI.NumberTheory.BSD.C11.C.Lift.Transverse
public import OAI.NumberTheory.BSD.C11.Script.QColumn
public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
public import OAI.NumberTheory.BSD.C09.Chart.PaletteAPI
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.QChart

open C11

variable {G : Stage} [G.Full] {P : Palette G}
variable {ι : Type} [Fintype ι]

section
variable (D : QChart ι P) (x y : P.Expr)

/-- Regular graph. -/
def Rational (f : P.obj x ⟶ₒ P.obj y) : Prop :=
  (D.d (P.pair x y)).reg (P.graph x y f)

/-- Pole matrix of a rational map. -/
def pole (f : P.obj x ⟶ₒ P.obj y) : QHerm ι :=
  (D.d x).d ⊤ - (D.d (P.pair x y)).d (P.graph x y f)

lemma inner_pole (f : P.obj x ⟶ₒ P.obj y) {t : QHerm ι} (ht : 0 ≤ t) :
    ⟪D.pole x y f, t⟫ = (D.scalar t ht).poleOn x y f ⊤ := by
  rw [pole, inner_sub_left, Chart.poleOn, Chart.graphOn_top]
  rfl

lemma eval_pole (f : P.obj x ⟶ₒ P.obj y) (z : QCol ι) :
    (D.pole x y f).eval z = (D.probe z).poleOn x y f ⊤ := by
  rw [← QHerm.inner_rankOne, inner_pole _ _ _ _ (QHerm.rankOne_nonneg z)]
  rfl

/-- Integrality at probes transverse to an integral direction `w`. -/
def TransIntegral (f : P.obj x ⟶ₒ P.obj y) (w : ι → ℤ) : Prop :=
  ∀ z : QCol ι, zᴴ * QCol.ofInt w = 0 → (D.probe z).Integral x y f

end

variable {D : QChart ι P} {x y z : P.Expr} {f : P.obj x ⟶ₒ P.obj y}

lemma Rational.scalar (hf : D.Rational x y f) (t : QHerm ι) (ht : 0 ≤ t) :
    (D.scalar t ht).Rational x y f := hf

lemma Rational.probe (hf : D.Rational x y f) (v : QCol ι) :
    (D.probe v).Rational x y f := hf

lemma Rational.pole_nonneg (hf : D.Rational x y f) : 0 ≤ D.pole x y f := by
  rw [QHerm.nonneg_iff]
  intro v
  rw [eval_pole]
  exact (hf.probe v).poleOn_nonneg ((D.probe v).d x).reg_top

lemma rational_scalar_iff (t : QHerm ι) (ht : 0 ≤ t) :
    (D.scalar t ht).Rational x y f ↔ D.Rational x y f := Iff.rfl

lemma rational_probe_iff (v : QCol ι) :
    (D.probe v).Rational x y f ↔ D.Rational x y f := Iff.rfl

lemma Integral.rational (hf : D.Integral x y f) : D.Rational x y f :=
  (rational_probe_iff 0).mp (hf 0).rational

lemma Rational.scalar_integral_iff (hf : D.Rational x y f) (t : QHerm ι) (ht : 0 ≤ t) :
    (D.scalar t ht).Integral x y f ↔ ⟪D.pole x y f, t⟫ = 0 := by
  rw [← Chart.pole_eq_zero, inner_pole _ _ _ _ ht, (hf.scalar t ht).poleOn_top,
    ENNReal.toReal_eq_zero_iff, or_iff_left (hf.scalar t ht).pole_ne_top]

lemma Rational.probe_integral_iff (hf : D.Rational x y f) (v : QCol ι) :
    (D.probe v).Integral x y f ↔ (D.pole x y f).eval v = 0 := by
  rw [← QHerm.inner_rankOne]
  exact hf.scalar_integral_iff _ (QHerm.rankOne_nonneg _)

lemma Rational.integral_iff (hf : D.Rational x y f) :
    D.Integral x y f ↔ D.pole x y f = 0 := by
  unfold Integral
  simp only [hf.probe_integral_iff]
  constructor
  · exact fun h => QHerm.ext_eval (by simpa)
  · intro h v
    simp [h]

variable {w : ι → ℤ}

lemma TransIntegral.rational (hf : D.TransIntegral x y f w) : D.Rational x y f :=
  (rational_probe_iff 0).mp (hf 0 (by simp)).rational

lemma TransIntegral.pole (hf : D.TransIntegral x y f w) :
    D.pole x y f ∈ Submodule.span ℝ {QHerm.rankOne (QCol.ofInt w)} := by
  obtain ⟨c, _, hc⟩ := QHerm.eq_nonneg_smul_rankOne hf.rational.pole_nonneg (QCol.ofInt w)
    (fun v h => (hf.rational.probe_integral_iff v).mp (hf v h))
  exact Submodule.mem_span_singleton.mpr ⟨c,hc⟩

lemma TransIntegral.scalar (hf : D.TransIntegral x y f w)
    (t : QHerm ι) (ht : 0 ≤ t) (h : Transverse w t) :
    (D.scalar t ht).Integral x y f := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hf.pole
  rw [hf.rational.scalar_integral_iff, ← hc, real_inner_smul_left, QHerm.rankOne_inner,
    QHerm.eval_eq_inner, h, inner_zero_right, mul_zero]

lemma TransIntegral.integral_of_second {w' : ι → ℤ} (hf : D.TransIntegral x y f w)
    (hf' : D.TransIntegral x y f w') (i : ι) (hi : w i = 0) (hi' : w' i ≠ 0) :
    D.Integral x y f := by
  rw [hf.rational.integral_iff]
  refine QHerm.eq_zero_of_span_rankOne_of_asymmetric_zero hf.pole hf'.pole i ?_ ?_
  · rw [QCol.ofInt_apply, hi, Int.cast_zero]
  · rw [QCol.ofInt_apply]
    rw [← Quaternion.coe_intCast]
    intro e
    exact hi' (Int.cast_eq_zero (α := ℝ) |>.mp (congrArg (fun z : Quaternion ℝ => z.re) e))

lemma Rational.reg_map (hf : D.Rational x y f) {U} (hu : (D.d x).reg U) :
    (D.d y).reg (f.map U) :=
  (hf.probe 0).reg_map hu

lemma Rational.map_bound (hf : D.Rational x y f) (hi : Function.Injective f)
    {U} (hu : (D.d x).reg U) :
    (D.d x).d U ≤ (D.d y).d (f.map U) + D.pole x y f := by
  intro v
  have h := (hf.probe v).paidOn.map_extd U
  have hu' : ((D.probe v).d x).reg U := hu
  rw [Hom.ker_eq_bot.mpr hi, inf_bot_eq, Degree.extd_bot, zero_add,
    Degree.extd_eq _ hu', Degree.extd_eq _ ((hf.probe v).reg_map hu'),
    ← WithBot.coe_add, WithBot.coe_le_coe] at h
  simpa [eval_pole] using h

lemma TransIntegral.d_sub_mem {e : P.obj x ⟶ₒ P.obj x} (he : D.TransIntegral x x e w)
    (hi : Function.Bijective e) {U} (hu : (D.d x).reg U) :
    (D.d x).d (e.map U) - (D.d x).d U ∈ Submodule.span ℝ {QHerm.rankOne (QCol.ofInt w)} := by
  rw [show _ - _ = (D.d x).d (e.map U) + D.pole x x e - (D.d x).d U - D.pole x x e by abel]
  refine Submodule.sub_mem _ ?_ he.pole
  refine (QHerm.eq_nonneg_smul_rankOne
    (sub_nonneg.mpr (he.rational.map_bound hi.injective hu)) (QCol.ofInt w) ?_).elim
      fun c h => Submodule.mem_span_singleton.mpr ⟨c,h.2⟩
  · intro v hv
    have he' := he v hv
    rw [QHerm.eval_sub, QHerm.eval_add, (he.rational.probe_integral_iff v).mp he',
      add_zero, sub_eq_zero]
    simpa using (he'.satMono hi.injective (by rw [Hom.range_eq_top.mpr hi.surjective])).d_map U

/-! ### Shear calculus -/

def Respects (D : QChart ι P) (Δ : Submodule ℝ (QHerm ι)) (x y : P.Expr)
    (f : P.obj x ⟶ₒ P.obj y) : Prop :=
  ∀ (U : (P.obj x).Cut), (D.d x).reg U →
    (D.d y).reg (f.map U) ∧ (D.d y).d (f.map U) - (D.d x).d U ∈ Δ

variable {Δ : Submodule ℝ (QHerm ι)} {g : P.obj y ⟶ₒ P.obj z}

lemma Respects.comp (hg : D.Respects Δ y z g) (hf : D.Respects Δ x y f) :
    D.Respects Δ x z (g.comp f) := by
  intro U hu
  rw [Hom.comp_map]
  obtain ⟨hv,h⟩ := hf U hu
  obtain ⟨hw,k⟩ := hg _ hv
  exact ⟨hw, by simpa using Δ.add_mem k h⟩

private lemma satMono_d_map (hf : ∀ v, (D.probe v).SatMono x y f) (U : (P.obj x).Cut) :
    (D.d y).d (f.map U) = (D.d x).d U :=
  QHerm.ext_eval fun v => by simpa using (hf v).d_map U

lemma respects_of_satMono (hf : ∀ v, (D.probe v).SatMono x y f) :
    D.Respects Δ x y f := by
  intro U hu
  rw [satMono_d_map hf, sub_self]
  exact ⟨(hf 0).reg_map.mpr hu, Δ.zero_mem⟩

lemma respects_comp_satMono_iff (hg : ∀ v, (D.probe v).SatMono y z g) :
    D.Respects Δ x z (g.comp f) ↔ D.Respects Δ x y f := by
  refine ⟨fun h U hu => ?_, fun h => (respects_of_satMono hg).comp h⟩
  specialize h U hu
  rw [Hom.comp_map, satMono_d_map hg] at h
  exact ⟨(hg 0).reg_map.mp h.1, h.2⟩

section
variable {C : Stage} {A X Y : C.Obj}

/-- The shear w.r.t. a coordinate projection `p` and complementary inclusion `q`. -/
def shear (f : X ⟶ₒ Y) (p : A ⟶ₒ X) (q : Y ⟶ₒ A) : A ⟶ₒ A :=
  A.id + q.comp (f.comp p)

@[simp] lemma shear_apply (f : X ⟶ₒ Y) (p : A ⟶ₒ X) (q : Y ⟶ₒ A) (a) :
    shear f p q a = a + q (f (p a)) := rfl

variable {p : A ⟶ₒ X} {q : Y ⟶ₒ A}

lemma shear_add (f g : X ⟶ₒ Y) (h : ∀ y, p (q y) = 0) :
    shear (f + g) p q = (shear g p q).comp (shear f p q) := by
  ext
  simp [Hom.comp_apply, h, add_assoc]

lemma shear_bijective (f : X ⟶ₒ Y) (h : ∀ y, p (q y) = 0) :
    Function.Bijective (shear f p q) := by
  have hl (a) : shear (-f) p q (shear f p q a) = a := by simp [h]
  exact ⟨Function.LeftInverse.injective hl, fun a => ⟨shear (-f) p q a, by simp [h]⟩⟩

end

/-- Maps giving shears respecting degree modulo `Δ`. -/
structure Shearable (D : QChart ι P) (Δ : Submodule ℝ (QHerm ι)) (x y : P.Expr)
    (f : P.obj x ⟶ₒ P.obj y) : Prop where
  rational : D.Rational x y f
  respects (a : P.Expr)
    {p : P.obj a ⟶ₒ P.obj x} {q : P.obj y ⟶ₒ P.obj a} :
    D.Integral a x p → D.Integral y a q → (∀ t, p (q t) = 0) →
    D.Respects Δ a a (shear f p q)

lemma Integral.shearable (hf : D.Integral x y f) : D.Shearable Δ x y f := by
  refine ⟨hf.rational, ?_⟩
  intro a p q hp hq h
  apply respects_of_satMono
  intro v
  have hh : (D.probe v).Integral a a (shear f p q) :=
    (Chart.integral_id ..).add ((hq v).comp ((hf v).comp (hp v)))
  have hb := shear_bijective f h
  exact hh.satMono hb.injective (by rw [Hom.range_eq_top.mpr hb.surjective])

lemma TransIntegral.shearable (hf : D.TransIntegral x y f w)
    (hw : QHerm.rankOne (QCol.ofInt w) ∈ Δ) : D.Shearable Δ x y f := by
  refine ⟨hf.rational, ?_⟩
  intro a p q hp hq h
  have hh : D.TransIntegral a a (shear f p q) w :=
    fun v hv => (Chart.integral_id ..).add ((hq v).comp ((hf v hv).comp (hp v)))

  intro U hu
  exact ⟨hh.rational.reg_map hu, (Submodule.span_singleton_le_iff_mem ..).mpr hw
    (hh.d_sub_mem (shear_bijective f h) hu)⟩

lemma Shearable.neg (hf : D.Shearable Δ x y f) : D.Shearable Δ x y (-f) := by
  refine ⟨(rational_probe_iff 0).mp ((hf.rational.probe 0).neg), ?_⟩
  intro a p q hp hq h
  have he : shear (-f) p q = shear f p (-q) := by ext; simp
  rw [he]
  exact hf.respects a hp (fun v => (hq v).neg) (fun _ => by simp [h])

lemma Shearable.add {f' : P.obj x ⟶ₒ P.obj y} (hf : D.Shearable Δ x y f)
    (hf' : D.Shearable Δ x y f') : D.Shearable Δ x y (f + f') := by
  refine ⟨(rational_probe_iff 0).mp ((hf.rational.probe 0).add (hf'.rational.probe 0)), ?_⟩
  intro a p q hp hq h
  rw [shear_add _ _ h]
  exact (hf'.respects a hp hq h).comp (hf.respects a hp hq h)

lemma Shearable.comp (hg : D.Shearable Δ y z g)
    (hf : D.Shearable Δ x y f) : D.Shearable Δ x z (g.comp f) := by
  refine ⟨(rational_probe_iff 0).mp ((hg.rational.probe 0).comp (hf.rational.probe 0)), ?_⟩
  intro a p q hp hq h
  have hi (v) : (D.probe v).SatMono a (P.pair a y) (P.inl a y) := by
    apply (Chart.integral_inl ..).satMono_of_split (Chart.integral_fst ..)
    ext
    simp [Hom.comp_apply]
  rw [← respects_comp_satMono_iff hi]
  /- Introduce scratch coordinates y.
     Record f p in these, shear using g, then clear them again. -/
  let F (u) := shear u (p.comp (P.fst a y)) (P.inr a y)
  let G' := shear g (P.snd a y) ((P.inl a y).comp q)
  have hF {u} (hu : D.Shearable Δ x y u) :
      D.Respects Δ (P.pair a y) (P.pair a y) (F u) :=
    hu.respects _ (fun v => (hp v).comp (Chart.integral_fst ..))
      (fun _ => Chart.integral_inr ..) (fun _ => by simp [Hom.comp_apply])
  have hG : D.Respects Δ (P.pair a y) (P.pair a y) G' :=
    hg.respects _ (fun _ => Chart.integral_snd ..)
      (fun v => (hi v).integral.comp (hq v)) (fun _ => by simp [Hom.comp_apply])
  have he : (P.inl a y).comp (shear (g.comp f) p q) =
      (F (-f)).comp (G'.comp ((F f).comp (P.inl a y))) := by
    ext
    simp [Hom.comp_apply, F, G', h]
  rw [he]
  exact (hF hf.neg).comp (hG.comp ((hF hf).comp (respects_of_satMono hi)))

lemma shearable_zero (D : QChart ι P) (Δ : Submodule ℝ (QHerm ι)) (x y : P.Expr) :
    D.Shearable Δ x y 0 :=
  Integral.shearable (fun _ => Chart.integral_zero ..)

lemma shearable_sum {κ : Type*} (s : Finset κ) (f : κ → (P.obj x ⟶ₒ P.obj y))
    (h : ∀ i ∈ s, D.Shearable Δ x y (f i)) : D.Shearable Δ x y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shearable_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun _ h' => h _ (Finset.mem_insert_of_mem h')))

def shearRing (D : QChart ι P) (Δ : Submodule ℝ (QHerm ι)) (x : P.Expr) :
    Subring (P.obj x ⟶ₒ P.obj x) where
  carrier := {f | D.Shearable Δ x x f}
  zero_mem' := shearable_zero ..
  one_mem' := Integral.shearable (fun _ => Chart.integral_id ..)
  add_mem' := fun hf hg => Shearable.add hf hg
  neg_mem' := fun hf => Shearable.neg hf
  mul_mem' := fun hf hg => Shearable.comp hf hg

/-- If `f` gives a splitting of the projection on a cut, degree additivity
holds modulo `Δ`. -/
lemma Shearable.splitting (hf : D.Shearable Δ x y f)
    {U : (P.obj (P.pair x y)).Cut} {V : (P.obj x).Cut} {K : (P.obj y).Cut}
    (hv : (P.fst x y).map U = V) (hk : (P.inr x y).comap U = K)
    (hvr : (D.d x).reg V) (hkr : (D.d y).reg K)
    (h : ∀ a ∈ V, P.pack x y a (f a) ∈ U) :
    (D.d (P.pair x y)).d U - ((D.d x).d V + (D.d y).d K) ∈ Δ := by
  have he : (shear f (P.fst x y) (P.inr x y)).map (P.pairCut x y V K) = U := by
    apply le_antisymm
    · rw [Hom.map_le]
      intro p
      induction p using P.pairInduction with
      | mk a b =>
        simp only [Palette.mem_pairCut, Palette.fst_pack, Palette.snd_pack]
        rintro ⟨ha,hb⟩
        have hb' : P.inr x y b ∈ U := Hom.mem_comap.mp (hk.symm ▸ hb)
        simpa using U.add_mem hb' (h a ha)
    · intro p hp
      induction p using P.pairInduction with
      | mk a b =>
        have ha : a ∈ V := by
          rw [← hv]
          exact Hom.mem_map.mpr ⟨_,hp,P.fst_pack ..⟩
        have hb : b - f a ∈ K := by
          rw [← hk, Hom.mem_comap]
          simpa using U.sub_mem hp (h a ha)
        exact Hom.mem_map.mpr ⟨P.pack x y a (b - f a), by simp [ha,hb], by simp⟩
  have hadd := D.add x y V K
  rw [QDegree.extd_eq _ hvr, QDegree.extd_eq _ hkr, ← WithBot.coe_add] at hadd
  have hr : (D.d (P.pair x y)).reg (P.pairCut x y V K) := by
    rw [← QDegree.extd_ne_bot, hadd]
    simp
  rw [QDegree.extd_eq _ hr, WithBot.coe_eq_coe] at hadd
  rw [← he, ← hadd]
  exact (hf.respects _ (fun _ => Chart.integral_fst ..) (fun _ => Chart.integral_inr ..)
    (fun _ => by simp) _ hr).2

open Lift

/-- Changing basis removes all degree ambiguity. -/
lemma splitting_all {D : QChart (ι × Fin 2) P}
    {U : (P.obj (P.pair x y)).Cut} {V : (P.obj x).Cut} {K : (P.obj y).Cut}
    (hv : (P.fst x y).map U = V) (hk : (P.inr x y).comap U = K)
    (hvr : (D.d x).reg V) (hkr : (D.d y).reg K)
    (h : ∀ b : Fin 2 → Fin 2 → ℤ, IsUnit (b 0 0 * b 1 1 - b 0 1 * b 1 0) →
      ∃ f, D.Shearable (diagSpan ι b) x y f ∧ ∀ a ∈ V, P.pack x y a (f a) ∈ U) :
    (D.d (P.pair x y)).d U = (D.d x).d V + (D.d y).d K := by
  refine sub_eq_zero.mp (eq_zero_of_mem_diagSpan (fun b hb => ?_))
  obtain ⟨f,hf,h⟩ := h b hb
  exact hf.splitting hv hk hvr hkr h

end OAI.NumberTheory.BSD.QChart
