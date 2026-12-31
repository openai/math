module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Displays

/-!
# Arithmetic evaluation into Exam at finite coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open GroupTheory.Langlands

open CMP
open scoped Classical

variable {R : Type} [Ring R] {W : Nominal R} {S : Finset VPlace} {M T : Coef}
  {B : Album W} {a : Dye M} {p : ↥S} {l : Lens T M} {h : ℝ}

structure WTriple (W : Nominal R) (a : Dye M) (p : ↥S) (l : Lens T M)
    (t : W.val T) (c : AbsGal ℚ → W.val M) (y : ↥S → W.val M) : Prop where
  lc : IsLocallyConstant c
  viaGS (g k : AbsGal ℚ) : GS.pi S g = GS.pi S k → c g = c k
  cocycle (g k) : c (g*k) = c g + W.map (a g) (c k)
  base : y p = 0
  primitive (v : ↥S) (σ) : c (v.val.loc.galMap σ) =
    W.map (a (v.val.loc.galMap σ)) (y v) - y v +
      W.map (slit p l v 1 (v.val.loc.galMap σ)⁻¹) t

lemma slit_good (hl : l.Good a p) (v : ↥S) : (slit p l v).Good a v := by
  by_cases hv : v = p
  · rwa [hv, slit_self]
  · rw [slit_other _ _ hv]
    exact ⟨IsLocallyConstant.const _, by intros; simp, by intros; simp⟩

namespace WTriple
variable {t : W.val T} {c : AbsGal ℚ → W.val M} {y : ↥S → W.val M}
variable (d : WTriple W a p l t c y)
variable (w : W.Exact) (ha : a.Action) (hl : l.Good a p)
include d

include w ha in
lemma one : c 1 = 0 := by
  have q : a 1 = AddMonoidHom.id M := AddMonoidHom.ext ha.one
  simpa [q, w.id] using d.cocycle 1 1

omit d in
include w ha in
private lemma rep_mul (g k) (x) : W.map (a (g*k)) x = W.map (a g) (W.map (a k) x) := by
  rw [← w.comp, show a (g*k) = (a g).comp (a k) from AddMonoidHom.ext (ha.mul g k)]

include w ha hl in
lemma tag_inv (v : ↥S) (g : AbsGal ℚ) (σ) :
    tag W a p l t c y v (g * v.val.loc.galMap σ) = tag W a p l t c y v g := by
  let k := v.val.loc.galMap σ
  have sl := slit_good hl v
  have key : (a k).comp (slit p l v 1 (g*k)) + slit p l v 1 k⁻¹ = slit p l v 1 g := by
    ext x
    have e := sl.equiv 1 (g*k) σ⁻¹ x
    rw [map_inv] at e
    change slit p l v (1*k⁻¹) (g*k*k⁻¹) x = a k⁻¹⁻¹ _ at e
    rw [one_mul, mul_inv_cancel_right, inv_inv] at e
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, ← e, add_comm]
    exact (sl.cocycle _ _ _ _).symm
  have e := d.primitive v σ
  rw [tag, tag, rep_mul w ha, d.cocycle, e]
  rw [map_sub (W.map (a k)), ← w.comp (a k), ← key, w.add]
  simp only [map_sub, map_add]
  abel

include ha hl in
lemma tag_lc (v : ↥S) : IsLocallyConstant (tag W a p l t c y v) := by
  have sl := slit_good hl v
  have f : IsLocallyConstant (slit p l v 1) :=
    sl.locallyConstant.comp_continuous (continuous_const.prodMk continuous_id)
  exact ((ha.locallyConstant.prodMk f).prodMk d.lc).comp
    (fun z => W.map z.1.1 (W.map z.1.2 t - y v) + z.2)

include w ha hl in
lemma localTag (v : ↥S) (i : ℕ) : OverLoc v.val {i} (fun g => tag W a p l t c y v (g i)) :=
  ⟨⟨(d.tag_lc ha hl v).comp_continuous (continuous_apply _),
      fun _ _ e => congrArg _ (e i (by simp))⟩,
    fun _ _ => d.tag_inv w ha hl ..⟩

include w ha in
/-- Value of switched tag in root coordinates. -/
lemma rotate (v : ↥S) (r g) :
    W.map (a (r*g⁻¹)) (tag W a p l t c y v g) =
      W.map (a r) (W.map (slit p l v 1 g) t - y v) + (c r - c (r*g⁻¹)) := by
  have e := d.cocycle (r*g⁻¹) g
  rw [inv_mul_cancel_right] at e
  rw [tag, map_add, ← rep_mul w ha, inv_mul_cancel_right, e]
  abel

include w ha hl in
lemma edge (v : ↥S) (r g k) :
    W.map (a (r*k⁻¹)) (tag W a p l t c y v k) -
      W.map (a (r*g⁻¹)) (tag W a p l t c y v g) -
      W.map (a r) (W.map (slit p l v g k) t) =
      c (r*g⁻¹) - c (r*k⁻¹) := by
  have sl : slit p l v 1 k = slit p l v 1 g + slit p l v g k :=
    AddMonoidHom.ext ((slit_good hl v).cocycle 1 g k)
  rw [d.rotate w ha, d.rotate w ha, sl, w.add]
  simp only [map_sub, map_add]; abel

lemma edge_over {s : Finset ℕ} {r i j : ℕ} (hr : r ∈ s) (hi : i ∈ s) (hj : j ∈ s) :
    OverGlob S s (fun g => c (g r * (g i)⁻¹) - c (g r * (g j)⁻¹)) := by
  have m k : IsLocallyConstant (fun g : Labels => c (g r * (g k)⁻¹)) :=
    d.lc.comp_continuous ((continuous_apply r).mul (continuous_apply k).inv)
  refine ⟨⟨((m i).prodMk (m j)).comp (fun x => x.1 - x.2),
    fun _ _ e => by rw [e _ hr, e _ hi, e _ hj]⟩,
    fun g k => by simp [mul_assoc], fun g z e => ?_⟩
  exact congrArg₂ (· - ·) (d.viaGS _ _ (by simp [e])) (d.viaGS _ _ (by simp [e]))

variable (o : B.Operates) (s : B.Sky) {J : Finset ℕ}

omit d in
include o ha in
private lemma at_send (v : VPlace) {X : Fan} {i : ℕ} (ki : X ≤ Fan.vertex i)
    (g : Labels) {x b} (hx : B.At g x (B.nomL M (Fan.vertex i).test v b)) :
    B.At g ((B.switch a (Fan.test_mono ki)).loc v x)
      (B.nomL M X.test v (W.map (a (g X.root * (g i)⁻¹)) b)) := by
  refine (o.toBasic.switch_at ha (Fan.test_mono ki) g v x).trans ?_
  rw [← o.toBasic.map_nomL, ← o.toBasic.plain_nomL (Fan.test_mono ki)]
  exact o.toBasic.at_map _ (o.toBasic.at_plain _ hx)

omit d in
include o ha hl in
private lemma at_light (v : ↥S) {X : Fan} {i j : ℕ} (hi : i ∈ X.face) (hj : j ∈ X.face)
    (g : Labels) (t : W.val T) :
    B.At g
      (Pi.single (M := fun u : ↥S => (B.curve M X.test).L u)
        p (B.flash a p l X.test i j t) v)
      (B.nomL M X.test v (W.map (a (g X.root)) (W.map (slit p l v (g i) (g j)) t))) := by
  by_cases e : v = p
  · subst v
    rw [Pi.single_eq_same, slit_self, ← o.exact.comp]
    exact o.flash_ok ha hl _ _ _ hi hj g t
  · rw [Pi.single_eq_of_ne e, slit_other _ _ e]
    simp only [Pi.zero_apply, o.exact.zero, map_zero]
    exact Album.at_refl _

include o hl s in
lemma mem_exam (sc : Scene S h) (act : a.Good S)
    {z : B.Paper S M T J} (hz : Displays B a p l z t c y) :
    z ∈ B.exam S h a p l J := by
  rw [B.mem_exam]
  intro X hX i j eq ki kj
  have hi : i.val ∈ X.face := by simp [eq]
  have hj : j.val ∈ X.face := by simp [eq]
  obtain ⟨x, hx, ex⟩ := hz.vertices i
  obtain ⟨b, hb, eb⟩ := hz.vertices j
  obtain ⟨u, hu, eu⟩ := s.glob X.test _ sc hX (d.edge_over X.rooted hi hj)
  rw [B.score_apply, ← hx, ← hb, o.send_mk sc act hX, o.send_mk sc act hX, hz.first,
    Curve.Fil.light, LinearMap.comp_apply, ← map_sub, ← map_sub, Curve.mkP_zero]
  refine ⟨u, hu, fun v => o.toBasic.at_ext fun g => (eu v g).trans ?_⟩
  dsimp only
  rw [← d.edge o.exact act.toAction hl v, map_sub, map_sub]
  exact (((at_send act.toAction o v kj g ((eb v).2 g)).sub
    (at_send act.toAction o v ki g ((ex v).2 g))).sub
      (at_light act.toAction hl o v hi hj g t)).symm

end WTriple

structure Classroom (B : Album W) (h : ℝ) (a : Dye M) (p : ↥S) (l : Lens T M) : Prop where
  operates : B.Operates
  sky : B.Sky
  scene : Scene S h
  dye : a.Good S
  lens : l.Good a p

variable {t : W.val T} {c : AbsGal ℚ → W.val M} {y : ↥S → W.val M}

lemma WTriple.exists_display (d : WTriple W a p l t c y) (r : Classroom B h a p l) (J : Finset ℕ) :
    ∃ z : B.exam S h a p l J, Displays B a p l z.val t c y := by
  let xx (i : ↥J) (v : ↥S) := B.showAt (Fan.vertex i).test v
    (fun g => tag W a p l t c y v (g i))
  let z : B.Paper S M T J := (t, fun i => (B.curve M _).mkP S _ (xx i))
  have loc := d.localTag r.operates.exact r.dye.toAction r.lens
  have dz : Displays B a p l z t c y :=
    ⟨d.one r.operates.exact r.dye.toAction, d.base, rfl,
      fun i => ⟨xx i, rfl, fun v => ⟨r.sky.tail_vertex _ _ _ (loc v i),
        r.sky.loc (Fan.vertex i).test _ _ (loc v i)⟩⟩⟩
  exact ⟨⟨z, d.mem_exam r.lens r.operates r.sky r.scene r.dye dz⟩, dz⟩

namespace Classroom

variable {A : Type} [AddCommGroup A] [Module R A]
variable (r : Classroom B h a p l) (J : Finset ℕ)
variable (τ : A →ₗ[R] W.val T)
  (γ : AbsGal ℚ → A →ₗ[R] W.val M) (ψ : ↥S → A →ₗ[R] W.val M)
variable (d : ∀ x, WTriple W a p l (τ x) (fun g => γ g x) (fun v => ψ v x))

include r d

lemma exists_eval : ∃ f : A →ₗ[R] B.exam S h a p l J, ∀ x,
    Displays B a p l (f x).val (τ x) (fun g => γ g x) (fun v => ψ v x) := by
  choose f ef using fun x => (d x).exists_display r J
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, ef⟩
  · intro x y
    refine Subtype.ext ((ef _).unique r.operates.toBasic ?_)
    simp only [map_add]
    exact (ef x).add (ef y)
  · intro a x
    refine Subtype.ext ((ef _).unique r.operates.toBasic ?_)
    simp only [map_smul]
    exact (ef x).smul a

def eval : A →ₗ[R] B.exam S h a p l J := (r.exists_eval J τ γ ψ d).choose

lemma displays_eval (x) :
    Displays B a p l (r.eval J τ γ ψ d x).val (τ x) (fun g => γ g x) (fun v => ψ v x) :=
  (r.exists_eval J τ γ ψ d).choose_spec x

end Classroom

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
