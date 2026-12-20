module

public import OAI.NumberTheory.BSD.C03.Place.Basic
public import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Degrees under reduction

- Twisting is additive exact, preserves volume, shifts degree.
- Reduction is exact on bundle sequences, landing in torsion;
  the reduction of a bundle has degree weight × duration × rank.
-/

noncomputable section
public section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace) {s t : ℝ} {X Y Z : A.C.Obj} {B D : A.Bundle}

/-! ## Twisting -/

@[expose] def twHom (t : ℝ) (f : B ⟶ᵦ D) : v.tw t B ⟶ᵦ v.tw t D :=
  ⟨(v.SH t).map f.obj, f.fiber, (v.gen_SH_map t B D _).trans f.gen_obj⟩

@[simp] theorem twHom_obj (t : ℝ) (f : B ⟶ᵦ D) :
    (v.twHom t f).obj = (v.SH t).map f.obj := rfl
@[simp] theorem twHom_fiber (t : ℝ) (f : B ⟶ᵦ D) :
    (v.twHom t f).fiber = f.fiber := rfl

@[expose] def twIso (t : ℝ) (e : B ≅ᵦ D) : v.tw t B ≅ᵦ v.tw t D :=
  ⟨(v.SH t).mapIso e.obj, e.fiber, (v.twHom t e.hom).comm⟩

@[simp] theorem twIso_obj (t : ℝ) (e : B ≅ᵦ D) :
    (v.twIso t e).obj = (v.SH t).mapIso e.obj := rfl
@[simp] theorem twIso_fiber (t : ℝ) (e : B ≅ᵦ D) :
    (v.twIso t e).fiber = e.fiber := rfl

theorem TF_SH (t : ℝ) (h : TF X) : TF ((v.SH t).obj X) :=
  (v.tw t (.mkObj A X h)).free

private theorem vol_degree_tf (t : ℝ) (h : TF X) :
    ((v.SH t).obj X).vol = X.vol ∧
    A.degree ((v.SH t).obj X) = A.degree X + v.n * t * X.vol := by
  let B := Bundle.mkObj A X h
  constructor
  · exact (v.tw t B).vol_obj.trans B.vol_obj.symm
  · have hm (D : A.Bundle) : D.form.mass = D.mass :=
      (D.form.bundle.ofIntegralIso D (.refl _)
        D.integral_form_bundle' (by
          rw [Iso.symm_refl]
          exact D.integral_form_bundle)).mass_eq
    change (v.tw t B).mass = B.mass + _ * B.obj.vol
    rw [← hm, form_tw, v.mass_shift, hm, B.vol_obj]
    rfl

private theorem vol_degree (t : ℝ) (Z : A.C.Obj) :
    ((v.SH t).obj Z).vol = Z.vol ∧
    A.degree ((v.SH t).obj Z) = A.degree Z + v.n * t * Z.vol := by
  obtain ⟨Y,hY,g,hg⟩ := A.exists_cover Z
  let X := g.ker.sub
  have hX : TF X := hY.sub _
  let f : X ⟶ₒ Y := g.ker.incl
  have h : f.Short g := ⟨g.lexact_ker.injective, g.lexact_ker.exact, hg⟩
  have h' : ((v.SH t).map f).Short ((v.SH t).map g) :=
    ⟨(v.SH t).map_injective h.injective, (v.SH t).map_rexact h.rexact⟩
  obtain ⟨vx,dx⟩ := v.vol_degree_tf t hX
  obtain ⟨vy,dy⟩ := v.vol_degree_tf t hY
  constructor
  · exact add_left_cancel (h'.vol.symm.trans (vy.trans
      (h.vol.trans (congrArg (· + Z.vol) vx.symm))))
  · apply add_left_cancel (a := A.degree ((v.SH t).obj X))
    rw [A.degree_short h', dy, dx, h.vol, mul_add, add_add_add_comm (A.degree X),
      A.degree_short h]

@[simp] theorem vol_SH (t : ℝ) (X : A.C.Obj) :
    ((v.SH t).obj X).vol = X.vol := (v.vol_degree t X).1

theorem degree_SH (t : ℝ) (X : A.C.Obj) :
    A.degree ((v.SH t).obj X) = A.degree X + v.n * t * X.vol :=
  (v.vol_degree t X).2

@[simp] theorem len_SH (t : ℝ) (U : X.Cut) : len ((v.SH t).cut U) = len U :=
  (Hom.rk_of_injective ((v.SH t).map_injective U.incl_injective)).trans
    ((v.vol_SH t _).trans U.vol_sub)

theorem dlen_SH (t : ℝ) (U : X.Cut) :
    A.dlen ((v.SH t).cut U) = A.dlen U + v.n * t * len U := by
  rw [AddFun.cut, A.dlen_range ((v.SH t).map_injective U.incl_injective),
    v.degree_SH, U.vol_sub, A.degree_sub]

/-! ## Incoming transition -/

@[expose] def enterHom (ht : t ≤ 0) (B : A.Bundle) : v.tw t B ⟶ᵦ B :=
  ⟨v.enter ht B.obj, B.fiber.id, v.gen_enter ht B⟩

@[simp] theorem enterHom_obj (ht : t ≤ 0) (B : A.Bundle) :
    (v.enterHom ht B).obj = v.enter ht B.obj := rfl
@[simp] theorem enterHom_fiber (ht : t ≤ 0) (B : A.Bundle) :
    (v.enterHom ht B).fiber = B.fiber.id := rfl

theorem enter_natural_apply (ht : t ≤ 0) (f : X ⟶ₒ Y) (x) :
    v.enter ht Y ((v.SH t).map f x) = f (v.enter ht X x) :=
  DFunLike.congr_fun (v.enter_natural ht f) x

theorem enter_injective (ht : t ≤ 0) (h : TF X) : Injective (v.enter ht X) :=
  (v.enterHom ht (.mkObj A X h)).injective_iff.mp injective_id

/-! ## Reduction -/

private theorem seq (t : ℝ) (h : TF X) :
    (v.enter (neg_nonpos.mpr (le_max_right t 0)) X).Short (v.proj t X) :=
  ⟨v.enter_injective _ h, (v.ker_proj t X).symm, v.proj_surjective t X⟩

theorem enter_short (ht : 0 ≤ t) (h : TF X) :
    (v.enter (neg_nonpos.mpr ht) X).Short (v.proj t X) :=
  ⟨v.enter_injective _ h, ((v.ker_proj t X).trans (v.ideal_eq ht X)).symm, v.proj_surjective t X⟩

theorem vol_R (t : ℝ) (B : A.Bundle) : (v.R t B).vol = 0 := by
  have e := (v.seq t B.free).vol.symm
  rw [vol_SH] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem Killed.vol {v : A.BarePlace} (h : v.Killed t X) : X.vol = 0 := by
  obtain ⟨B,f,hf⟩ := h.exists_cover
  exact le_antisymm ((Hom.rk_of_surjective hf).symm.trans_le
    (f.rk_le_src.trans_eq (v.vol_R t B))) X.vol_nonneg

theorem IsLocal.vol {v : A.BarePlace} (h : v.IsLocal X) : X.vol = 0 := by
  obtain ⟨_, ht⟩ := h
  exact ht.vol

@[simp] theorem vol_red (t : ℝ) (X : A.C.Obj) : ((v.red t).obj X).vol = 0 :=
  (v.killed_red t X).vol

@[simp] theorem len_red {t : ℝ} (U : ((v.red t).obj X).Cut) : len U = 0 :=
  le_antisymm (U.len_le_vol.trans_eq (v.vol_red t X)) U.len_nonneg

theorem len_R {t : ℝ} (U : (v.R t B).Cut) : len U = 0 := v.len_red U

@[simp] theorem len_ideal (t : ℝ) (X : A.C.Obj) : len (v.ideal t X) = X.vol := by
  rw [← ker_proj, Hom.len_ker_eq_sub, Hom.rk_of_surjective (v.proj_surjective _ _),
    vol_red, sub_zero]

theorem degree_red (t : ℝ) (h : TF X) :
    A.degree ((v.red t).obj X) = v.n * (max t 0) * X.vol := by
  have e := A.degree_short (v.seq t h)
  rw [v.degree_SH, mul_neg, neg_mul, add_assoc] at e
  exact (neg_add_eq_zero.mp (add_left_cancel (e.trans (add_zero _).symm))).symm

@[simp] theorem degree_R (t : ℝ) (B : A.Bundle) :
    A.degree (v.R t B) = v.n * (max t 0) * B.rank :=
  (v.degree_red t B.free).trans (congrArg _ B.vol_obj)

theorem dlen_ideal (t : ℝ) (h : TF X) :
    A.dlen (v.ideal t X) = A.degree X - v.n * (max t 0) * X.vol := by
  rw [ideal, A.dlen_range (v.enter_injective _ h), v.degree_SH, mul_neg, neg_mul,
    sub_eq_add_neg]

theorem Killed.subsingleton {v : A.BarePlace} (h : v.Killed t X) (ht : t ≤ 0) : Subsingleton X := by
  obtain ⟨B,f,hf⟩ := h.exists_cover
  have : Subsingleton (v.R t B) :=
    (A.degree_zero_iff (v.vol_R t B)).mp (by rw [degree_R, max_eq_right ht, mul_zero, zero_mul])
  exact hf.subsingleton

theorem subsingleton_red (ht : t ≤ 0) (X : A.C.Obj) : Subsingleton ((v.red t).obj X) :=
  (v.killed_red t X).subsingleton ht

theorem ideal_top (ht : t ≤ 0) (X : A.C.Obj) : v.ideal t X = ⊤ := by
  rw [← ker_proj]
  exact top_unique fun _ _ => (v.subsingleton_red ht X).elim _ _

@[simp] theorem ideal_zero (X : A.C.Obj) : v.ideal 0 X = ⊤ :=
  v.ideal_top le_rfl X

theorem enter_zero_bijective (X : A.C.Obj) : Bijective (v.enter (le_refl 0) X) := by
  have hr := v.ideal_zero X
  rw [v.ideal_eq (le_refl 0)] at hr
  have he : Surjective (v.enter (le_refl 0) X) := by
    have aux {s} (hs : s ≤ 0) (h : (v.enter hs X).range = ⊤) (e : s = 0) :
        Surjective (v.enter (le_refl 0) X) := by subst s; exact Hom.range_eq_top.mp h
    exact aux _ hr (neg_zero)
  exact ⟨A.injective_of_degree he (v.vol_SH 0 X) (by simp [v.degree_SH]), he⟩

theorem comap_ideal (t : ℝ) {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : f.LExact g) (hZ : TF Z) :
    f.comap (v.ideal t Y) = v.ideal t X := by
  refine le_antisymm ?_ ((f.gc _ _).mp (v.map_ideal_le t f))
  let s := -(max t 0)
  have hs : s ≤ 0 := neg_nonpos.mpr (le_max_right ..)
  intro x hx
  obtain ⟨y, hy⟩ := Hom.mem_range.mp (show f x ∈ (v.enter hs Y).range from hx)
  have hy' : (v.SH s).map g y = 0 := by
    apply v.enter_injective hs hZ
    rw [enter_natural_apply, hy, h.exact.apply_eq_zero, map_zero]
  obtain ⟨w, rfl⟩ := ((v.SH s).map_lexact h).exact.exists_eq hy'
  rw [enter_natural_apply] at hy
  exact Hom.mem_range.mpr ⟨w, h.injective hy⟩

theorem red_injective (t : ℝ) {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : f.LExact g) (hZ : TF Z) : Injective ((v.red t).map f) := by
  apply Hom.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨x,rfl⟩ := v.proj_surjective t _ x
  rw [Hom.mem_ker, red_map_proj, proj_eq_zero] at hx
  rw [Cut.mem_bot, proj_eq_zero, ← v.comap_ideal t h hZ]
  exact hx

theorem red_short (t : ℝ) {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : f.Short g) (hZ : TF Z) :
    ((v.red t).map f).Short ((v.red t).map g) :=
  ⟨v.red_injective t h.lexact hZ, (v.red t).map_rexact h.rexact⟩

theorem red_injective_of_strict (t : ℝ) {f : B ⟶ᵦ D}
    (h : f.IsStrict) (hf : Injective f.obj) :
    Injective ((v.red t).map f.obj) :=
  v.red_injective t ⟨hf, f.obj.rexact_range.exact⟩ h

/-! ## Specialization of rational cuts: basic -/

theorem sp_eq (t : ℝ) (B : A.Bundle) (U : B.Cut) :
    v.sp t B U = (v.proj t B.obj).map (B.sat U) :=
  v.red_cut t _

theorem dlen_sp (t : ℝ) {U : B.Cut} (h : B.Good U) :
    A.dlen (v.sp t B U) = v.n * (max t 0) * len U := by
  rw [sp, AddFun.cut, A.dlen_range (v.red_injective t (B.sat U).short.lexact
      (B.free_sat_quot h)), v.degree_red t (B.free.sub _), Cut.vol_sub,
    ← B.len_generic (B.sat U), B.generic_sat h]

theorem shorter_sp (h : s ≤ t) (B : A.Bundle) (U : B.Cut) :
    (v.shorter h B.obj).map (v.sp t B U) = v.sp s B U := by
  rw [sp_eq, sp_eq, ← Hom.comp_map, shorter_comp_proj]

end OAI.NumberTheory.BSD.AC.BarePlace
