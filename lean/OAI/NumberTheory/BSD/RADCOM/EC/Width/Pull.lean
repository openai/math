module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename

/-!
# Width pull of sections

The pull arithmetic follows directly from rigidified pull for
general lines and the Pic formulas. We use `ProperConnected` in
places for coherences. Finally, pull of a section at width W along
B depends only on W B. The proof uses a product family rather than
diagonalization, so works even over a base.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

variable {ι κ μ : Type}

theorem width_nsmul_pull (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    (n • W).pull B = n • W.pull B :=
  map_nsmul (HMat.pullL B) n W

theorem width_pull_nsmul (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    W.pull (n • B) = (n ^ 2) • W.pull B := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ (n ^ 2)]
  apply HMat.ext
  simp [pow_two, mul_smul]

namespace Curve

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {A' : Type} [CommRing A'] [E.Smooth A']
  {c : ι → Color} {d : κ → Color} {e : μ → Color}
  {W V : HMat ι} {g : Prop} {B : QMat ι κ} {C : QMat κ μ}

section

variable (c d)

@[simp] theorem widthPullN_one (W : HMat ι) (s : (E.powX A c).Fn) :
    E.widthPullN I c W 1 s = s := by simp [widthPullN]

@[simp] theorem widthPullN_zero_width (n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPullN I c 0 n s = (n • 𝟙 (E.powX A c)).comap s := by simp [widthPullN]

@[simp] theorem widthPull_zero_width (B : QMat ι κ) (s : (E.powX A c).Fn) :
    E.widthPull I c d 0 B s = (E.lin I c d B).comap s := by simp [widthPull]

@[simp] theorem widthPull_one [Finite ι] (W : HMat ι) (s : (E.powX A c).Fn) :
    E.widthPull I c c W 1 s = s := by simp [widthPull]

theorem widthPull_diagId (W : HMat ι) (t : Finset ι) (s : (E.powX A c).Fn) :
    E.widthPull I c c W (QMat.diagId t) s =
      (E.lin I c c (QMat.diagId t)).comap s := by
  rw [widthPull, ← E.pull_width_diagId I c W t, Line.cpull_pull]

end

theorem widthPull_indep (J : OptI A) (h : W.Integral False c) (hb : B.Integral False c d) :
    E.widthPull I c d W B = E.widthPull J c d W B := by
  unfold widthPull
  rw [E.width_indep I J h, E.lin_indep I J hb, E.width_indep I J (h.pull hb)]

theorem widthPullN_indep (J : OptI A) (h : W.Integral False c) (n : ℕ) :
    E.widthPullN I c W n = E.widthPullN J c W n := by
  unfold widthPullN
  rw [E.width_indep I J h, E.width_indep I J (h.nsmul _)]

variable [CubeLaw]

theorem widthPull_mem (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    {s} (hs : s ∈ (E.width I c W).sects) :
    E.widthPull I c d W B s ∈ (E.width I d (W.pull B)).sects :=
  (E.ready_lin I h hb).cpull_mem hs

theorem widthPullN_mem (h : W.Standard g c)
    {s} (hs : s ∈ (E.width I c W).sects) (n : ℕ) :
    E.widthPullN I c W n s ∈ (E.width I c ((n ^ 2) • W)).sects :=
  (E.ready_width_nsmul I h n).cpull_mem hs

theorem widthPull_mul [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (k : V.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (s t : (E.powX A c).Fn) :
    E.widthPull I c d (W+V) B (s*t) =
      E.widthPull I c d W B s * E.widthPull I c d V B t := by
  rw [widthPull, E.width_add I k.standard, HMat.add_pull,
      E.width_add I (k.pull hb).standard]
  exact (E.ready_lin I h hb).cpull_mul (E.ready_lin I k hb) s t

theorem widthPullN_mul [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (k : V.Standard g c)
    (n : ℕ) (s t : (E.powX A c).Fn) :
    E.widthPullN I c (W+V) n (s*t) =
      E.widthPullN I c W n s * E.widthPullN I c V n t := by
  rw [widthPullN, E.width_add I k, smul_add, E.width_add I (k.nsmul _)]
  exact (E.ready_width_nsmul I h n).cpull_mul (E.ready_width_nsmul I k n) s t

theorem widthPull_pow [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (s : (E.powX A c).Fn) (k : ℕ) :
    E.widthPull I c d (k • W) B (s ^ k) = E.widthPull I c d W B s ^ k := by
  rw [widthPull, E.width_nsmul I h.standard, width_nsmul_pull,
      E.width_nsmul I (h.pull hb).standard]
  exact (E.ready_lin I h hb).cpull_pow s k

theorem widthPullN_pow [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (n : ℕ) (s : (E.powX A c).Fn) (k : ℕ) :
    E.widthPullN I c (k • W) n (s ^ k) = E.widthPullN I c W n s ^ k := by
  rw [widthPullN, E.width_nsmul I h, smul_comm, E.width_nsmul I (h.nsmul _)]
  exact (E.ready_width_nsmul I h n).cpull_pow s k

theorem extend_widthPull [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (φ : A →+* A') (s : (E.powX A c).Fn) :
    (E.powX A d).extend φ (E.widthPull I c d W B s) =
      E.widthPull (I.map φ) c d W B ((E.powX A c).extend φ s) := by
  rw [widthPull, (E.ready_lin I h hb).extend_cpull, base_width, base_width, base_lin]
  rfl

theorem extend_widthPullN [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (n : ℕ) (φ : A →+* A') (s : (E.powX A c).Fn) :
    (E.powX A c).extend φ (E.widthPullN I c W n s) =
      E.widthPullN (I.map φ) c W n ((E.powX A c).extend φ s) := by
  rw [widthPullN, (E.ready_width_nsmul I h n).extend_cpull, base_width, base_width, Hom.base_nsmul]
  rfl

theorem widthPull_widthPull [(E.powX A e).ProperConnected]
    (h : W.Doubled I.isSome c)
    (hb : B.Integral I.isSome c d) (hc : C.Integral I.isSome d e)
    (s : (E.powX A c).Fn) :
    E.widthPull I d e (W.pull B) C (E.widthPull I c d W B s) =
      E.widthPull I c e W (B*C) s := by
  unfold widthPull
  rw [(E.ready_lin I h hb).cpull_cpull (E.ready_lin I (h.pull hb) hc)
        (E.lin_additive ..).zero_comp,
      E.lin_mul I hb hc, HMat.pull_mul]

theorem widthPullN_widthPull [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPullN I d (W.pull B) n (E.widthPull I c d W B s) =
      E.widthPull I c d W (n • B) s := by
  unfold widthPull widthPullN
  rw [(E.ready_lin I h hb).cpull_cpull (E.ready_width_nsmul I (h.pull hb).standard n)
        (by simp), width_pull_nsmul, (E.lin_additive ..).nsmul_comp,
      Category.id_comp, E.lin_nsmul I hb]

theorem widthPull_widthPullN' [(E.powX A d).ProperConnected]
    (h : W.Standard g c) (hb : B.Integral I.isSome c d)
    (n : ℕ) (hn : ((n ^ 2) • W).Doubled I.isSome c) (s : (E.powX A c).Fn) :
    E.widthPull I c d ((n ^ 2) • W) B (E.widthPullN I c W n s) =
      E.widthPull I c d W (n • B) s := by
  unfold widthPull widthPullN
  rw [(E.ready_width_nsmul I h n).cpull_cpull (E.ready_lin I hn hb)
        (E.lin_additive ..).zero_comp, width_pull_nsmul, width_nsmul_pull,
      Hom.comp_nsmul, Category.comp_id, E.lin_nsmul I hb]

theorem widthPull_widthPullN [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPull I c d ((n ^ 2) • W) B (E.widthPullN I c W n s) =
      E.widthPull I c d W (n • B) s :=
  E.widthPull_widthPullN' I h.standard hb n (h.nsmul _) s

theorem widthPullN_widthPullN [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (m n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPullN I c ((m ^ 2) • W) n (E.widthPullN I c W m s) =
      E.widthPullN I c W (m*n) s := by
  unfold widthPullN
  rw [(E.ready_width_nsmul I h m).cpull_cpull
        (E.ready_width_nsmul I (h.nsmul _) n) (by simp),
      Hom.comp_nsmul, Category.comp_id, ← mul_smul, ← mul_smul,
      ← mul_pow, mul_comm n m]

end Curve

/-! ## Dependence on projected maps -/

variable {A : Type} [CommRing A]

namespace AG.Line

variable {X Y : Space A} [Space.Group Y] [Y.ProperConnected]
  {L : Line X} {M : Line Y}

private theorem family {F : Y.prod Y ⟶ X}
    (hf : (M.pull (Y.fst Y) - L.pull F).Ready 0)
    {s : X.Fn} (hs : s ∈ L.sects) :
    L.cpull (Hom.pair (𝟙 Y) 0 ≫ F) M 0 s =
      L.cpull (Hom.pair (𝟙 Y) (𝟙 Y) ≫ F) M 0 s := by
  let π := Y.fst Y
  let t := L.cpull F (M.pull π) 0 s
  have ht : t ∈ (M.pull π).sects := hf.cpull_mem hs
  have he (f : Y ⟶ Y) (hz : f.Additive) :
      L.cpull (Hom.pair (𝟙 Y) f ≫ F) M 0 s = (Hom.pair (𝟙 Y) f).comap t := by
    let i := Hom.pair (𝟙 Y) f
    have hp : (M.pull π).pull i = M := rfl
    have hr : (M - (M.pull π).pull i).Ready 0 := by rw [hp, sub_self]; exact .zero
    exact (hf.cpull_cpull hr ((Hom.Additive.pair .id hz).zero_comp) s).symm.trans
      ((M.pull π).cpull_pull i 0 t)
  rw [he 0 .zero, he (𝟙 Y) .id]
  apply Fn.ext; intro R y
  exact fiber_const .fst (i := Hom.pair (𝟙 Y) 0) rfl ht
    (x := (y,0)) (y := (y,y)) rfl

/-- If line classes of pullbacks depend only on a projection, the
rigidified pullbacks of sections agree between additive maps agreeing
after projection. -/
theorem cpull_project [Space.Group X] {Z : Space A} [Space.Group Z]
    {p : X ⟶ Z} (hp : p.Additive)
    (hproj : ∀ a b : Y.prod Y ⟶ X, a ≫ p = b ≫ p → a.pic L.pic = b.pic L.pic)
    {u v : Y ⟶ X} (hu : u.Additive) (hv : v.Additive) (he : u ≫ p = v ≫ p)
    (hr : (M - L.pull u).Ready 0) {s : X.Fn} (hs : s ∈ L.sects) :
    L.cpull u M 0 s = L.cpull v M 0 s := by
  let π := Y.fst Y
  let σ := Y.snd Y
  let F := π ≫ u + σ ≫ (v-u)
  have hF : F.Additive :=
    .add ((Hom.Additive.fst).comp hu) ((Hom.Additive.snd).comp (hv.sub hu))
  have hf : (M.pull π - L.pull F).Ready 0 := by
    rw [ready_sub, ← pull_comp, ← pull_comp,
        hF.zero_comp, (show π.Additive from .fst).zero_comp, pic_pull, pic_pull]
    obtain ⟨hz, hc⟩ := ready_sub.mp hr
    rw [← pull_comp, hu.zero_comp] at hz
    refine ⟨hz, ?_⟩
    rw [← hc, pic_pull, ← comp_pic]
    apply hproj
    simp [F, hp.add_comp, hp.sub_comp, he]
  have h0 : Hom.pair (𝟙 Y) 0 ≫ F = u := by
    change u + (0 : Y ⟶ Y) ≫ (v-u) = _
    rw [(hv.sub hu).zero_comp, add_zero]
  have h1 : Hom.pair (𝟙 Y) (𝟙 Y) ≫ F = v := by
    change u + (v-u) = _
    rw [add_comm, sub_add_cancel]
  exact h0 ▸ h1 ▸ family hf hs

end AG.Line

theorem width_pull_congr {W : HMat ι} {B C : QMat ι κ}
    (h : W.mat * B = W.mat * C) : W.pull B = W.pull C := by
  apply HMat.ext
  have hd : B.adj * W.mat = C.adj * W.mat := by simpa using congrArg QMat.adj h
  rw [HMat.mat_pull, HMat.mat_pull, hd, QMat.mul_assoc, h, QMat.mul_assoc]

namespace Curve

variable [CubeLaw] (E : Curve) [E.Smooth A] (I : OptI A)
  {c : ι → Color} {d : κ → Color}
  {W : HMat ι} {B C : QMat ι κ}

private theorem project_pic (h : W.Integral I.isSome c)
    {Y : Space A} (x y : Y ⟶ E.powX A c)
    (he : x ≫ E.lin I c c W.mat = y ≫ E.lin I c c W.mat) :
    x.pic (E.width I c ((2:ℕ) • W)).pic = y.pic (E.width I c ((2:ℕ) • W)).pic := by
  have adj (u : Y ⟶ E.powX A c) :
      E.pairing c u (y ≫ E.lin I c c W.mat) =
        E.pairing c (u ≫ E.lin I c c W.mat) y := by
    rw [E.pairing_adjoint I h.mat]; simp
  rw [E.pic_width_twice I h, E.pic_width_twice I h, he, adj x, adj y, he]

theorem widthPull_congr [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c)
    (hb : B.Integral I.isSome c d) (hc : C.Integral I.isSome c d)
    {s} (hs : s ∈ (E.width I c W).sects)
    (he : W.mat * B = W.mat * C) :
    E.widthPull I c d W B s = E.widthPull I c d W C s := by
  let H := (2:ℝ)⁻¹ • W
  have hh : H.Integral I.isSome c := h.half
  have h2 : (2:ℕ) • H = W := by
    rw [two_smul, ← two_smul ℝ]
    exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) W
  unfold widthPull
  rw [← width_pull_congr he]
  refine Line.cpull_project (E.lin_additive I c c H.mat) ?_
    (E.lin_additive ..) (E.lin_additive ..) ?_ (E.ready_lin I h hb) hs
  · intro x y e
    simpa only [h2] using E.project_pic I hh x y e
  · have hh' : H.mat * B = H.mat * C := by simp [H, he]
    rw [← E.lin_mul I hh.mat hb, ← E.lin_mul I hh.mat hc, hh']

end Curve
end OAI.NumberTheory.BSD.RADCOM
