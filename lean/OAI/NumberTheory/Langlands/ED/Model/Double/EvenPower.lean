module

public import OAI.NumberTheory.Langlands.ED.Model.Double.DoubleCover

/-!
# Sections in even degree

Over the projective line we just have a rank-two algebra. We can therefore
compute sections using the coordinates in this algebra after choosing frames.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Model.Double

open _root_.CategoryTheory AG QC Line QuadraticAlgebra

variable {A B : CommAlgCat.{0} K0} {n : ℤ} {p : P A}

abbrev OnP (n : ℤ) := (H.pow n).sheaf.Sec
abbrev OnC (n : ℤ) := (L.pow n).sheaf.Sec

def pull (s : OnP n) : OnC n := s.pull π

def join (a : OnP n) (b : OnP (n-2)) : OnC n :=
  pull a + ((pull b).tensor ys).map (L.powAddIso' (n-2) 2 n (by omega)).hom

def eval (s : OnC n) (q : C A) (d : H.Frame (π.app q)) :=
  ((d.pull π).pow n).coeff (s.eval q)

lemma eval_ext {s t : OnC n}
    (h : ∀ {A} (q : C A) d, eval s q d = eval t q d) : s = t :=
  pow_sec_ext fun d => h _ ⟨d.coeffL⟩

lemma eval_add (s t : OnC n) (q : C A) (d) :
    eval (s+t) q d = eval s q d + eval t q d := by
  unfold eval
  erw [Sec.eval_add, Frame.coeff_add]

lemma eval_smul (s : OnC n) (q : C A) (d) (c : K0) :
    eval (c • s) q d = algebraMap K0 _ c * eval s q d := by
  unfold eval
  erw [Sec.eval_smul, Frame.coeff_smul]

lemma eval_join (a : OnP n) (b : OnP (n-2)) (q : C A) (d) :
    eval (join a b) q d =
      (d.pow n).coeff (a.eval (π.app q)) +
      (d.pow (n-2)).coeff (b.eval (π.app q)) * ycoeff q d := by
  rw [join, eval_add]
  unfold eval
  erw [Sec.eval_map, Frame.coeff_powAddIso'_hom, Sec.eval_tensor, Frame.coeff_mul]
  rfl

def package (n : ℤ) : OnP n × OnP (n-2) →ₗ[K0] OnC n where
  toFun t := join t.1 t.2
  map_add' := by
    intro s t
    apply eval_ext
    intro _ _ _
    rw [eval_add, eval_join, eval_join, eval_join]
    simp only [Prod.fst_add, Prod.snd_add, Sec.eval_add, Frame.coeff_add]
    ring
  map_smul' := by
    intro c s
    apply eval_ext
    intro _ _ _
    rw [eval_smul, eval_join, eval_join]
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Sec.eval_smul, Frame.coeff_smul]
    ring

variable (s : OnC n) (e : H.Frame p)

def extract : R e := eval s (univ e) (e.map (ι e) (hu e))

lemma extract_join (a : OnP n) (b : OnP (n-2)) :
    extract (join a b) e =
      ⟨(e.pow n).coeff (a.eval p), (e.pow (n-2)).coeff (b.eval p)⟩ := by
  rw [extract, eval_join, Frame.coeff_pow_eval_map, Frame.coeff_pow_eval_map,
    show ycoeff _ _ = _ from coord_u e]
  exact decomp ..

lemma injective_package (n) : Function.Injective (package n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' {A} {p : P A} (e : H.Frame p) :=
    (extract_join e a b).symm.trans ((congrArg (fun s => extract s e) h).trans
      (extract_join e c d))
  exact Prod.ext (pow_sec_ext fun e => congrArg re (h' e))
    (pow_sec_ext fun e => congrArg im (h' e))

lemma eval_map (q : C A) (d) (φ : A ⟶ B) :
    eval s (C.map φ q) (d.map φ (π.naturality φ q).symm) = φ (eval s q d) := by
  erw [eval, pull_map, Frame.coeff_pow_eval_map]
  rfl

lemma response (φ : A ⟶ B) (q : C B) (h : P.map φ p = π.app q) :
    eval s q (e.map φ h) =
      φ (extract s e).re + φ (extract s e).im * ycoord e φ q h := by
  obtain ⟨ψ, rfl, rfl⟩ := univ_lift e φ q h
  rw [← Frame.map_map _ _ _ (hu e) (π.naturality ψ _).symm,
    eval_map, ycoord_map _ _ _ (hu e), coord_u]
  let z := extract s e
  change ψ z = ψ (ι e z.re) + ψ (ι e z.im) * ψ ω
  erw [← map_mul, ← map_add, decomp]

lemma natural (φ : A ⟶ B) {p'} (h : P.map φ p = p') :
    extract s (e.map φ h) = ⟨φ (extract s e).re, φ (extract s e).im⟩ := by
  rw [extract, Frame.map_map, response]
  let d := e.map φ h
  rw [ycoord, ← Frame.map_map _ _ _ h (hu d), show ycoeff _ _ = _ from coord_u d]
  exact decomp ..

lemma map_scale (a : Aˣ) (φ : A ⟶ B) {p'} (h : P.map φ p = p') :
    (e.scale a).map φ h = (e.map φ h).scale (Units.map φ.hom.toMonoidHom a) := by
  apply Frame.ext
  rw [Frame.vec_map, Frame.vec_scale, H.sheaf.map_smul', Frame.vec_scale, Frame.vec_map]
  rfl

lemma eval_scale (q : C A) (d) (a : Aˣ) :
    eval s q (d.scale a) = ↑((a ^ n)⁻¹) * eval s q d :=
  Frame.coeff_pow_scale (d.pull π) _ _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma y_scale (q : C A) (d : H.Frame (π.app q)) (a : Aˣ) :
    ycoeff q d = ↑(a^2) * ycoeff q (d.scale a) := by
  rw [sq, ycoeff, ycoeff, Frame.mul_scale, Frame.coeff_scale]
  rw [← mul_assoc, Units.mul_inv, one_mul]

lemma scaled (a : Aˣ) :
    extract s (e.scale a) =
      ⟨↑((a ^ n)⁻¹) * (extract s e).re, ↑((a ^ (n-2))⁻¹) * (extract s e).im⟩ := by
  let d := e.scale a
  let φ := ι d
  let u := Units.map φ.hom.toMonoidHom
  have hy : ycoord e φ (univ d) (hu d) = φ (a ^ 2 : Aˣ) * ω := by
    rw [ycoord, y_scale _ _ (u a), ← map_scale,
      show ycoeff _ _ = _ from coord_u d, ← map_pow]
    rfl
  rw [extract, map_scale, eval_scale, response, hy, ← map_zpow, ← map_inv]

  apply Eq.trans _ (decomp ..)
  have hm : (a ^ (n-2))⁻¹ = a^2 * (a^n)⁻¹ := by rw [zpow_sub, mul_inv_rev, inv_inv]; rfl
  change φ (↑((a^n)⁻¹)) * (φ (extract s e).re + φ (extract s e).im * (φ _ * ω)) =
    φ _ + φ _ * ω
  rw [hm, Units.val_mul, map_mul, map_mul, map_mul]
  ring

lemma surjective_package (n) : Function.Surjective (package n) := by
  intro s
  obtain ⟨a, ha⟩ := H.exists_pow_sec n (fun e => (extract s e).re)
    (fun _ _ _ => congrArg re (natural ..)) (fun _ _ => congrArg re (scaled ..))
  obtain ⟨b, hb⟩ := H.exists_pow_sec (n-2) (fun e => (extract s e).im)
    (fun _ _ _ => congrArg im (natural ..)) (fun _ _ => congrArg im (scaled ..))
  refine ⟨⟨a, b⟩, eval_ext ?_⟩
  intro A q d
  change eval (join a b) _ _ = _
  rw [eval_join, ha, hb]
  have h := response s d (𝟙 _) q (P.map_id _)
  rw [ycoord, Frame.map_id] at h
  exact h.symm

def equiv (n : ℤ) : (OnP n × OnP (n-2)) ≃ₗ[K0] OnC n :=
  LinearEquiv.ofBijective (package n) ⟨injective_package n, surjective_package n⟩

end OAI.NumberTheory.Langlands.ED.Model.Double
