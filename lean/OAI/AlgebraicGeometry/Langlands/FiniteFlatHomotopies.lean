module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.DegreeBase
public import OAI.AlgebraicGeometry.Langlands.TateAlg.TateMap

public import OAI.AlgebraicGeometry.Langlands.Polybox
import OAI.AlgebraicGeometry.Langlands.RegularDisk
import OAI.AlgebraicGeometry.Langlands.Polybox.LaurentApprox
import OAI.AlgebraicGeometry.Langlands.PerturbationOfAffinoidGenerators
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness

/-!
# Degree constant along finite flat homotopies
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg IsScalarTower

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {σ : Type} [Finite σ]

lemma ext_tate {f g : TateAlg σ A →ₐ[K] B}
    (he : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hx : ∀ i, f (X i) = g (X i)) : f = g :=
  algHom_ext (continuous _) (continuous _) he hx

lemma tate_isPushout (σ : Type) [Finite σ] (f : A →ₐ[K] B) :
    IsPushout f (toAlgHom K A _) (toAlgHom K B _) (map σ f (continuous _)) := by
  apply pushout_of_lifts (by ext; simp)
  intro T _ _ _ _ _ u v he
  let w := aeval u (fun i : σ => v (X i)) (bound u) (fun i => power_map (powerBounded_X i) v)
  have wb : w.comp (toAlgHom K B _) = u := by ext; simp [w]
  refine ⟨w,⟨wb,ext_tate ?_ (by simp [w])⟩, ?_⟩
  · simpa [w] using DFunLike.congr_fun he
  rintro t ⟨tu,tv⟩
  refine ext_tate (DFunLike.congr_fun (tu.trans wb.symm)) (fun i => ?_)
  simpa [w] using DFunLike.congr_fun tv (X i)

section

variable (x : σ → K) (hx : ∀ i, ‖x i‖ ≤ 1)

variable (B) in
@[expose] noncomputable def substT (x : σ → K) (hx : ∀ i, ‖x i‖ ≤ 1) :
    TateAlg σ B →ₐ[K] B :=
  aeval (.id K B) (fun i => algebraMap K _ (x i)) (bound _)
    (fun i => power_map (.of_norm_le_one (hx i)) (Algebra.ofId K B))

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma substT_X (i) : substT B x hx (X i) = algebraMap K _ (x i) := by simp [substT]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma substT_base (b) : substT B x hx (algebraMap B _ b) = b := by simp [substT]

lemma specializing_isPushout (F : TateAlg σ A →ₐ[K] TateAlg σ B)
    (hf : ∀ i, F (X i) = X i) (g : A →ₐ[K] B)
    (he : ∀ a, substT B x hx (F (algebraMap A _ a)) = g a) :
    IsPushout F (substT A x hx) (substT B x hx) g := by
  apply pushout_of_lifts (ext_tate (by simpa) (by simp [hf]))
  intro T _ _ _ _ _ u v hv
  let w := u.comp (toAlgHom K B _)
  have wu : w.comp (substT B x hx) = u := ext_tate (by simp [w]) (fun i => by
    simpa [hf] using DFunLike.congr_fun hv.symm (X i))
  refine ⟨w,⟨wu,?_⟩,?_⟩
  · ext a
    rw [AlgHom.comp_apply,←he,←AlgHom.comp_apply,wu]
    simpa using DFunLike.congr_fun hv (algebraMap A _ a)
  · rintro t ⟨tu,-⟩
    ext b
    simpa [w] using DFunLike.congr_fun tu (algebraMap B _ b)

end

lemma generates_tate {τ : Type} [Finite τ] {x : τ → A}
    (h : Generates (Algebra.ofId K A) x) :
    Generates (Algebra.ofId K (TateAlg σ A))
      (Sum.elim (fun i => algebraMap A _ (x i)) X) := by
  have ht : Generates (toAlgHom K A (TateAlg σ A)) X :=
    ⟨.id _ _, Function.surjective_id,fun _ => rfl,fun _ => rfl⟩
  convert ht.comp h using 1
  · ext
  · rfl

lemma Degree.homotopy [IsDomain A] {f : A →ₐ[K] B} {n} (h : Degree f n) (g : A →ₐ[K] B)
    (hflat : ∀ F : TateAlg Unit A →ₐ[K] TateAlg Unit B, F.Finite → F.Flat)
    {σ : Type} [Finite σ] {x : σ → A} (hg : Generates (Algebra.ofId K A) x)
    (G : A →ₐ[K] TateAlg Unit B)
    (hc : ∀ (z : Berk (TateAlg Unit B)) i, z (algebraMap B _ (f (x i)) - G (x i)) < 1)
    (h₀ : (substT B (fun _ => 0) (by simp)).comp G = f)
    (h₁ : (substT B (fun _ => 1) (by simp)).comp G = g) :
    Degree g n := by
  let F := aeval G X (bound G) powerBounded_X
  have hf : F.Finite := by
    refine finite_of_close (generates_tate hg) _ _ (h.base_change (tate_isPushout Unit f)).finite ?_
    rintro z (i|i)
    · simpa [F] using hc z i
    · simp [F]
  obtain ⟨m,hm⟩ := Degree.exists_of_domain hf (hflat F hf)
  have spec (x : Unit → K) (hx : ∀ i, ‖x i‖ ≤ 1) : Degree ((substT B x hx).comp G) m :=
    hm.base_change (specializing_isPushout x hx F (by simp [F]) _ (by simp [F]))
  have e := h.unique (h₀ ▸ spec (fun _ => 0) (by simp))
  rw [e,←h₁]
  apply spec


private noncomputable def interp (a b : B) : TateAlg Unit B :=
  algebraMap B _ a - X () * algebraMap B _ (a-b)

omit [CompleteSpace B] in
private lemma interp_close {a b : B} (z : Berk (TateAlg Unit B)) :
    z (algebraMap B _ a - interp a b) ≤ z (algebraMap B _ (a-b)) := by
  rw [interp,sub_sub_cancel,map_mul]
  exact mul_le_of_le_one_left (apply_nonneg _ _) ((powerBounded_X ()).le z)

lemma Degree.perturb_disk_of_flat {f : TateAlg σ K →ₐ[K] B} {n} (h : Degree f n)
    (hflat : ∀ F : TateAlg Unit (TateAlg σ K) →ₐ[K] TateAlg Unit B, F.Finite → F.Flat)
    (g : TateAlg σ K →ₐ[K] B)
    (hc : ∀ (z : Berk B) i, z (f (X i) - g (X i)) < 1) : Degree g n := by
  let y i := interp (f (X i)) (g (X i))
  let j := toAlgHom K B (TateAlg Unit B)
  have h' (z : Berk (TateAlg Unit B)) i : z (j (f (X i)) - y i) < 1 :=
    (interp_close z).trans_lt (hc (Berk.map j z) i)
  have hy (i) : PowerBounded (y i) := by
    rw [powerBounded_iff K]
    intro z
    simpa using (z.sub_le K _ _).trans (max_le
      ((power_map (power_map (powerBounded_X i) f) j).le z) (h' z i).le)
  refine h.homotopy g hflat (generates_X K σ) (eval K y hy) ?_ ?_ ?_
  · simpa [j] using h'
  · exact ext_tate (by simp) (fun i => by simp only [AlgHom.comp_apply,eval_X,y,interp,map_sub,
      map_mul, substT_X, map_zero,zero_mul,sub_zero,substT_base])
  · exact ext_tate (by simp) (fun i => by simp only [AlgHom.comp_apply,eval_X,y,interp,map_sub,
      map_mul, substT_X, map_one, one_mul,substT_base,sub_sub_cancel])

variable (P : Polybox K σ)

@[expose] def _root_.OAI.AlgebraicGeometry.Langlands.Polybox.Close (x y : σ → B) : Prop :=
  ∀ (z : Berk B) (i), z (x i - y i) < ‖P.upper i‖ ∧
    (P.lower i ≠ 0 → z (x i - y i) < z (x i))

variable {P}

omit [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B] [Finite σ] in
lemma _root_.OAI.AlgebraicGeometry.Langlands.Polybox.Close.fits {x y : σ → B}
    (h : P.Close x y) (hx : P.Fits x) : P.Fits y := by
  intro z i
  obtain ⟨hu,hl⟩ := h z i
  refine ⟨?_, by simpa using (z.sub_le K ..).trans (max_le (hx z i).2 hu.le)⟩
  by_cases he : P.lower i = 0
  · simp [he]
  have : z (x i) ≤ max (z (x i-y i)) (z (y i)) := by
    simpa using z.isNonarchimedean K (x i-y i) (y i)
  exact (hx z i).1.trans ((le_max_iff.mp this).resolve_left (hl he).not_ge)

private lemma gen_close (f g : P.A →ₐ[K] B)
    (hc : P.Close (fun i => f (P.X i)) (fun i => g (P.X i))) (z : Berk B) :
    ∀ i, z (f (Sum.elim P.outer P.inner i) - g (Sum.elim P.outer P.inner i)) < 1 := by
  rintro (i|i)
  · simp only [Sum.elim_inl, Polybox.outer, map_smul]
    rw [← smul_sub,Algebra.smul_def,map_mul,Berk.apply_algebraMap,norm_inv]
    exact (inv_mul_lt_one₀ (P.pos i)).mpr (hc z i).1
  · simp only [Sum.elim_inr]
    apply lt_of_mul_lt_mul_right _ (apply_nonneg z (f (P.X i)))
    have e : (f (P.inner i) - g (P.inner i)) * f (P.X i) =
        -(g (P.inner i) * (f (P.X i) - g (P.X i))) := by
      rw [sub_mul,mul_sub,neg_sub,←map_mul,←map_mul (f := g), P.inner_mul_X]
      simp
    rw [← map_mul, e, map_neg_eq_map, map_mul,one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (apply_nonneg _ _)
      ((power_map (P.generates.power (.inr i)) g).le z)) ((hc z i).2 i.prop)

lemma finite_perturb_box (f g : P.A →ₐ[K] B) (hf : f.Finite)
    (hc : P.Close (fun i => f (P.X i)) (fun i => g (P.X i))) : g.Finite :=
  finite_of_close P.generates f g hf (gen_close f g hc)

lemma Degree.perturb_box_of_flat [IsAlgClosed K] {f : P.A →ₐ[K] B} {n} (h : Degree f n)
    (hflat : ∀ F : TateAlg Unit P.A →ₐ[K] TateAlg Unit B, F.Finite → F.Flat)
    (g : P.A →ₐ[K] B)
    (hc : P.Close (fun i => f (P.X i)) (fun i => g (P.X i))) : Degree g n := by
  have := P.isDomain
  let y i := interp (f (P.X i)) (g (P.X i))
  let j := toAlgHom K B (TateAlg Unit B)
  have hc' : P.Close (fun i => j (f (P.X i))) y := fun z i =>
    ⟨(interp_close z).trans_lt (hc (Berk.map j z) i).1, fun hi =>
      (interp_close z).trans_lt ((hc (Berk.map j z) i).2 hi)⟩
  obtain ⟨G,hG⟩ := P.exists_hom (hc'.fits (P.fits_map (j.comp f)))
  refine h.homotopy g hflat P.generates G (gen_close (j.comp f) G (by simpa [hG])) ?_ ?_
  · exact P.hom_ext (fun i => by simp [hG,y,interp])
  · exact P.hom_ext (fun i => by simp [hG,y,interp])

end OAI.AlgebraicGeometry.Langlands.Affinoid
