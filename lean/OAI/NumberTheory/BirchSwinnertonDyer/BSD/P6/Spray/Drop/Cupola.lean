module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Pennon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Reed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Terrace

/-!
# A punctured Laurent cusp
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter _root_.Topology Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

open CategoryTheory BSD.Common BSD.Plate Esis Polar Garden Esis.Y
open BSD.Modular hiding Cp
open GF UpperHalfPlane

variable (Φ : Sea p ≃+* ℂ) {D : ℕ} [Tall D]
local notation "Y[" D "]" => QP.space (vine D 0)

private lemma exists_cusp (M : Label D) :
    ∃ x : (Y[D]).pt ((algebraMap (Cp p) (Rift p)).comp (algebraMap ℚ (Cp p))),
      ∀ f : (Y[D]).Func, Mists Φ D (Shore.mer M (balcony D f)) ((Y[D]).eval x f) := by
  have h (f : (Y[D]).Func) : ∃ a, Mists Φ D (Shore.mer M (balcony D f)) a := by
    obtain ⟨A,rfl⟩ := Auto.GL2.gl.surjective M
    exact arch_zero Φ (Shore.weight _) A (Shore.hol _ _)
  choose a ha using h
  have k (f : (Y[D]).Func) : Mists Φ D (fun z => Shore.eval M z (balcony D f)) (a f) :=
    (ha f).cong fun z => (Shore.eval_coe ..).symm
  let r : (Y[D]).Func →+* Rift p := {
    toFun := a
    map_zero' := (k _).unique (.cong .zero (by simp))
    map_one' := (k _).unique (.cong .one (by simp))
    map_add' := fun f g => (k _).unique (((k f).add (k g)).cong (by simp))
    map_mul' := fun f g => (k _).unique (((k f).mul (k g)).cong (by simp)) }
  obtain ⟨x, hx⟩ := Sch.eval_surj
    (u := r) (f := (algebraMap (Cp p) (Rift p)).comp (algebraMap ℚ (Cp p)))
      (Subsingleton.elim ..)
  exact ⟨x, fun f => by rw [hx]; exact ha f⟩

public section

/-- Punctured cusp, as a point in the Laurent *ring* (before pouring into a field). -/
def cusp (M : Label D) :
    (Y[D]).pt ((algebraMap (Cp p) (Rift p)).comp (algebraMap ℚ (Cp p))) :=
  (exists_cusp Φ M).choose

private lemma spec_cusp (M : Label D) (f : (Y[D]).Func) :
    Mists Φ D (Shore.mer M (balcony D f)) ((Y[D]).eval (cusp Φ M) f) :=
  (exists_cusp Φ M).choose_spec f

lemma mists_cusp (r : ℚ →+* ℂ) (M : Label D) (f : (Y[D]).Func) :
    Mists Φ D (fun z => (Y[D]).eval (rootPt r M z) f) ((Y[D]).eval (cusp Φ M) f) :=
  (spec_cusp ..).cong fun z => by rw [← balcony_eval _ _ z.im_pos, Shore.eval_coe]

lemma roll_cusp {N : ℕ} (d : N ∣ D) {t : Sea p} (ht : t ^ N = Sea.S p)
    (g : Zephyr p) (M : Label D) (f : (Y[D]).Func) :
    g • Rift.pour (neat d) ht ((Y[D]).eval (cusp Φ M) f) =
      Rift.pour (neat d) ht ((Y[D]).eval (cusp Φ (M * finial Φ d ht g)) f) :=
  (edging_of_weight (Shore.weight _) (fun M => spec_cusp Φ M f)).roll d ht g M

lemma cusp_near (M : Label D) :
    ∀ᶠ h in 𝓝 (1 : Gp p), (Y[D]).map (MulSemiringAction.toRingHom _ _ h)
      (Subsingleton.elim ..) (cusp Φ M) = cusp Φ M := by
  filter_upwards [finial_near Φ D] with h hh
  obtain ⟨g,rfl⟩ := Zephyr.surjective h
  apply Sch.eval_injective
  ext f : 1
  rw [Sch.eval_map_apply]
  have := roll_cusp Φ (one_dvd D) (pow_one _) g M f
  rw [hh g rfl, mul_one, Rift.smul_pour _ _ g (pow_one _) g.smul_S] at this
  exact (AddMonoidHomClass.isometry_of_norm _ (Rift.norm_pour _ _)).injective this

lemma val_cusp (r : ℚ →+* ℂ) (M : Label D) (f : vine D 0 ⟶ QP.ga ℚ) :
    Mists Φ D (fun z => f.hom.app _ (rootPt r M z)) (f.hom.app (S:=Rift p) _ (cusp Φ M)) := by
  have h := mists_cusp Φ r M
    ((Y[D]).mkFunc (fun x => f.hom.app _ x) (fun i w x => f.hom.naturality i w x))
  simp only [Sch.eval_mkFunc] at h
  exact h

omit [Tall D] in
private lemma mer_zero {f : Mer} (h : Mists Φ D f 0) : f = 0 :=
  Mer.eq_of_high ((h.agree .zero).mono fun z e => e.trans (Mer.zero_apply z).symm)

lemma theta_cusp (r : ℚ →+* ℂ) (M : Label D) (j : vine D 0 ⟶ QP.ga ℚ)
    (hj : ∀ z : ℍ, (j.hom.app _ (rootPt r M z) : ℂ) = F.j.mer z) :
    Mists Φ D (Mer.theta F.j.mer) ((D : Cp p)⁻¹ • Rift.theta (j.hom.app (S:=Rift p) _ (cusp Φ M))) ∧
      Rift.theta (j.hom.app (S:=Rift p) _ (cusp Φ M)) ≠ 0 := by
  have a : Mists Φ D F.j.mer _ := (val_cusp Φ r M j).cong hj
  exact ⟨a.theta, fun h => F.theta_j_ne (mer_zero (D:=D) Φ <| by simpa [h] using a.theta)⟩

private lemma spec_sum {ι : Type} (s : Finset ι) {f : ι → Mer} {z} {v : ι → ℂ}
    (h : ∀ i, (f i).Spec z (v i)) : (∑ i ∈ s, f i).Spec z (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact Mer.Spec.zero
  | insert i s ni ih => simpa only [Finset.sum_insert ni] using (h i).add ih

lemma cusp_separates (I : Type) [Fintype I] (f : I → (Y[D]).Func) (c : I → Cp p)
    (h : ∀ M, ∑ i, algebraMap (Cp p) (Rift p) (c i) * (Y[D]).eval (cusp Φ M) (f i) = 0)
    (y : (Y[D]).pt (algebraMap ℚ (Cp p))) :
    ∑ i, c i * (Y[D]).eval y (f i) = 0 := by
  let r := (thru Φ).comp (algebraMap ℚ (Cp p))
  obtain ⟨M,z,hz,e⟩ := onto_rootPt r ((Y[D]).map (thru Φ) rfl y)
  let u := ∑ i, algebraMap ℂ Mer (thru Φ (c i)) * Shore.mer M (balcony D (f i))
  have value (w : ℍ) : u w = ∑ i, thru Φ (c i) * (Y[D]).eval (rootPt r M w) (f i) := by
    refine (spec_sum Finset.univ fun i => (Mer.Spec.scalar _).mul ?_).eq
    rw [← balcony_eval _ _ w.im_pos, Shore.eval_coe]
    exact (Shore.hol ..).spec
  have uz : u = 0 := by
    apply mer_zero (D:=D) Φ
    rw [← h M]
    exact (Mists.sum _ (fun i _ => (Mists.C (c i)).mul (mists_cusp Φ r M (f i)))).cong
      (fun w => (value w).symm)
  apply (thru Φ).injective
  simpa only [map_sum, map_zero, map_mul, uz, Mer.zero_apply, UpperHalfPlane.coe_mk,
    e, Sch.eval_map_apply] using (value ⟨z,hz⟩).symm

/-! ### Specializing the Laurent point into a chosen branch of root -/

open Vista

variable {N : ℕ} (d : N ∣ D) {t : Sea p} (ht : t ^ N = Sea.S p)

/-- The cusp poured into the Nth root, at level D. -/
@[expose] def poured (M : Label D) : qq.pt (vine D 0) :=
  (Y[D]).map (Φ.toRingHom.comp (Rift.pour (neat d) ht).toRingHom)
    (Subsingleton.elim ..) (cusp Φ M)

lemma whirl_poured (g : Zephyr p) (M : Label D) :
    (whirl Φ g).on _ (poured Φ d ht M) = poured Φ d ht (M * finial Φ d ht g) := by
  apply Sch.eval_injective
  ext f : 1
  unfold Turn.«on» poured
  rw [Sch.eval_map_apply, Sch.eval_map_apply, Sch.eval_map_apply]
  change (whirl Φ g).ring (Φ _) = Φ _
  rw [whirl_apply]
  exact congrArg Φ (roll_cusp Φ d ht g M f)

private lemma root_eval (x) :
    (Y[D]).eval x (phaseRoot D) = root D (phase qq.emb x).val := by
  rw [eval_phaseRoot]
  simp [root,qp,Function.Periodic.qParam]

private lemma cusp_phase (M : Label D) :
    (Y[D]).eval (cusp Φ M) (phaseRoot D) =
      algebraMap _ _ (zeta Φ (Matrix.GeneralLinearGroup.det M).val) :=
  (mists_cusp Φ qq.emb M _).unique <| (Mists.C _).cong fun z => by
    rw [thru_zeta, root_eval, phase_rootPt _ _ z.im_pos]

lemma phase_poured (M : Label D) :
    phase qq.emb (poured Φ d ht M) = Matrix.GeneralLinearGroup.det M := by
  apply Units.ext
  apply root_injective D
  rw [← root_eval, poured, Sch.eval_map_apply, cusp_phase]
  change Φ (Rift.pour (neat d) ht _) = _
  rw [AlgHom.commutes]
  exact thru_zeta ..

lemma poured_one (M : Label D) :
    poured Φ (one_dvd D) (pow_one _) M =
      (Y[D]).map (Φ.toRingHom.comp (algebraMap (Rift p) (Sea p)))
        (Subsingleton.elim ..) (cusp Φ M) := by
  apply Sch.eval_injective
  ext f : 1
  rw [poured, Sch.eval_map_apply, Sch.eval_map_apply]
  change Φ (Rift.pour (neat (one_dvd D)) (pow_one _) _) = Φ _
  rw [← Rift.pour_pull (neat (one_dvd D)) (pow_one _), Rift.pull_one]

variable {D₀ : ℕ} [Tall D₀] (d₀ : D₀ ∣ D)

private lemma poured_inj {M M' : Label D} (h : redLabel d₀ M = redLabel d₀ M')
    (e : poured Φ d ht M = poured Φ d ht M') :
    M = M' := by
  let z : ℍ := UpperHalfPlane.I
  apply down_root_inj d₀ qq.emb h z.im_pos
  apply Sch.eval_injective
  ext f : 1
  rw [← balcony_eval _ _ z.im_pos, ← balcony_eval _ _ z.im_pos,
    Shore.eval_coe, Shore.eval_coe]
  have c := congrArg (fun x => (Y[D]).eval x f) e
  rw [poured, Sch.eval_map_apply, poured, Sch.eval_map_apply] at c
  have eq := (AddMonoidHomClass.isometry_of_norm _ (Rift.norm_pour _ _)).injective (Φ.injective c)
  rw [(spec_cusp Φ M f).hasQ.ext (by rw [eq]; exact (spec_cusp Φ M' f).hasQ)]

lemma down_poured {N₀ k : ℕ} (d' : N₀ ∣ D₀) {t' : Sea p} (ht' : t' ^ N₀ = Sea.S p)
    (hn : N = k * N₀) (hd : D = k * D₀) (hh : t ^ k = t') (M : Label D) :
    qq.map (down d₀ 0) (poured Φ d ht M) = poured Φ d' ht' (redLabel d₀ M) := by
  have hk : 0 < k := neat (show k ∣ D from ⟨_,hd⟩)
  apply Sch.eval_injective
  ext f : 1
  change (Y[D₀]).eval ((down d₀ 0).hom.app _ _) _ = _
  rw [← Sch.eval_pullFun, poured, Sch.eval_map_apply, poured, Sch.eval_map_apply]
  change Φ (Rift.pour (neat d) ht _) = Φ (Rift.pour (neat d') ht' _)
  rw [← Rift.pour_comp (neat d) ht _ hk hn ht' hh]
  exact congrArg _ (congrArg _ <| (mists_cusp Φ qq.emb M _).unique <|
    ((mists_cusp Φ qq.emb (redLabel d₀ M) f).pull hk hd).cong fun z => by
      rw [Sch.eval_pullFun, down_rootPt _ _ _ z.im_pos])

lemma labels_poured (hd : D = N * D₀) (M₀ : Label D₀) :
    Vet.Labels qq (down d₀ 0)
      ((Y[D₀]).map (Φ.toRingHom.comp (algebraMap (Rift p) (Sea p)))
        (Subsingleton.elim ..) (cusp Φ M₀))
      (fun M : {M // redLabel d₀ M = M₀} => poured Φ d ht M.val) := by
  rw [← poured_one]
  let I := {M : Label D // redLabel d₀ M = M₀}
  let x₀ := poured Φ (one_dvd D₀) (pow_one _) M₀
  obtain ⟨z,hz,e⟩ := phase_chart qq.emb M₀ x₀ (phase_poured ..)
  have fiber x (hx : qq.map (down d₀ 0) x = x₀) :
      ∃ M : I, rootPt qq.emb M.val z = x := by
    obtain ⟨M,hM,q⟩ := (down_root_fiber d₀ qq.emb M₀ hz x).mp (hx.trans e.symm)
    exact ⟨⟨M,hM⟩,q⟩
  let f (M : I) := poured Φ d ht M.val
  have inj : Function.Injective f := fun M M' h => Subtype.ext <|
    poured_inj Φ d ht d₀ (M.2.trans M'.2.symm) h
  have eq (M : I) : qq.map (down d₀ 0) (f M) = x₀ := by
    unfold f
    rw [down_poured _ _ _ _ (one_dvd _) (pow_one _) (mul_one N).symm hd ht, M.2]
  choose g hg using fun M => fiber (f M) (eq M)
  have surj : Function.Surjective g := Finite.surjective_of_injective <| by
    intro M M' h
    apply inj
    rw [← hg, ← hg, h]
  refine ⟨inj, fun x => ⟨fun hx => ?_, by rintro ⟨M,rfl⟩; exact eq M⟩⟩
  obtain ⟨M,rfl⟩ := fiber x hx
  obtain ⟨i,rfl⟩ := surj M
  exact ⟨i,(hg i).symm⟩

end
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
