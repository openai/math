module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.EllFinite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Power basis on each Henselian factor

From a function detecting tangents to a basis of the algebra of functions.
We handle all factors simultaneously via idempotents.

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open scoped Classical
open Module

section Special

variable {k : Type} [Field k] (G : GS k) [G.FiniteFree]

local notation "res" => G.eval (0 : G.pt (RingHom.id k))

private lemma ideal_tangent {z : G.Func} (hz : res z = 0) (hd : Detects G z)
    (I : Ideal G.Func) (hi : z ∈ I)
    (hm : ∀ x y, res x = 0 → res y = 0 → x*y ∈ I) :
    RingHom.ker res ≤ I := by
  intro x hx
  change res x = 0 at hx
  by_contra he
  obtain ⟨l,hl,hl'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := I.restrictScalars k) he inferInstance
  have hzero (a : G.Func) (ha : a ∈ I) : l a = 0 :=
    (Submodule.map_le_iff_le_comap.mp hl'.le ha)
  let d (a : G.Func) := a - algebraMap k G.Func (res a)
  have hres a : res (d a) = 0 := by simp [d]
  have mul a b : d (a*b) = d a * d b + res a • d b + res b • d a := by
    simp only [d,map_mul,Algebra.smul_def]
    ring
  let f : G.Func →+* DualNumber k := {
    toFun a := ⟨res a, l (d a)⟩
    map_one' := by ext <;> simp [d]
    map_zero' := by ext <;> simp [d]
    map_add' a b := by ext <;> simp [d]; ring
    map_mul' a b := by
      rw [mul,map_add,map_add,hzero _ (hm _ _ (hres a) (hres b)),map_smul,map_smul,zero_add]
      ext <;> simp [mul_comm] }
  have hf : f.comp (algebraMap k G.Func) = algebraMap k (DualNumber k) := by
    ext a <;> simp [f,d]
  obtain ⟨v,hv⟩ := GS.eval_surj hf
  let w : G.Lie := ⟨v, by
    apply GS.eval_injective
    rw [GS.eval_map, hv]
    rfl⟩
  have hw a (ha : res a = 0) : (G.eval w.val a).snd = l a := by
    simp [w,hv,f,d,ha]
  apply hl
  rw [← hw _ hx, hd w ((hw _ hz).trans (hzero _ hi)), eval_zero]

variable [IsAlgClosed k]

local notation "ɛ" => idem (0 : G.pt (RingHom.id k))

private lemma nil_e (x : G.Func) (hx : res x = 0) : IsNilpotent (ɛ * x) :=
  nilpotent_vanish G fun P => by
    rw [map_mul,eval_idem]
    split
    · subst P; rw [hx,mul_zero]
    · rw [zero_mul]

private lemma dvd_e {z : G.Func} (hz : res z = 0) (hd : Detects G z)
    (x : G.Func) (hx : res x = 0) : z ∣ ɛ * x := by
  let K : Ideal G.Func :=
    Submodule.comap (LinearMap.mulLeft G.Func ɛ) (Ideal.span {z})
  suffices RingHom.ker res ≤ K from Ideal.mem_span_singleton.mp (this hx)
  have : IsNoetherian G.Func G.Func := isNoetherian_of_tower k inferInstance
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) le_rfl
  apply ideal_tangent G hz hd
  · exact Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_left z ɛ))
  · intro a b ha hb
    have he : ɛ * a ∈ (⊥ : Ideal G.Func).jacobson :=
      Ideal.radical_le_jacobson (nil_e G a ha)
    refine Submodule.mem_sup.mpr ⟨(1-ɛ)*a*b, ?_, _, Ideal.mul_mem_mul he hb, by ring⟩
    change ɛ * _ ∈ Ideal.span _
    rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one,(idem_sq _).eq, sub_self,zero_mul,zero_mul]
    exact Ideal.zero_mem _

/-- Translate a local coordinate to all factors. -/
private lemma translate (z : G.Func) : ∃ Z : G.Func,
    ɛ * Z = ɛ * z ∧
    ∀ P : G.pt (.id k), ∃ e : G.Func ≃ₐ[k] G.Func,
      e ɛ = idem P ∧ idem P * Z = idem P * e z := by
  have := finite_pts (.id k) G
  let := Fintype.ofFinite (G.pt (.id k))
  let t (P : G.pt (.id k)) := G.translate (-P)
  let Z := ∑ P, idem P * (t P).pullFun z
  have h (P : G.pt (.id k)) :
      idem P * Z = idem P * (t P).pullFun z := by
    unfold Z
    simp [Finset.mul_sum, ← mul_assoc, idem_mul, ite_mul]
  refine ⟨Z, ?_, fun P =>
    ⟨Sch.funcEquiv (CategoryTheory.asIso (G.translate (-P))), ?_, by rw [Sch.funcEquiv_apply]; exact h P⟩⟩
  · simpa [t, GS.translate_zero] using h 0
  · rw [Sch.funcEquiv_apply]
    change (G.translate (-P)).pullFun ɛ = idem P
    apply idem_ext (.id k) G ((idem_sq _).map _) (idem_sq _)
    intro Q
    change G.space.eval _ _ = _
    erw [Sch.eval_pullFun, GS.translate_app, GS.map_id]
    change G.eval (Q + -P) ɛ = _
    rw [eval_idem,eval_idem, ← sub_eq_add_neg,sub_eq_zero]

private lemma span_e {z : G.Func} (hz : res z = 0) (hd : Detects G z)
    (S : Submodule k G.Func) {d : ℕ} (hv : ɛ * z^d = 0)
    (hS : ∀ i < d, ɛ * z^i ∈ S) (x : G.Func) : ɛ * x ∈ S := by
  suffices ∀ i ≤ d, ∀ y, ɛ * z^i * y ∈ S by simpa using this 0 (Nat.zero_le _) x
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => intro y; rw [hv,zero_mul]; exact S.zero_mem
  | of_succ i hi ih =>
    intro y
    obtain ⟨a,ha⟩ := dvd_e G hz hd (y - algebraMap k _ (res y)) (by simp)
    have he : ɛ * z^i * y = res y • (ɛ * z^i) + ɛ * z^(i+1) * a := by
      rw [Algebra.smul_def,pow_succ]
      linear_combination ɛ*z^i * ha - z^i*(y - algebraMap k G.Func (res y))*(idem_sq (0 : G.pt (.id k))).eq
    rw [he]
    exact S.add_mem (S.smul_mem _ (hS _ hi)) (ih a)

private lemma independent (Z : G.Func) (d : ℕ)
    (hv : ∀ P : G.pt (.id k), ∀ i : ℕ, idem P * Z^i = 0 ↔ d ≤ i) :
    LinearIndependent k (fun j : G.pt (.id k) × Fin d => idem j.1 * Z^j.2.val) := by
  have := finite_pts (.id k) G
  let := Fintype.ofFinite (G.pt (.id k))
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨P,i⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let m := d - 1 - i.val
    have h := congrArg (· * (idem P * Z^m)) hg
    rw [zero_mul, Finset.sum_mul, Finset.sum_eq_single (P,i) _ (by simp)] at h
    · dsimp only at h
      rw [smul_mul_assoc, mul_mul_mul_comm, (idem_sq _).eq, ← pow_add,
        smul_eq_zero, hv] at h
      exact h.resolve_right (by unfold m; omega)
    · rintro ⟨Q,j⟩ _ hne
      dsimp only
      rw [smul_mul_assoc, mul_mul_mul_comm, idem_mul, ← pow_add]
      split
      · subst Q
        rcases lt_or_gt_of_ne (show j ≠ i from fun e => hne (by rw [e])) with hji | hij
        · rw [ih j hji,zero_smul]
        · rw [(hv P _).mpr (by unfold m; omega), smul_zero]
      · rw [zero_mul, smul_zero]

lemma same_pow {R : Type} [CommRing R] {a x y : R} (h : a*x = a*y) (n : ℕ) :
    a*x^n = a*y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    linear_combination x*ih+y^n*h
private lemma index (z : G.Func) (hz : res z = 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, ɛ * z^i = 0 ↔ d ≤ i := by
  have mul (i : ℕ) : ɛ * (ɛ * z)^i = ɛ * z^i := by
    apply same_pow
    rw [← mul_assoc,(idem_sq _).eq]
  obtain ⟨n,hn⟩ := nil_e G z hz
  have h : ∃ n : ℕ, ɛ * z^n = 0 := ⟨n, by rw [← mul, hn, mul_zero]⟩
  refine ⟨Nat.find h, Nat.pos_of_ne_zero ?_, fun i => ⟨Nat.find_min' h, fun hi => ?_⟩⟩
  · intro he
    have := congrArg res (Nat.find_spec h)
    simp [he,eval_idem] at this
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add,← mul_assoc,Nat.find_spec h,zero_mul]

private lemma special {z : G.Func} (hz : res z = 0) (hd : Detects G z) :
    ∃ (d : ℕ) (Z : G.Func) (b : Basis (G.pt (.id k) × Fin d) k G.Func),
      0 < d ∧ (z = 0 → d = 1) ∧ ɛ * Z = ɛ * z ∧
      (∀ j, b j = idem j.1 * Z^j.2.val) ∧
      ∀ P : G.pt (.id k), idem P * Z^d = 0 := by
  obtain ⟨d,hdpos,hdz⟩ := index G z hz
  obtain ⟨Z,hZ,h⟩ := translate G z
  choose e he ht using h
  have hp P i : (e P) (ɛ * z^i) = idem P * Z^(i : ℕ) := by
    rw [map_mul,map_pow,he,same_pow (ht P)]
  have hv P i : idem (G := G) (ρ := .id k) P * Z^(i : ℕ) = 0 ↔ d ≤ i := by
    rw [← hp,← map_zero (e P),(e P).injective.eq_iff,hdz]
  refine ⟨d,Z,Basis.mk (independent G Z d hv) ?_,hdpos,
    fun hz' => le_antisymm ((hdz 1).mp (by simp [hz'])) hdpos,
    hZ,fun j => Basis.mk_apply _ _ _, fun P => (hv _ _).mpr le_rfl⟩
  intro x _
  have := finite_pts (.id k) G
  let := Fintype.ofFinite (G.pt (.id k))
  rw [← one_mul x, ← sum_idem (.id k) G, Finset.sum_mul]
  apply Submodule.sum_mem
  intro P _
  obtain ⟨y,rfl⟩ := (e P).surjective x
  rw [← he, ← map_mul]
  apply (Submodule.mem_comap (f := (e P).toLinearMap)).mp
  refine span_e G hz hd (Submodule.comap (e P).toLinearMap _) ((hdz d).mpr le_rfl) ?_ y
  intro i hi
  rw [Submodule.mem_comap]
  change (e P) _ ∈ (_ : Submodule k G.Func)
  rw [hp]
  exact Submodule.subset_span ⟨(P,⟨i,hi⟩),rfl⟩

end Special

variable {R k : Type} [CommRing R] [Field k] (ρ : R →+* k)
    (G : GS R) [G.FiniteFree]

open scoped TensorProduct

omit [G.FiniteFree] in
lemma bc_smul (x : R) (y : G.Func) :
    G.funcBc ρ (x • y) = ρ x • G.funcBc ρ y := by
  rw [Algebra.smul_def,map_mul,Algebra.smul_def]
  exact congrArg (· * _) (Sch.funcBc_char G.space ρ x)

private lemma tensor_one [Algebra R k] (x : G.Func) :
    (G.space.tensorFuncBc k) (1 ⊗ₜ[R] x) = G.funcBc (algebraMap R k) x :=
  (G.space.tensorFuncBc_tmul k 1 x).trans (one_smul _ _)

lemma repr_vanish {ι : Type} [Fintype ι] (b : Basis ι R G.Func)
    {x : G.Func} (hx : G.funcBc ρ x = 0) (i : ι) : ρ (b.repr x i) = 0 := by
  let := ρ.toAlgebra
  let c : Basis ι k (G.bc ρ).Func := (b.baseChange k).map (G.space.tensorFuncBc k).toLinearEquiv
  have hc (j) : c j = G.funcBc ρ (b j) := by
    rw [Basis.map_apply, Basis.baseChange_apply]
    exact tensor_one G _
  refine Fintype.linearIndependent_iff.mp c.linearIndependent (fun j => ρ (b.repr x j)) ?_ i
  simp_rw [hc, ← bc_smul]
  rw [← map_sum,b.sum_repr,hx]

variable [Closed ρ]

lemma bc_surj : Function.Surjective (G.funcBc ρ) := by
  let := ρ.toAlgebra
  intro y
  obtain ⟨w,rfl⟩ := (G.space.tensorFuncBc k).surjective y
  obtain ⟨x,rfl⟩ := TensorProduct.mk_surjective R G.Func k (Closed.surj ρ) w
  exact ⟨x,(tensor_one G x).symm⟩

omit [Closed ρ] in
private lemma mem_smul {x : G.Func} (hx : G.funcBc ρ x = 0) :
    x ∈ RingHom.ker ρ • (⊤ : Submodule R G.Func) := by
  have := ρ.domain_nontrivial
  let b := Module.finBasis R G.Func
  rw [← b.sum_repr x]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem_smul (show _ ∈ RingHom.ker ρ from repr_vanish ρ G b hx i) trivial)

private lemma basis_lift {ι : Type} [Fintype ι] (f : ι → G.Func)
    (b : Basis ι k (G.bc ρ).Func) (hb : ∀ i, G.funcBc ρ (f i) = b i) :
    ∃ c : Basis ι R G.Func, ∀ i, c i = f i := by
  have hs : ⊤ ≤ Submodule.span R (Set.range f) := by
    have := Closed.complete ρ
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsAdicComplete.le_jacobson_bot (RingHom.ker ρ))
    intro x _
    choose a ha using fun i => Closed.surj ρ (b.repr (G.funcBc ρ x) i)
    let y := ∑ i, a i • f i
    refine Submodule.mem_sup.mpr ⟨y, ?_, x-y, mem_smul ρ G ?_, by abel⟩
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · simp [y,map_sum,bc_smul,hb,ha,b.sum_repr]
  refine ⟨Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hs ?_) hs,
    Basis.mk_apply _ _⟩
  exact (finrank_eq_card_basis b).symm.trans (G.finOrder_bc ρ)

omit [Closed ρ] [G.FiniteFree] in
lemma eval_origin_bc (z : G.Func) :
    (G.bc ρ).eval (0 : (G.bc ρ).pt (.id k)) (G.funcBc ρ z) =
      ρ (G.eval (0 : G.pt (.id R)) z) := by
  rw [GS.eval_funcBc, ← GS.eval_map_apply ρ (show ρ.comp _ = (RingHom.id k).comp ρ from rfl),
    map_zero]

variable [IsAlgClosed k]

/-- A coordinate and power basis adapted to the Henselian factors. -/
structure Portrait where
  z : G.Func
  d : ℕ
  basis : Basis (G.pt ρ × Fin d) R G.Func
  dpos : 0 < d
  origin : G.eval (0 : G.pt (.id R)) z = 0
  basis_apply : ∀ j, basis j = idem j.1 * z^j.2.val
  vanishes : ∀ P : G.pt ρ, G.funcBc ρ (idem P * z^d) = 0

lemma portrait_lift [IsLocalRing R] (w : G.Func)
    (hw : G.eval (0 : G.pt (.id R)) w = 0)
    (hd : Detects (G.bc ρ) (G.funcBc ρ w)) :
    ∃ p : Portrait ρ G, idem (0 : G.pt ρ) * p.z = idem (0 : G.pt ρ) * w ∧
      (w = 0 → p.d = 1) := by
  obtain ⟨d,Z,b,hd,h1,hZ,hb,hv⟩ :=
    special (G.bc ρ) (by rw [eval_origin_bc,hw,map_zero]) hd
  obtain ⟨x,hx⟩ := bc_surj ρ G Z
  let e := idem (0 : G.pt ρ)
  let z := x - e * x + e * w
  have he : G.funcBc ρ e = idem (0 : (G.bc ρ).pt (.id k)) := idem_bc _
  have hz : G.funcBc ρ z = Z := by
    unfold z
    rw [map_add,map_sub,map_mul,map_mul,hx,he,hZ,sub_add_cancel]
  have ho : G.eval (0 : G.pt (.id R)) z = 0 := by
    simp [z,e,eval_idem_label,hw]
  have hez : e * z = e * w := by
    have hh : e * e = e := idem_sq _
    unfold z
    linear_combination (w-x)*hh
  have hvan (P : G.pt ρ) : G.funcBc ρ (idem P * z^d) = 0 := by
    rw [map_mul,map_pow,idem_bc,hz]
    exact hv P
  have := finite_pts ρ G
  let := Fintype.ofFinite (G.pt ρ)
  obtain ⟨c,hc⟩ := basis_lift ρ G (fun j : G.pt ρ × Fin d => idem j.1 * z^j.2.val) b (by
    intro j
    rw [map_mul,map_pow,idem_bc,hz]
    exact (hb j).symm)
  exact ⟨⟨z,d,c,hd,ho,hc,hvan⟩,hez,fun h => h1 (by rw [h,map_zero])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
