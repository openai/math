module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Loops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Tower

/-!
# Passage to inverse limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

open CategoryTheory AlgebraicGeometry Common
open BSDSpec.Abelian Etale

variable {X Y Z : Scheme.{0}} {D : Type} [AddCommGroup D] {p : Nat.Primes} {m n : ℕ}

lemma pre_comp (f : X ⟶ Y) (g : Y ⟶ Z) (c : FinH Z m) :
    pre m (f ≫ g) c = pre m f (pre m g c) := by
  obtain ⟨z,rfl⟩ := δ_surj c
  rw [← δ_res,res_comp,δ_res,δ_res]

def preIso (m) (e : X ≅ Y) : FinH Y m ≃+ FinH X m where
  __ := pre m e.hom
  invFun := pre m e.inv
  left_inv c := show pre _ _ (pre _ _ _) = _ from by rw [← pre_comp,e.inv_hom_id,pre_id]
  right_inv c := show pre _ _ (pre _ _ _) = _ from by rw [← pre_comp,e.hom_inv_id,pre_id]

lemma pre_reduce (f : X ⟶ Y) (h : m ∣ n) (c : FinH Y n) :
    pre _ f (reduce h c) = reduce h (pre _ f c) := by
  obtain ⟨z,rfl⟩ := δ_surj c
  rw [← δ_switch, ← δ_res, ← δ_res, ← δ_switch, send_res]

/-- Compatible single-cover calculations on a scheme isomorphic to X. -/
structure Album (X : Scheme.{0}) (D : Type) [AddCommGroup D] (p : Nat.Primes) where
  stage : Scheme.{0}
  e : stage ≅ X
  move : D → (stage ⟶ stage)
  loop (n : ℕ) : Loop stage (p.val^n) (ntors D (p.val^n))
  shift n d : (loop n).shift d = move d.val
  next : stage ⟶ stage
  next_move d : move d ≫ next = next ≫ move (p.val • d)
  next_loop n : next ≫ (loop n).p = (loop (n+1)).p
  onto : Function.Surjective (fun d : D => p.val • d)

namespace Album

variable (a : Album X D p)

def listen (n) : FinH X (p.val ^ n) ≃+ (ntors D (p.val ^ n) →+ ZMod (p.val ^ n)) :=
  (preIso _ a.e).trans (a.loop n).hear

abbrev drop (p : Nat.Primes) (n : ℕ) : p.val ^ n ∣ p.val ^ (n+1) :=
  pow_dvd_pow _ n.le_succ

lemma listen_drop (c : FinH X (p.val ^ (n+1))) (t : Tate p D) :
    a.listen n (reduce (drop p n) c) (t.proj n) =
      ZMod.castHom (drop p n) _ (a.listen (n+1) c (t.proj (n+1))) := by
  change (a.loop n).hear (pre _ a.e.hom _) _ = _
  rw [pre_reduce]
  exact (a.loop (n+1)).hear_red (a.loop n) _ _ (a.next_loop n) (t.proj (n+1)) _
    (by rw [a.shift,a.shift,a.next_move,Tate.proj_val,Tate.proj_val,Tate.step]) _

def Tracks (f : X ⟶ X) (u : D →+ D) : Prop :=
  ∃ g, g ≫ a.e.hom = a.e.hom ≫ f ∧
    (∀ n, (a.loop n).p ≫ g = g ≫ (a.loop n).p) ∧
    (∀ d, a.move d ≫ g = g ≫ a.move (u d))

lemma listen_pre {f u} (h : a.Tracks f u) (c : FinH X (p.val^n)) (t : Tate p D) :
    a.listen n (pre _ f c) (t.proj n) =
      a.listen n c ((Tate.map u t).proj n) := by
  obtain ⟨g,e,eq,hm⟩ := h
  change (a.loop n).hear (pre _ a.e.hom _) _ = _
  rw [← pre_comp,← e,pre_comp]
  exact (a.loop n).hear_pre g (eq n) _ ((Tate.map u t).proj n)
    (by rw [a.shift,a.shift]; exact hm _) _

lemma ext {c d : FinH X (p.val ^ n)}
    (h : ∀ t : Tate p D, a.listen n c (t.proj n) = a.listen n d (t.proj n)) :
    c = d := by
  apply (a.listen n).injective
  ext x
  obtain ⟨t,rfl⟩ := Tate.proj_surjective a.onto n x
  exact h t

abbrev residue (p : Nat.Primes) (n : ℕ) := PadicInt.toZModPow (p := p.val) n

lemma residue_drop (x : ℤ_[p]) (n) :
    ZMod.castHom (drop p n) _ (residue p (n+1) x) = residue p n x :=
  DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n+1) n.le_succ) x

lemma exists_pair (c : H X p) (t : Tate p D) :
    ∃ x, ∀ n, residue p n x = a.listen n (c.val n) (t.proj n) := by
  let r n := a.listen n (c.val n) (t.proj n)
  let s n := {x | residue p n x = r n}
  have cts n : IsClosed (s n) := by
    simpa only [(ZMod.val_injective _).eq_iff] using
      isClosed_eq (Tate.continuous_val_toZModPow (p := p) n)
        (continuous_const (y := (r n).val))
  have ne n : (s n).Nonempty :=
    ⟨(r n).val,(map_natCast _ _).trans (ZMod.natCast_zmod_val _)⟩
  have sm n : s (n+1) ⊆ s n := by
    intro x h
    dsimp [s,r] at *
    rw [← residue_drop, h, ← listen_drop, c.property n]
  exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s sm ne
    (cts 0).isCompact cts).imp (fun _ => Set.mem_iInter.mp)

def pair (c : H X p) (t : Tate p D) : ℤ_[p] := (a.exists_pair c t).choose

lemma residue_pair (c : H X p) (t : Tate p D) (n) :
    residue p n (a.pair c t) = a.listen n (c.val n) (t.proj n) :=
  (a.exists_pair c t).choose_spec n

def playback : (H X p) →+ Module.Dual ℤ_[p] (Tate p D) :=
  .mk' (fun c => {
    toFun := a.pair c
    map_add' t t' := PadicInt.ext_of_toZModPow.mp fun n => by
      rw [map_add]
      change residue p n _ = residue p n _ + residue p n _
      rw [residue_pair,residue_pair,residue_pair,map_add,map_add]
    map_smul' r t := PadicInt.ext_of_toZModPow.mp fun n => by
      change residue p n _ = residue p n (r * _)
      have e : Tate.proj n (r • t) = (residue p n r).val • t.proj n := rfl
      rw [map_mul,residue_pair,residue_pair,e,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
  }) (fun c d => LinearMap.ext fun t => PadicInt.ext_of_toZModPow.mp fun n => by
    change residue p n (a.pair _ _) = residue p n (a.pair _ _ + a.pair _ _)
    rw [map_add,residue_pair,residue_pair,residue_pair]
    rw [show (c+d).val n = c.val n + d.val n from rfl,map_add]
    rfl)

lemma playback_res (c : H X p) (t : Tate p D) (n) :
    residue p n (a.playback c t) = a.listen n (c.val n) (t.proj n) := a.residue_pair ..

lemma playback_inj : Function.Injective a.playback := by
  intro c d h
  exact Subtype.ext (funext fun n => a.ext fun t => by rw [← playback_res,← playback_res,h])

lemma playback_surj : Function.Surjective a.playback := by
  intro f
  have step (n : ℕ) : ∃ c, ∀ t : Tate p D, a.listen n c (t.proj n) = residue p n (f t) := by
    let g := (residue p n).toAddMonoidHom.comp f.toAddMonoidHom
    have h : (Tate.proj n).ker ≤ g.ker := by
      intro t ht
      have e : Tate.proj n t = 0 := ht
      obtain ⟨v,rfl⟩ := t.apply_eq_zero_iff n |>.mp (congrArg Subtype.val e)
      rw [AddMonoidHom.mem_ker,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    let r := (Tate.proj n).liftOfSurjective (Tate.proj_surjective a.onto n)
      (G₃ := ZMod (p.val^n))
    refine ⟨(a.listen n).symm (r ⟨g,h⟩),fun t => ?_⟩
    rw [AddEquiv.apply_symm_apply]
    exact DFunLike.congr_fun
      (congrArg Subtype.val (r.symm_apply_apply ⟨g,h⟩)) t
  choose c h using step
  have h' (n) : reduce (drop p n) (c (n+1)) = c n :=
    a.ext fun t => by rw [listen_drop,h,h,residue_drop]
  refine ⟨⟨c,h'⟩, LinearMap.ext fun t => PadicInt.ext_of_toZModPow.mp fun n => ?_⟩
  exact (a.playback_res ..).trans (h n t)

def recordDual : H X p ≃+ Module.Dual ℤ_[p] (Tate p D) :=
  AddEquiv.ofBijective _ ⟨a.playback_inj,a.playback_surj⟩

lemma record_pull {f u} (h : a.Tracks f u) (c : H X p) (t : Tate p D) :
    a.recordDual (pull f c) t = a.recordDual c (Tate.map u t) :=
  PadicInt.ext_of_toZModPow.mp fun n =>
    (a.playback_res (pull f c) t n).trans ((a.listen_pre h _ t).trans (a.playback_res ..).symm)

lemma record_module :
    ∃ (_ : Module ℤ_[p] (H X p)) (e : H X p ≃ₗ[ℤ_[p]] Module.Dual ℤ_[p] (Tate p D)),
      (∀ (r : ℤ_[p]) c n, (r • c : H X p).val n = (residue p n r).val • c.val n) ∧
      (∀ f u, a.Tracks f u → ∀ c t, e (pull f c) t = e c (Tate.map u t)) := by
  let := a.recordDual.module ℤ_[p]
  have esc (r : ℤ_[p]) (c : H X p) : a.recordDual (r • c) = r • a.recordDual c :=
    a.recordDual.apply_symm_apply _
  refine ⟨inferInstance,{ a.recordDual with map_smul' := esc },?_,fun _ _ h => a.record_pull h⟩
  intro r c n
  refine a.ext fun t => ?_
  rw [map_nsmul, AddMonoidHom.smul_apply,nsmul_eq_mul,ZMod.natCast_zmod_val,
    ← playback_res, ← playback_res]
  change residue p n (a.recordDual _ _) = _
  rw [esc,LinearMap.smul_apply,smul_eq_mul,map_mul]
  rfl

end Album

/-! ### Extending scalars -/

open scoped TensorProduct

/-- As `Weil.transport`, now with integral base. -/
lemma extend {R M : Type} {N : Type 1} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Free R M] [Module.Finite R M] [Algebra R ℂ]
    (e : N ≃ₗ[R] Module.Dual R M) :
    ∃ f : ℂ ⊗[R] N ≃ₗ[ℂ] (M →ₗ[R] ℂ),
      ∀ z c t, f (z ⊗ₜ c) t = z * algebraMap R ℂ (e c t) := by
  let g := TensorProduct.congr (LinearEquiv.refl R ℂ) e ≪≫ₗ
    TensorProduct.comm R ℂ _ ≪≫ₗ dualTensorHomEquiv R M ℂ
  have k (z c t) : g (z ⊗ₜ c) t = z * algebraMap R ℂ (e c t) := by
    simp [g,dualTensorHomEquiv,Algebra.smul_def,mul_comm]
  refine ⟨{ g with map_smul' := ?_ }, k⟩
  change ∀ (z : ℂ) w, g (z • w) = z • g w
  intro z w
  induction w with
  | add _ _ h h' => rw [smul_add,map_add,h,h',map_add,smul_add]
  | tmul x c => ext; simp [TensorProduct.smul_tmul',k,mul_assoc]

variable {K : Type} [Field K] {A : Points K}

def ribbon : Tate p A.geom ≃+ tate A p where
  toFun t := ⟨t,t.zero',t.step'⟩
  invFun t := ⟨t.val,t.2.1,t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma insert [Algebra ℚ_[p] ℂ] (V : H1 A p) :
    letI := Algebra.compHom ℂ (algebraMap ℤ_[p] ℚ_[p])
    ∃ f : V.V ≃ₗ[ℂ] (Tate p A.geom →ₗ[ℤ_[p]] ℂ),
      ∀ v t, f v t = V.pair v (ribbon t) := by
  let := Algebra.compHom ℂ (algebraMap ℤ_[p] ℚ_[p])
  let g : V.V →ₗ[ℂ] (Tate p A.geom →ₗ[ℤ_[p]] ℂ) := {
    toFun := fun v => {
      __ := (V.pair v).comp (ribbon (A := A) (p := p)).toAddMonoidHom
      map_smul' := fun r t =>
        (V.linear v r (ribbon t) (ribbon (r • t)) (fun _ => rfl)).trans (Algebra.smul_def r (V.pair v (ribbon t))).symm
    }
    map_add' := fun x y => LinearMap.ext fun t =>
      DFunLike.congr_fun (map_add V.pair x y) (ribbon t)
    map_smul' := fun z x => LinearMap.ext fun t =>
      DFunLike.congr_fun (map_smul V.pair z x) (ribbon t)
  }
  refine ⟨LinearEquiv.ofBijective g ⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro x y h
    exact (V.perfect _ (V.linear y)).unique
      (AddMonoidHom.ext fun t => LinearMap.congr_fun h (ribbon.symm t)) rfl
  · intro k
    obtain ⟨v,h,-⟩ := V.perfect (k.toAddMonoidHom.comp ribbon.symm.toAddMonoidHom)
      (fun r t u hu => by
        have e : ribbon.symm u = r • ribbon.symm t := Tate.ext hu
        change k (ribbon.symm u) = _
        rw [e,map_smul, Algebra.smul_def]
        rfl)
    exact ⟨v,LinearMap.ext fun t => DFunLike.congr_fun h _⟩

lemma matches_album (M : A.Model) [Finite (ntors A.geom p.val)] (a : Album (variety M) A.geom p)
    (hg : ∀ σ, a.Tracks (galois M σ) (A.act σ⁻¹))
    (hf : ∀ u f, Represents M u f → a.Tracks (induced M f) (u.app _)) :
    Matches M p := by
  obtain ⟨_,e,H,he⟩ := a.record_module
  refine ⟨_,H,Module.Free.of_equiv e.symm,Module.Finite.equiv e.symm,?_⟩
  intro _ V
  let := Algebra.compHom ℂ (algebraMap ℤ_[p] ℚ_[p])
  obtain ⟨i,hi⟩ := extend e
  obtain ⟨j,hj⟩ := insert V
  refine ⟨i ≪≫ₗ j.symm,?_,?_⟩
  · intro σ x
    refine j.injective (LinearMap.ext fun t => ?_)
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    rw [hi,hj,V.galois,he _ _ (hg σ)]
    exact ((hj _ (Tate.map (A.act σ⁻¹) t)).symm.trans
      (by rw [LinearEquiv.apply_symm_apply,hi])).symm
  · intro u f h x
    refine j.injective (LinearMap.ext fun t => ?_)
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    rw [hi,hj,V.natural,he _ _ (hf u f h)]
    exact ((hj _ (Tate.map (u.app _) t)).symm.trans
      (by rw [LinearEquiv.apply_symm_apply,hi])).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale
