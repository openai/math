module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Smoothening
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc

/-!
# Translating with auxiliary scalars

For a chart W and a translation vector s over some finite free faithfully
flat algebra S, we would like to form the chart of x such that x + s fits W.
We will need S étale to preserve smoothness, but first we just construct a
finite type probe with the desired universal property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open scoped TensorProduct

variable {R A B C S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing S]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R S]

variable (S) in
abbrev withRight (f : A →ₐ[R] B) : A ⊗[R] S →ₐ[R] B ⊗[R] S :=
  Algebra.TensorProduct.map f (AlgHom.id R S)

namespace withRight

variable (S)

lemma left (f : A →ₐ[R] B) : (withRight S f).comp (fst R A S) = (fst R B S).comp f :=
  AlgHom.ext (fun x => by
    change withRight S f (x ⊗ₜ[R] 1) = f x ⊗ₜ[R] 1
    rw [withRight,Algebra.TensorProduct.map_tmul]; rfl)

lemma right (f : A →ₐ[R] B) : (withRight S f).comp (snd R A S) = snd R B S :=
  AlgHom.ext (fun x => by
    change withRight S f (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] x
    rw [withRight,Algebra.TensorProduct.map_tmul,map_one]; rfl)

lemma comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    withRight S (g.comp f) = (withRight S g).comp (withRight S f) := by
  apply tensor_ext
  · rw [left,AlgHom.comp_assoc,left,← AlgHom.comp_assoc (withRight S g),left,AlgHom.comp_assoc]
  · rw [right,AlgHom.comp_assoc,right,right]

variable {S}

lemma repr {σ : Type*} (b : Module.Basis σ R S) (f : A →ₐ[R] B) (x : A ⊗[R] S) (i : σ) :
    (b.baseChange B).repr (withRight S f x) i = f ((b.baseChange A).repr x i) := by
  induction x with
  | tmul x y =>
    rw [withRight,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      Module.Basis.baseChange_repr_tmul,Module.Basis.baseChange_repr_tmul,map_smul]
  | add x y hx hy =>
    simp only [map_add,Finsupp.add_apply,hx,hy]

end withRight

variable {ι : Sort*} {D : ι → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]

variable (S) in
lemma Joint.right [Module.Free R S] {f : ∀ i, A →ₐ[R] D i} (h : Joint f) :
    Joint (fun i => withRight S (f i)) := by
  intro x y e
  refine ((Module.Free.chooseBasis R S).baseChange A).ext_elem
    (fun _ => h _ _ (fun i => ?_))
  rw [← withRight.repr,e,withRight.repr]

variable (R A S) in
lemma fst_ff [Module.FaithfullyFlat R S] : (fst R A S).toRingHom.FaithfullyFlat :=
  RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance

variable (R A S) in
lemma tf_tensor [Module.IsTorsionFree R A] [Module.Flat R S] :
    Module.IsTorsionFree R (A ⊗[R] S) :=
  .trans A

open MvPolynomial in

/-- Factor a family of maps from a finite type algebra, after restriction of
scalars, through an algebra satisfying both a joint injectivity condition
and a generation condition (tested by cancellation). -/
lemma res_factor [Algebra.FiniteType R A] [Module.Finite R S] [Module.Free R S]
    (f : ∀ i, A →ₐ[R] (D i ⊗[R] S)) :
    ∃ (N : Type) (_ : CommRing N) (_ : Algebra R N)
      (u : A →ₐ[R] (N ⊗[R] S)) (g : ∀ i, N →ₐ[R] D i),
      Algebra.FiniteType R N ∧ Joint g ∧ (∀ i, (withRight S (g i)).comp u = f i) ∧
      ∀ {T} [CommRing T] [Algebra R T] (h k : N →ₐ[R] T),
        (withRight S h).comp u = (withRight S k).comp u → h = k := by
  obtain ⟨τ,_,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType R A)
  let σ := Module.Free.ChooseBasisIndex R S
  let b := Module.Free.chooseBasis R S
  obtain ⟨N,_,_,p,g,hp,hg,e⟩ := exists_joint_factorization
    (fun i => aeval (R := R) (fun k : τ × σ => (b.baseChange (D i)).repr (f i (π (X k.1))) k.2))
  let v := aeval (R := R) (fun t => (b.baseChange N).equivFun.symm (fun s => p (X (t,s))))
  have hv (t s) : (b.baseChange N).repr (v (X t)) s = p (X (t,s)) := by
    unfold v
    rw [aeval_X,← Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
  have comp (i) : (withRight S (g i)).comp v = (f i).comp π := by
    ext t
    apply (b.baseChange _).ext_elem
    intro s
    rw [AlgHom.comp_apply,withRight.repr,hv,← AlgHom.comp_apply,e,aeval_X]
    rfl
  have ker : RingHom.ker π ≤ RingHom.ker v := by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    exact hg.right S _ _ (fun i => by
      rw [← AlgHom.comp_apply,comp,AlgHom.comp_apply,hx,map_zero,map_zero])
  let u := π.liftOfSurjective hπ v ker
  have hu : u.comp π = v := AlgHom.liftOfSurjective_comp ..
  refine ⟨N,inferInstance,inferInstance,u,g,.of_surjective p hp,hg,?_,?_⟩
  · exact fun i => (AlgHom.cancel_right (f := π) hπ).mp (by rw [AlgHom.comp_assoc,hu,comp])
  · intro T _ _ h k he
    apply (AlgHom.cancel_right (f := p) hp).mp
    ext ⟨t,s⟩
    rw [AlgHom.comp_apply,AlgHom.comp_apply,← hv,← withRight.repr,← withRight.repr,← hu,
      AlgHom.comp_apply,← AlgHom.comp_apply,he]
    rfl

namespace J

variable {K : Type} [Field K] [Algebra R K] {G : GS K}

/-- The sum after extension to a tensor product. -/
def shift (x : J R G A) (s : J R G S) : J R G (A ⊗[R] S) :=
  map (fst R A S) x + map (snd R A S) s

lemma shift_map (x : J R G A) (s : J R G S) (f : A →ₐ[R] B) :
    (map f x).shift s = map (withRight S f) (x.shift s) := by
  unfold shift
  rw [_root_.map_add,← map_comp (withRight S f),← map_comp (withRight S f),
    withRight.left,withRight.right,map_comp]

def Cocycles (y : J R G (A ⊗[R] S)) : Prop :=
  map (fst R _ S) y = map (withRight S (fst R A S)) y

lemma cocycles (x : J R G A) : (map (fst R A S) x).Cocycles := by
  rw [Cocycles,← map_comp,← map_comp,withRight.left]

lemma Cocycles.test {y : J R G (A ⊗[R] S)} (h : y.Cocycles)
    (a b : A ⊗[R] S →ₐ[R] C) (he : a.comp (fst R A S) = b.comp (fst R A S)) :
    map a y = map b y := by
  let f := pair a (b.comp (snd R A S))
  have hf : f.comp (fst R _ S) = a := pair_fst ..
  have hg : f.comp (withRight S (fst R A S)) = b :=
    tensor_ext (by rw [AlgHom.comp_assoc,withRight.left,← AlgHom.comp_assoc,hf,he])
      (by rw [AlgHom.comp_assoc,withRight.right]; exact pair_snd ..)
  rw [← hf,← hg,map_comp,map_comp,h]

lemma cocycles_map (y : J R G (A ⊗[R] S)) (f : A →ₐ[R] B) :
    (map (withRight S f) y).Cocycles ↔
      map (withRight S (withRight S f)) (map (fst R _ S) y) =
        map (withRight S (withRight S f)) (map (withRight S (fst R A S)) y) := by
  rw [Cocycles,← map_comp,← map_comp,← map_comp,← map_comp,withRight.left,
    ← withRight.comp,← withRight.comp,withRight.left]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

private lemma descend_unit (ha : IsUnit (varpi R A)) (i : A →ₐ[R] B)
    (hi : i.toRingHom.FaithfullyFlat) (y : J R G B)
    (h : ∀ {C} [CommRing C] [Algebra R C] (a b : B →ₐ[R] C),
      a.comp i = b.comp i → map a y = map b y) :
    ∃ x, map i x = y := by
  obtain ⟨r⟩ := GBase.of_unit K ha
  obtain ⟨s⟩ := GBase.of_unit K (unit_of_map i ha)
  obtain ⟨x,hx⟩ := Sch.descend_ff (X := G.space) hi (r.comp s i) (s.value y) (by
    intro C _ k a b h₁ h₂ he
    let := (k.comp (algebraMap R K)).toAlgebra
    let u : GBase R K C := ⟨k,rfl⟩
    let a' : B →ₐ[R] C :=
      {a with commutes' := fun z => by rw [← s.eq]; exact DFunLike.congr_fun h₁ (algebraMap R K z)}
    let b' : B →ₐ[R] C :=
      {b with commutes' := fun z => by rw [← s.eq]; exact DFunLike.congr_fun h₂ (algebraMap R K z)}
    have h' := congrArg u.value (h a' b' (AlgHom.ext (RingHom.congr_fun he)))
    rw [s.value_map,s.value_map] at h'
    exact h')
  exact ⟨r.value.symm x,s.value.injective (by rw [r.value_map,AddEquiv.apply_symm_apply]; exact hx)⟩

variable [Module.FaithfullyFlat R S]

lemma Cocycles.descend {y : J R G (A ⊗[R] S)} (h : y.Cocycles) :
    ∃ x, map (fst R A S) x = y := by
  have h' : (map (withRight S (toFF R A)) y).Cocycles := (cocycles_map ..).mpr (by rw [h])
  obtain ⟨z,hz⟩ := descend_unit unit_ff (fst R (FF R A) S) (fst_ff ..) _ h'.test
  obtain ⟨x,rfl⟩ := (map_loc (A := A)).surjective z
  refine ⟨x,(map_loc (B := FF R (A ⊗[R] S))).injective ?_⟩
  have hh : map (withRight S (toFF R A)) (map (fst R A S) x) = map (withRight S (toFF R A)) y := by
    rw [← map_comp,withRight.left]
    exact hz
  let t := toFF R (A ⊗[R] S)
  obtain ⟨u,hu⟩ := exists_factor unit_ff (t.comp (fst R A S))
  let v := pair u (t.comp (snd R A S))
  have : v.comp (withRight S (toFF R A)) = t := by
    unfold v
    apply tensor_ext
    · rw [AlgHom.comp_assoc,withRight.left,← AlgHom.comp_assoc,pair_fst,hu]
    · rw [AlgHom.comp_assoc,withRight.right,pair_snd]
  change map t _ = map t _
  rw [← this,map_comp,map_comp,hh]

variable [G.Separated]

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma shift_inj [Module.IsTorsionFree R A] (s : J R G S) :
    Function.Injective (fun x : J R G A => x.shift s) := by
  have := tf_tensor R A S
  exact fun _ _ h => map_inj (fst R A S) (fst_ff ..).injective (add_right_cancel h)

variable [Module.Free R S]

lemma descend_joint [∀ i, Module.IsTorsionFree R (D i)]
    {g : ∀ i, A →ₐ[R] D i} (hg : Joint g) {y : J R G (A ⊗[R] S)}
    (h : ∀ i, (map (withRight S (g i)) y).Cocycles) : ∃ x, map (fst R A S) x = y := by
  have htf (i) := tf_tensor R (D i) S
  have htf' (i) := tf_tensor R (D i ⊗[R] S) S
  exact Cocycles.descend (eq_of_joint _ ((hg.right S).right S)
    (fun i => (cocycles_map ..).mp (h i)))

variable [Module.Finite R S] [Algebra.FiniteType R A]

/-- Universal property for translation of a chart. -/
def ShiftRep (w : J R G A) (s : J R G S) (n : J R G B) : Prop :=
  ∀ {C} [CommRing C] [Algebra R C] [Module.IsTorsionFree R C] (x : J R G C),
    x.Fits n ↔ (x.shift s).Fits w

structure ShiftTest (w : J R G A) (s : J R G S) where
  T : Type
  [comm : CommRing T]
  [algebra : Algebra R T]
  [tf : Module.IsTorsionFree R T]
  x : J R G T
  a : A →ₐ[R] T ⊗[R] S
  eq : map a w = x.shift s

attribute [instance] ShiftTest.comm ShiftTest.algebra ShiftTest.tf

lemma exists_shift {w : J R G A} (hw : w.Thin) (s : J R G S) :
    ∃ (N : Type) (_ : CommRing N) (_ : Algebra R N) (n : J R G N),
      Module.IsTorsionFree R N ∧ Algebra.FiniteType R N ∧ n.Thin ∧ ShiftRep w s n := by
  obtain ⟨N,_,_,u,g,hft,hg,he,ext⟩ := res_factor (fun t : ShiftTest w s => t.a)
  let y := map u w - map (snd R N S) s
  obtain ⟨n,hn⟩ := descend_joint hg (y := y) (by
    intro i
    unfold y
    rw [map_sub,← map_comp,he,i.eq,shift,← map_comp (withRight S _),withRight.right,
      add_sub_cancel_right]
    exact cocycles _)
  have hu : map u w = n.shift s := (eq_sub_iff_add_eq.mp hn).symm
  refine ⟨N,inferInstance,inferInstance,n,hg.isTorsionFree,hft,?_,?_⟩
  · intro T _ _ _ h k e
    have := tf_tensor R T S
    exact ext h k (hw (by rw [map_comp,map_comp,hu,← shift_map,← shift_map,e]))
  · intro T _ _ _ x
    constructor
    · rintro ⟨f,rfl⟩
      rw [shift_map,← hu]
      exact ⟨_,(map_comp ..)⟩
    · rintro ⟨a,ha⟩
      let i : ShiftTest w s := ⟨T,x,a,ha⟩
      refine ⟨g i,shift_inj s ?_⟩
      change (map (g i) n).shift s = _
      rw [shift_map,← hu,← map_comp,he,i.eq]

end J

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
