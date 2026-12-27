module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps

/-!
# Permutation modes
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

open BSD BSD.Common Abelian Filter
def mode : Variant → Mode
| .full => .full
| .kernel => .aug

lemma not_line (k : Variant) : mode k ≠ .line := by cases k <;> intro h <;> cases h

variable {ℓ : Nat.Primes} {K L : Base} [NumberField K] [NumberField L]
  {M N : Type} [Field M] [NumberField M] [Algebra K M]
  [Field N] [NumberField N] [Algebra L N]

@[instance_reducible] def letters (k : Variant) (j : M →ₐ[K] Ω) (n : finrank K M = ℓ) :
    Color ℓ (mode k) (GalAbs K) where
  S := M →ₐ[K] Ω
  base := j
  card := by rw [width, _root_.ite_eq_right (not_line k), AlgHom.card, n]
  perm := (play K M).comp (galAxis K).symm.toMonoidHom
  orbit i := by
    obtain ⟨g,h⟩ := move_transitive j i
    refine ⟨galAxis K g,?_⟩
    change move ((galAxis K).symm _) j = _
    rwa [MulEquiv.symm_apply_apply]
  weight := 1
  plain := fun _ _ => rfl

namespace Letters

variable (A : AV K) (k : Variant) (j : M →ₐ[K] Ω) (n : finrank K M = ℓ)

lemma fixing (g : GalAbs K) (i : M →ₐ[K] Ω) :
    (letters k j n).perm g i = i ↔ port K g ∈ (image i).fixingSubgroup := by
  rw [port_apply]
  exact move_eq ((galAxis K).symm g) i

lemma smooth : IsOpen (SetLike.coe (letters k j n).perm.ker) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have ev : ∀ᶠ g in nhds 1, ∀ i : M →ₐ[K] Ω, port K g ∈ (image i).fixingSubgroup :=
    eventually_all.mpr fun i =>
      haveI : FiniteDimensional ℚ (image i) := Module.Finite.equiv (i.equivFieldRange.restrictScalars ℚ).toLinearEquiv
      port_cont.continuousAt ((image i).fixingSubgroup_isOpen.mem_nhds
          (by rw [map_one]; exact Subgroup.one_mem _))
  exact ev.mono fun g h => Equiv.ext fun i => (fixing k j n g i).mpr (h i)

lemma realizes_iff (χ : GalAbs K →* ℂ) :
    (letters k j n).Realizes χ ↔
    ∀ h : K.fixingSubgroup, (h : G) ∈ (image j).fixingSubgroup ↔ χ (galAxis K h) = 1 := by
  refine ⟨fun r h => ?_, fun h => ⟨fun e => (not_line k e).elim, fun _ g => ?_⟩⟩
  · rw [← port_on h, ← fixing k j n]
    exact r.cut (not_line k) _
  · obtain ⟨g,rfl⟩ := (galAxis K).surjective g
    exact (fixing k j n _ _).trans (by rw [port_on]; exact h _)

lemma realizes {χ : ArtChar K} (cut : Cuts χ j) :
    (letters k j n).Realizes χ.localWt :=
  (realizes_iff k j n _).mpr (fun h => by rw [wt_on]; exact cut h)

variable (q : Nat.Primes) [Algebra ℚ_[q] ℂ]

def row :
    (Out M A k).VpC q →ₗ[ℂ] (letters k j n).Arr (A.VpC q) :=
  (LinearMap.pi ((Stage.complex q).proj M A k)).codRestrict _
    (fun x h => by
      rw [Color.total_apply]
      cases k
      · cases h
      · exact (Stage.complex q).sum_zero M A x)

lemma step (g : K.fixingSubgroup) (i : M →ₐ[K] Ω)
    (y : (letters k j n).Arr (A.VpC q)) :
    (((letters k j n).amp (A.ρVC q)) (galAxis K g) y).val (move g i) =
      A.ρVC q (galAxis K g) (y.val i) := by
  have e : (letters k j n).perm (galAxis K g) i = move g i := by
    change move ((galAxis K).symm _) i = _
    rw [MulEquiv.symm_apply_apply]
  change (letters k j n).eval (move g i) (((letters k j n).amp (A.ρVC q)) (galAxis K g) y) = _
  rw [← e, Color.at_amp]
  exact one_smul ℂ _

def rowMap :
    (Out M A k).ρVC q →ᵣ coind (port K) ((letters k j n).amp (A.ρVC q)) :=
  (coindReciprocity _ _ _).symm (.ofLinearMap (row A k j n q) (by
    intro g x
    obtain ⟨g,rfl⟩ := (galAxis K).surjective g
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨i,rfl⟩ : ∃ b : M →ₐ[K] Ω, move g b = i := ⟨_, move_right g _⟩
    rw [step]
    change (row A k j n q ((Out M A k).ρVC q (port K _) x)).val _ = _
    rw [port_on]
    exact ((Stage.complex q).frame M A k).equiv i g x))

lemma contains (y : (letters k j n).Arr (A.VpC q)) :
    ((Stage.complex q).frame M A k).Contains y.val := by
  cases k
  · exact (Stage.complex q).contains_full M A _
  · have h := y.property rfl
    rw [Color.total_apply] at h
    exact ⟨_, Frame.contains_piece _ ((Stage.complex q).sum_zero M A) j y.val h⟩

lemma bij : Bijective (rowMap A k j n q).toLinearMap := by
  let T := (Stage.complex q).frame M A k
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x e
    exact T.detect x (fun i g => congrFun (congrArg Subtype.val
      (congrFun (congrArg Subtype.val e) g)) i)
  · intro y
    obtain ⟨x,hx⟩ := T.assemble (fun g => (y.val g).val)
      (fun r g i => by
        have h := y.property (galAxis K r) g
        rw [port_on] at h
        rw [h]
        exact step A k j n q r i _)
      (fun g => contains A k j n q _)
    exact ⟨x, Subtype.ext (funext fun g => Subtype.ext (funext (hx g)))⟩

def describe :
    (Out M A k).ρVC q ≃ᵣ coind (port K) ((letters k j n).amp (A.ρVC q)) :=
  .ofLinearEquiv (.ofBijective _ (bij A k j n q)) (rowMap A k j n q).comm

lemma signal :
    Signal (Out M A k) (Out M A k).euler q (ensemble A (letters k j n) q).ρ := by
  have h : Signal _ _ _ ((Out M A k).ρVC q) :=
    ⟨⟨.id _,fun _ _ e => e⟩, (Out M A k).eulerCompatible.eq_frobPoly (ℓ := q)⟩
  exact h.change (describe A k j n q).symm

lemma track {F : Type} [Field F] [NumberField F] (Y : AV F)
    (y : (Y.res ℚ).Isogenous (Out M A k)) :
    Track A (letters k j n) Y.spec.euler where
  perm := smooth k j n
  weight := Subgroup.isOpen_of_mem_nhds (g:=1) _ (Eventually.of_forall fun _ => rfl)
  mon := by
    let := Places.canonical F
    rw [Y.spec_euler]
    apply monitor _ Y.eulerCompatible.good (Out M A k)
    rw [← Y.res_euler ℚ, y.euler_eq]
    exact Eventually.of_forall fun _ _ => signal A k j n _

lemma full :
    Track A (letters .full j n) (A.spec.over M).euler :=
  track A .full j n (A.bc (algebraMap K M))
    (.of_iso (Towers.collapse M A).symm)

lemma kernel :
    Track A (letters .kernel j n) (A.spec.traceKernel M).euler := by
  rw [A.spec_traceKernel M]
  exact track A .kernel j n (A.traceKernel M) (.of_iso (.refl _))

end Letters

variable {χ : ArtChar K} {j : M →ₐ[K] Ω} {d : N →ₐ[L] Ω}

omit [NumberField K] in
lemma wt_pow (ord : χ.order = ℓ) (g) : χ.wt g ^ ℓ.val = 1 := by
  rw [← ord, ArtChar.order]
  simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using congr($(pow_orderOf_eq_one χ.wt) g)

omit [NumberField K] in
lemma wt_prim (ord : χ.order = ℓ) {g} (ne : χ.wt g ≠ 1) :
    IsPrimitiveRoot (χ.wt g) ℓ.val :=
  ⟨wt_pow ord _, fun _ h => (orderOf_eq_prime (wt_pow ord _) ne).symm.dvd.trans
    (orderOf_dvd_of_pow_eq_one h)⟩

lemma cut_degree (cut : Cuts χ j) {w} (x : Prescription ℓ w χ) :
    finrank K M = ℓ := by
  obtain ⟨t,-,ne⟩ := x.active
  have p := wt_prim x.order ne
  have e (g h : K.fixingSubgroup) : move g j = move h j ↔ χ.wt g = χ.wt h := by
    rw [← (move_inj h⁻¹).eq_iff, move_left, ← move_mul, move_eq, cut,
      map_mul, χ.wt.map_inv, inv_mul_eq_one₀ (Color.nz χ.wt _), eq_comm]
  rw [← AlgHom.card K M Ω, ← Fintype.card_fin ℓ.val]
  refine (Fintype.card_of_bijective (f := fun i : Fin ℓ.val => move (t^i.val) j)
    ⟨fun i j h => ?_, fun u => ?_⟩).symm
  · refine Fin.ext (p.pow_inj i.isLt j.isLt ?_)
    simpa using (e _ _).mp h
  · obtain ⟨g,rfl⟩ := move_transitive j u
    obtain ⟨n,hn,eq⟩ := p.eq_pow_of_pow_eq_one (wt_pow x.order g)
    exact ⟨⟨n,hn⟩, (e _ _).mpr (by simpa using eq)⟩

omit [NumberField K] [NumberField M] in
lemma galois_of_char (z : K.fixingSubgroup →* ℂ)
    (h : ∀ g : K.fixingSubgroup, (g:G) ∈ (image j).fixingSubgroup ↔ z g = 1) :
    IsGalois K M := by
  have eq : j.fieldRange.fixingSubgroup = (z.comp K.fixingSubgroupEquiv.symm.toMonoidHom).ker :=
    Subgroup.ext fun g => h (K.fixingSubgroupEquiv.symm g)
  have := (InfiniteGalois.normal_iff_isGalois j.fieldRange).mp (by rw [eq]; infer_instance)
  exact IsGalois.of_algEquiv j.equivFieldRange.symm

theorem existence (χ : ArtChar K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
      (i : F →ₐ[K] Ω), Cuts χ i := by
  let S := χ.wt.ker.map K.fixingSubgroup.subtype
  have o : IsOpen (S : Set G) := K.fixingSubgroup_isOpen.isOpenMap_subtype_val _ χ.finite
  let F := IntermediateField.fixedField S
  have eq : F.fixingSubgroup = S := InfiniteGalois.fixingSubgroup_fixedField ⟨S,S.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite F).mp (by rw [eq]; exact o)
  let := NumberField.of_module_finite ℚ F
  have le : K ≤ F := by
    intro x hx
    rintro ⟨_,g,hg,rfl⟩
    exact g.property ⟨x,hx⟩
  let := inclusionAlg le
  let i : F →ₐ[K] Ω := { F.val.toRingHom with commutes' := fun _ => rfl }
  have he : image i = F := le_antisymm (by rintro _ ⟨x,rfl⟩; exact x.property)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)

  refine ⟨F,_,inferInstance,_,i, fun g => ?_⟩
  rw [he,eq]
  exact ⟨fun ⟨u,h,e⟩ => by rw [← show u = g from Subtype.ext e]; exact h, fun h => ⟨_,h,rfl⟩⟩

omit [NumberField K] [NumberField L] [NumberField M] [NumberField N] in
lemma compositum [Algebra K L] {c} (p : Along K L c) (cut : Cuts χ j) :
    conjugated c (image d) = conjugated c L ⊔ image j ↔
      ∀ h : L.fixingSubgroup, (h : G) ∈ (image d).fixingSubgroup ↔
        restrict χ p (galAxis L h) = 1 := by
  rw [← fix_inj.eq_iff, IntermediateField.fixingSubgroup_sup, Subgroup.ext_iff,
    (MulAut.conj c).surjective.forall]
  simp_rw [Subgroup.mem_inf, MulAut.conj_apply, conjugated_fix]
  have test (h : L.fixingSubgroup) :
      c * (h:G) * c⁻¹ ∈ (image j).fixingSubgroup ↔ restrict χ p (galAxis L h) = 1 := by
    obtain ⟨g,e,k⟩ := restrict_eq χ p h
    rw [← e, cut, k]
  refine ⟨fun f h => ?_, fun f h => ?_⟩
  · rw [← test, f, and_iff_right h.property]
  · have e (hh : h ∈ L.fixingSubgroup) := (f ⟨h,hh⟩).trans (test _).symm
    exact ⟨fun a => ⟨fixing_le a,(e (fixing_le a)).mp a⟩,fun ⟨hh,a⟩ => (e hh).mpr a⟩

variable (A : AV K) (B : AV L)

omit [NumberField M] in
lemma field_answer (cut : Cuts χ j) (n : finrank L N = ℓ) (k : Variant) (c : G) :
    Via A B χ (letters k d n) c ↔ FieldAnswer A.spec B.spec j d c :=
  via_iff (fun p => (Letters.realizes_iff _ _ _ _).trans (compositum p cut).symm)

omit [NumberField K] [NumberField M] in
lemma cyclic (cut : Cuts χ j) (n : finrank L N = ℓ)
    (ans : ∃ c, FieldAnswer A.spec B.spec j d c) :
    IsGalois L N ∧ IsCyclic Gal(N/L) := by
  obtain ⟨c,⟨al,p,_⟩,comp⟩ := ans
  have := galois_of_char ((restrict χ p).comp (galAxis L).toMonoidHom)
    ((compositum p cut).mp comp)
  exact ⟨this, isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank L N).trans n)⟩

omit [NumberField K] [NumberField L] in
lemma size_along [Algebra K L] {c} (p : Along K L c) (onto : Function.Surjective (algebraMap K L)) :
    K = conjugated c L :=
  le_antisymm
    (fun x hx => ⟨_, (algebraMap K L ⟨x,hx⟩).property, p _⟩)
    (by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,e⟩ := onto ⟨y,hy⟩
      have z := p x
      rw [e] at z
      exact show c y ∈ K by rw [show c y = x from z]; exact x.property)

lemma size (pos : 0 < B.dim) {c} (rel : Related A.spec B.spec c)
    (le : A.spec.dim ≤ B.spec.dim) : K = conjugated c L := by
  rw [A.spec_dim, B.spec_dim] at le
  obtain ⟨al,p,h⟩ := rel
  obtain ⟨f,hf⟩ := (Points.spec_isogenous_iff _ (B.res K).toGS).mp h
  apply size_along p (Towers.onto _ B pos _)
  obtain ⟨q⟩ := (inferInstance : Nonempty Nat.Primes)
  let := padicComplex q
  have e := (hf.equivVpC q).toLinearEquiv.finrank_eq
  rw [GS.finrank_VpC, GS.finrank_VpC] at e
  exact (Nat.eq_of_mul_eq_mul_left (by decide) e).symm.le.trans le

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
