module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Optimal

/-!
# Simultaneous affine centers

We want a single dense open chart with components corresponding to all
optimal valuations. First we choose a prospective coordinate subalgebra in
the intersection of a finite family of places. We impose two constraints:

* It controls the places (which will imply its localizations at their
  centers are the place rings).
* Generically it is an open chart.

Later we will shrink around those centers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open IsLocalRing
open Filter

variable {R K A B Q : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Field Q] [Algebra R Q]
    {G : GS K}

/-- Closed under taking inverses that belong to S. -/
def Inverts (T S : Subalgebra R Q) : Prop :=
  ∀ x ∈ T, x⁻¹ ∈ S → x⁻¹ ∈ T

/-- Generates S under such inverses. -/
def Controls (W S : Subalgebra R Q) : Prop :=
  ∀ T : Subalgebra R Q, W ≤ T → Inverts T S → S ≤ T

lemma unit_of_inv_mem (j : A →ₐ[R] Q) (hj : Function.Injective j)
    {x : A} (hx : j x ≠ 0) (hinv : (j x)⁻¹ ∈ j.range) : IsUnit x := by
  obtain ⟨y,hy⟩ := hinv
  change j y = _ at hy
  exact isUnit_iff_exists_inv.mpr ⟨y,hj (by rw [map_mul,hy,mul_inv_cancel₀ hx,map_one])⟩

lemma inv_mem_of_unit (i : A →ₐ[R] Q) {x : A} (hx : IsUnit x) :
    (i x)⁻¹ ∈ i.range :=
  let ⟨y,hy⟩ := hx.exists_right_inv
  ⟨y,(inv_eq_of_mul_eq_one_right (b := i y) (by rw [← map_mul,hy,map_one])).symm⟩

lemma inverts_of_local (g : A →ₐ[R] B) [IsLocalHom g] (j : B →ₐ[R] Q)
    (hj : Function.Injective j) : Inverts (j.comp g).range j.range := by
  rintro _ ⟨x,rfl⟩ hi
  change ((j.comp g) x)⁻¹ ∈ _
  by_cases e : (j.comp g) x = 0
  · rw [e,inv_zero]; exact zero_mem _
  · exact inv_mem_of_unit _ (IsUnit.of_map g _ (unit_of_inv_mem j hj e hi))

lemma controls_loc [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (j : B →ₐ[R] Q) : Controls (j.comp (alg R A B)).range j.range := by
  rintro T ht hi _ ⟨x,rfl⟩
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj M x
  have u := IsLocalization.map_units B b
  have h (a : A) : j (algebraMap A B a) ∈ T := ht ⟨a,rfl⟩
  have := T.mul_mem (h a) (hi _ (h b) (inv_mem_of_unit j u))
  dsimp at e
  rwa [← e,map_mul,mul_inv_cancel_right₀ (u.map j).ne_zero] at this

lemma mem_range_of_mul (i : A →ₐ[R] Q) {y : A} (hy : IsUnit y) {x : Q}
    (h : i y * x ∈ i.range) : x ∈ i.range := by
  simpa only [inv_mul_cancel_left₀ (hy.map i).ne_zero] using i.range.mul_mem (inv_mem_of_unit i hy) h

variable [IsDomain R] [IsDiscreteValuationRing R]

namespace Val

variable (R) in
def cut (x : Q) : Q := (1 + varpi R Q * x ^ 2)⁻¹

variable {S : Subalgebra R Q} (h : Val S)
include h

lemma cut_good {x : Q} (hx : x ∈ S) : cut R x ∈ S ∧ cut R x ≠ 0 := by
  have hn : (1 + varpi R Q * x ^ 2) / varpi R Q ∉ S := by
    rw [add_div,one_div,mul_div_cancel_left₀ _ h.ne]
    exact fun e => h.nonunit (by simpa using S.sub_mem e (S.pow_mem hx 2))
  unfold cut
  exact ⟨by by_contra e; exact hn (by simpa using h.inv_div _ e),
    inv_ne_zero (fun e => hn (by rw [e,zero_div]; exact S.zero_mem))⟩

lemma cut_mem (x : Q) : cut R x ∈ S ∧ x * cut R x ∈ S := by
  by_cases hx : x ∈ S
  · exact ⟨(h.cut_good hx).1,S.mul_mem hx (h.cut_good hx).1⟩
  have hz : x ≠ 0 := by rintro rfl; exact hx S.zero_mem
  let y := x⁻¹ / varpi R Q
  have hxy : x * cut R x = y * cut R y := by
    unfold cut
    have hn := h.ne
    have : 1 + varpi R Q * y ^ 2 = (1 + varpi R Q * x ^ 2) / (varpi R Q * x ^ 2) := by
      unfold y; field_simp; ring
    rw [this,_root_.inv_div,div_eq_mul_inv,← mul_assoc]
    congr 1
    unfold y; field_simp
  have hy := h.inv_div x hx
  have hxc := hxy.symm ▸ S.mul_mem hy (h.cut_good hy).1
  exact ⟨by simpa only [inv_mul_cancel_left₀ hz] using S.mul_mem (h.inv_mem x hx) hxc,hxc⟩

lemma mem_of_cut {T : Subalgebra R Q} (hi : Inverts T S)
    {x : Q} (hx : x ∈ S) (hd : cut R x ∈ T) (hc : x * cut R x ∈ T) : x ∈ T := by
  have : (cut R x)⁻¹ ∈ S := by
    rw [cut,inv_inv]
    exact S.add_mem S.one_mem (S.mul_mem (S.algebraMap_mem _) (S.pow_mem hx _))
  simpa only [mul_inv_cancel_right₀ (h.cut_good hx).2] using T.mul_mem hc (hi _ hd this)

end Val

namespace Frame

open Val

variable [IsFractionRing R K] {n : ℕ} (L : FunctionField R G)

variable {ι : Type*} [Finite ι] (F : ι → Frame R G n)

/-- The first constraint. -/
lemma subalgebra :
    ∃ W : Subalgebra R L.Q, W.FG ∧ (∀ j, W ≤ (F j).place L) ∧ ∀ j, Controls W ((F j).place L) := by
  choose s hs using fun j => (F j).i_fg L
  let X := ⋃ j, (s j : Set L.Q)
  have hX : X.Finite := Set.finite_iUnion (fun _ => Finset.finite_toSet _)
  let Y := (cut R '' X) ∪ ((fun x => x * cut R x) '' X)
  have hY : Y.Finite := (hX.image _).union (hX.image _)
  refine ⟨Algebra.adjoin R Y,⟨hY.toFinset,by rw [hY.coe_toFinset]⟩,?_,?_⟩
  · intro j
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨x,_,rfl⟩ | ⟨x,_,rfl⟩)
    · exact (((F j).val L).cut_mem x).1
    · exact (((F j).val L).cut_mem x).2
  · intro j T ht hi
    refine controls_loc (F j).p.primeCompl ((F j).j L) T ?_ hi
    change ((F j).i L).range ≤ T
    rw [← hs,Algebra.adjoin_le_iff]
    intro x hx
    have hx' := (hs j).le (Algebra.subset_adjoin hx)
    have hxX : x ∈ X := Set.mem_iUnion.mpr ⟨j,hx⟩
    exact ((F j).val L).mem_of_cut hi (let ⟨a,ha⟩ := hx'; ⟨(F j).toD a,ha⟩)
      (ht (Algebra.subset_adjoin (.inl ⟨x,hxX,rfl⟩)))
      (ht (Algebra.subset_adjoin (.inr ⟨x,hxX,rfl⟩)))

lemma eventually_place (V : Frame R G n) (x : L.Q) :
    ∀ᶠ m : ℕ in atTop, varpi R L.Q ^ m * x ∈ V.place L := by
  have hd : DenseFrac (V.j L) := DenseFrac.of_comp (i := V.toD) (V.i_spec L).2
  obtain ⟨a,b,hb,e⟩ := hd x
  have : b ≠ 0 := fun h => hb (by rw [h,map_zero])
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible this V.isp.prime_at.irreducible
  refine (eventually_ge_atTop k).mono (fun m hm => ?_)
  obtain ⟨c,hc⟩ := hk.dvd.trans (pow_dvd_pow _ hm)
  apply_fun V.j L at hc
  rw [map_pow,map_varpi,map_mul] at hc
  exact ⟨a*c,by change V.j L (a*c) = _; rw [map_mul,← e,mul_assoc,← hc,mul_comm]⟩

end Frame

/-- Dense generic chart embedded in the function field. -/
structure GenericChart [IsFractionRing R K] (L : FunctionField R G) where
  T : Type
  [comm : CommRing T]
  [algebra : Algebra R T]
  [ft : Algebra.FiniteType R T]
  unit : IsUnit (varpi R T)
  i : T →ₐ[R] L.Q
  inj : Function.Injective i
  w : J R G T
  opens : w.Open
  map : J.map i w = L.eta

attribute [instance] GenericChart.comm GenericChart.algebra GenericChart.ft

variable [IsFractionRing R K] {n : ℕ} (L : FunctionField R G)

/-- We can localize the generic chart of the frame to clear any finite set. -/
lemma Frame.generic (V : Frame R G n) (W : Subalgebra R L.Q) (h : W.FG) :
    ∃ C : GenericChart L, W ≤ C.i.range := by
  let := (V.i L).toRingHom.toAlgebra
  have : IsScalarTower R V.U L.Q := .of_algebraMap_eq (fun r => ((V.i L).commutes r).symm)
  have : IsFractionRing V.U L.Q := DenseFrac.fraction (R := R) (V.i_spec L).2 (V.i_spec L).1
  obtain ⟨s,rfl⟩ := h
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors V.U) s
  let b := varpi R V.U * d
  let T := Localization.Away b
  obtain ⟨i,hi⟩ := extend_away (V.i L) b (by
    unfold b
    rw [map_mul,map_varpi]
    exact L.unit.mul (IsLocalization.map_units L.Q d))
  have hinj := lift_inj (Submonoid.powers b) i (by rw [hi]; exact (V.i_spec L).1)
  have hu : IsUnit (algebraMap V.U T b) := IsLocalization.Away.algebraMap_isUnit b
  unfold b at hu
  rw [map_mul,algebraMap_varpi,IsUnit.mul_iff] at hu
  have : Algebra.FiniteType R T := .trans (S := V.U) inferInstance inferInstance
  refine ⟨⟨T,hu.1,i,hinj,V.x.extend T,V.opens.localize (Submonoid.powers b),?_⟩,?_⟩
  · change J.map (i.comp (alg R V.U T)) V.x = _
    rw [hi,V.i_map]
  · change Algebra.adjoin R (s : Set L.Q) ≤ i.range
    rw [Algebra.adjoin_le_iff]
    intro x hx
    refine mem_range_of_mul i hu.2 ?_
    obtain ⟨a,ha⟩ := hd x hx
    rw [Algebra.smul_def] at ha
    exact ⟨algebraMap V.U T a,by
      change (i.comp (alg R V.U T)) a = (i.comp (alg R V.U T)) d * x
      rw [hi]
      exact ha⟩

omit [IsFractionRing R K] in
lemma J.Open.equiv {x : J R G A} (hx : x.Open) (e : A ≃ₐ[R] B) :
    (J.map e.toAlgHom x).Open := by
  refine hx.map _ ?_ ?_
  · intro T _ _ _ f g he
    exact AlgHom.ext (e.surjective.forall.mpr (DFunLike.congr_fun he))
  · intro C T _ _ _ _ _ i _ f g _
    exact ⟨f.comp e.symm.toAlgHom,AlgHom.ext (fun x => congrArg f (e.symm_apply_apply x))⟩

variable {L} in
lemma GenericChart.extend (C : GenericChart L)
    (W : Subalgebra R L.Q) (h : W ≤ C.i.range)
    (span : ∀ S : Subalgebra R L.Q, W ≤ S → (varpi R L.Q)⁻¹ ∈ S → C.i.range ≤ S) :
    ∃ w : J R G W, w.Open ∧ J.map W.val w = L.eta := by
  obtain ⟨u,hu⟩ := factor_range (i := W.val) C.inj (by rintro _ ⟨x,rfl⟩; exact h x.prop)
  obtain ⟨g,rfl⟩ := exists_factor C.unit u
  let j := C.i.comp g
  have hinj : Function.Injective j := lift_inj (den R W) j (by
    change Function.Injective (C.i.comp (g.comp _))
    rw [hu]
    exact Subtype.val_injective)
  have hr : C.i.range ≤ j.range := by
    apply span
    · rintro x hx
      exact ⟨_,DFunLike.congr_fun hu ⟨x,hx⟩⟩
    · simpa using inv_mem_of_unit j unit_ff
  obtain ⟨k,hk⟩ := factor_range hinj hr
  have : Function.Bijective k := by
    constructor
    · exact Function.Injective.of_comp (f := j)
        (show Function.Injective (j.comp k) from hk.symm ▸ C.inj)
    · intro x; exact ⟨g x,hinj (DFunLike.congr_fun hk (g x))⟩
  obtain ⟨w,hw⟩ := (J.map_loc (A := W)).surjective (J.map k C.w)
  refine ⟨w,J.open_of_base ?_,?_⟩
  · rw [J.extend,hw]
    exact C.opens.equiv (.ofBijective k this)
  · rw [← hu,← AlgHom.comp_assoc,J.map_comp,hw]
    change J.map (j.comp k) C.w = _
    rw [hk,C.map]

namespace Frame

variable {ι : Type*} [Finite ι] [Nonempty ι] (F : ι → Frame R G n)

/-- Both constraints. -/
lemma affine :
    ∃ W : Subalgebra R L.Q, ∃ w : J R G W,
      W.FG ∧ (∀ j, W ≤ (F j).place L) ∧ (∀ j, Controls W ((F j).place L)) ∧
      w.Open ∧ J.map W.val w = L.eta := by
  obtain ⟨U,hu,hle,hc⟩ := subalgebra L F
  obtain ⟨C,hC⟩ := (F (Classical.ofNonempty)).generic L U hu
  have : C.i.range.FG := by
    simpa using (Algebra.FiniteType.out (R := R) (A := C.T)).map C.i
  obtain ⟨s,hs⟩ := this
  have : ∀ᶠ m : ℕ in atTop, ∀ x ∈ s, ∀ j, varpi R L.Q ^ m * x ∈ (F j).place L :=
    (eventually_all_finset s).mpr (fun x _ => eventually_all.mpr (fun j => eventually_place L (F j) x))
  obtain ⟨m,hm⟩ := this.exists
  classical
  let t := s.image (varpi R L.Q ^ m * ·)
  let W := U ⊔ Algebra.adjoin R (t : Set L.Q)
  have hW : W ≤ C.i.range :=
    sup_le hC (Algebra.adjoin_le_iff.mpr (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact C.i.range.mul_mem (C.i.range.pow_mem (C.i.range.algebraMap_mem _) _)
        (hs.le (Algebra.subset_adjoin hy))))
  obtain ⟨w,hw⟩ := C.extend W hW (by
    intro S hS hi
    rw [← hs,Algebra.adjoin_le_iff]
    intro x hx
    have : varpi R L.Q ^ m * x ∈ S := (le_sup_right.trans hS) (Algebra.subset_adjoin
      (Finset.mem_image_of_mem _ hx))
    change x ∈ S
    simpa only [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero m L.unit.ne_zero)]
      using S.mul_mem (S.pow_mem hi m) this)
  refine ⟨W,w,hu.sup ⟨t,rfl⟩,fun j => sup_le (hle j) (Algebra.adjoin_le_iff.mpr ?_),
    fun j T hT => hc j T (le_sup_left.trans hT),hw⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact hm y hy j

end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
