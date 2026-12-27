module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Statements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Devissage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Raw Stable Common _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {C : P4.Context}

structure Start (C : P4.Context) : Prop extends Output C where
  base {p S} (D : Sheet C) {J} (h : Ready C J)
      (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M) :
    IsIso ((rational S).alpha D J M 0) ∧ Mono ((rational S).alpha D J M 1)
  one {p S} (D : Sheet C) {J} (h : Ready C J)
      (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M) :
    ∃ T, ∃ s : S ⊆ T, Epi ((rational T).alpha D J (inflateRep s M) 1)
  seed {p S} (D : Sheet C) {J} (h : Ready C J)
      (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M) (h₃ : ⟨3, by decide⟩ ∈ S)
      (hc : Nat.card M.obj = p.val) (triv : ∀ g x, M.obj.ρ g x = x) :
    Epi ((rational S).alpha D J M 1) ∧ Mono ((rational S).alpha D J M 2)

/-- Stable compact comparison in chosen characteristic. -/
structure Compact (C : P4.Context) (p : Nat.Primes) : Prop where
  iso {S} (D : Sheet C) {J i} (h : Ready C J) (bound : i < (J.card : ℤ))
      (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M) (hi : 0 ≤ i) :
    IsIso ((rational S).alpha D J M i)

variable {S T : Finset Nat.Primes} {p : Nat.Primes} {D : Sheet C}
  {J : Finset ℝ} {M : FRep (GalS ℚ S)}

lemma primary {M : FRep (GalS ℚ S)} (hp : p ∈ S) (h₂ : dyad ∈ S)
    (k : KilledBy p M.obj) : PrimaryAt p M :=
  ⟨hp,h₂,k.admissible (.prime (Finset.mem_singleton_self p))⟩

lemma primary_induction (P : FRep (GalS ℚ S) → Prop)
    (pk : ∀ M, PrimaryAt p M → KilledBy p M.obj → P M)
    (pe : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C},
      FRep.SES f g → P A → P C → P B)
    (hm : PrimaryAt p M) : P M := by
  refine CRep.devissage (P := fun Y _ _ _ => P (FRep.of Y)) ?_ ?_ ?_ hm.primary
  · intro Y _ _ h s
    exact pk _ ⟨hm.mem,hm.two,h⟩ fun _ => Subsingleton.elim _ _
  · intro Y _ _ h q hq
    obtain rfl := Finset.mem_singleton.mp hq
    exact pk (FRep.of Y) ⟨hm.mem,hm.two,h⟩
  · intro A B C _ _ _ _ _ _ _ _ f g e a c _
    exact pe (f := ⟨f⟩) (g := ⟨g⟩) (FRep.ses_iff_strict.mpr e) a c

lemma mu_inflate {n : ℕ} (hn : SupportedOn S n) (s : S ⊆ T) :
    inflateRep s (mu hn) = mu (hn.mono s) := by
  refine (ObjectProperty.FullSubcategory.mk.injEq ..).mpr ((CRep.mk.injEq ..).mpr
    ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, heq_of_eq ?_⟩)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective ℚ T g
  rfl

/-! ## Detection in degree two -/

local notation:max "ar" M:max => CRep.Hc (ObjectProperty.FullSubcategory.obj M) (Atlas.ref (rational S))
local notation:max "geo" M:max => HomologicalComplex.homology (Atlas.compact (rational S) D J M)
local notation "α" => Atlas.alpha (rational S) D J

lemma ar_fin (hm : PrimaryAt p M) (i : ℤ) : Finite (ar M i) :=
  M.obj.finite_Hc _ hm.admissible _

lemma ar_len (hm : PrimaryAt p M) (i : ℤ) : FinLen (D.PW.obj (ar M i)) :=
  letI := ar_fin hm i; D.finite_PW _

/-- The arithmetic connecting maps after wiring jointly detect degree two. -/
lemma detect_ar (hm : PrimaryAt p M) (k : KilledBy p M.obj)
    (x : El (D.PW.obj (ar M 2)))
    (h : ∀ (X : FRep (GalS ℚ S)) (_ : KilledBy p X.obj)
      (f : mu₁ hm.mem ⟶ X) (g : X ⟶ M) (e : FRep.SES f g),
      ap (D.PW.map (e.strict.δc (rational S).ref 2)) x = 0) :
    x = 0 := by
  have := ar_fin hm 2
  apply zero_of_relations
  intro y hy
  by_contra ne
  obtain ⟨X,xf,xd,xk,f,g,e,d⟩ := M.obj.detected_two _ (.prime hm.mem) k y ne
  exact d (hy _ (h (FRep.of X) xk ⟨f⟩ ⟨g⟩ (FRep.ses_iff_strict.mpr e)))

lemma mono_two (hm : PrimaryAt p M) (k : KilledBy p M.obj)
    (h : Mono (α (mu₁ hm.mem) 3)) : Mono (α M 2) := by
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  apply detect_ar hm k
  intro X _ f g e
  rw [show (3 : ℤ) = 2+1 by decide] at h
  apply injective_ap (α (mu₁ hm.mem) (2+1))
  rw [← ap_comp, ← Atlas.alpha_δ _ _ _ e, ap_comp, hx, map_zero, map_zero]

/-! ## Defect zero -/

def clearAt (D : Sheet C) (J : Finset ℝ) (M : FRep (GalS ℚ S)) (i : ℤ) : Prop :=
  Epi ((rational S).alpha D J M i) ∧ Mono ((rational S).alpha D J M (i+1))

lemma clearAt.zero {i} (h : clearAt D J M i) : defect D J M i = 0 := by
  obtain ⟨h₁,h₂⟩ := h
  rw [defect, D.nlen_of_isZero (isZero_cokernel_of_epi _),
    D.nlen_of_isZero (isZero_kernel_of_mono _), add_zero]

lemma clearAt.exts {i} {A B C' : FRep (GalS ℚ S)} {f : A ⟶ B} {g : B ⟶ C'}
    (e : FRep.SES f g)
    (h : clearAt D J A i) (k : clearAt D J C' i) : clearAt D J B i :=
  let e' := (rational S).compact_isSES D J e
  ⟨ExactPair.four_epi
    ((e.strict.exactc₂ (rational S).ref i).map D.PW)
    ((e.strict.exactc₃ _ i).map D.PW)
    (e'.exact₂ i) (e'.exact₃ i)
    _ _ _ _
    ((rational S).alpha_naturality D J f i)
    ((rational S).alpha_naturality D J g i)
    ((rational S).alpha_δ D J e i)
    h.1 k.1 h.2,
   ExactPair.four_mono
    ((e.strict.exactc₁ (rational S).ref i).map D.PW)
    ((e.strict.exactc₂ _ (i+1)).map D.PW)
    (e'.exact₁ i) (e'.exact₂ (i+1))
    _ _ _ _
    ((rational S).alpha_δ D J e i)
    ((rational S).alpha_naturality D J f _)
    ((rational S).alpha_naturality D J g _)
    k.1 h.2 k.2⟩

lemma clearAt_iff {i j} (e : i+1 = j) :
    clearAt D J M i ↔ Epi (α M i) ∧ Mono (α M j) := by cases e; rfl

lemma clearAt_of (e : Epi (α M 1)) (m : Mono (α M 2)) : clearAt D J M 1 :=
  (clearAt_iff (j := 2) rfl).mpr ⟨e,m⟩

/-! ## Using stability

By omitting axes we can use the stable-range results right through
degree (#axes − 1), in particular in low degrees with just five active
axes.
-/

lemma larger_room (live : (J : Set ℝ) ⊆ C.model.axes) (i : ℤ) :
    ∃ K, Room C K i ∧ J ⊆ K :=
  let ⟨K,h⟩ := exists_room C i
  ⟨K ∪ J,h.union live,Finset.subset_union_right⟩

private lemma defect_omit {K : Finset ℝ} (r : Ready C J) (s : J ⊆ K)
    (live : (K : Set ℝ) ⊆ C.model.axes) (i : ℤ) (hi : i ≤ 3) :
    defect D J M i = defect D K M i := by
  have := r.size
  have := (rational_partitions S).isIso_compactOmit D s live M i (by omega)
  have := (rational_partitions S).isIso_compactOmit D s live M (i+1) (by omega)
  exact congrArg₂ (· + ·)
    (D.nlen_iso (cokernelIsoOfEq ((rational S).alpha_omit D s M i).symm ≪≫
      cokernelCompIsIso ..))
    (D.nlen_iso (kernelIsoOfEq ((rational S).alpha_omit D s M (i+1)).symm ≪≫
      kernelCompMono ..))

namespace Start
variable (cc : Start C) (D)
include cc

lemma finiteLow (r : Ready C J) {i} (hi' : i ≤ 4) (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M)
    (hi : 0 ≤ i) :
    FinLen (geo M i) := by
  obtain ⟨K,k,s⟩ := larger_room r.live i
  have := (rational_partitions S).isIso_compactOmit D s k.live M i (by have := r.size; omega)
  exact (cc.finite D k M hm hi).iso
    (asIso (HomologicalComplex.homologyMap ((rational S).compactOmit D s M) i))

lemma sharpHigh (r : Ready C J) (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M)
    {i : ℤ} (hi : 3 ≤ i) (hi' : i < J.card) :
    Epi (α M i) := by
  obtain ⟨K,k,s⟩ := larger_room r.live i
  have := (rational_partitions S).isIso_compactOmit D s k.live M i hi'
  have := cc.high D k M hm hi
  rw [← (rational S).alpha_omit D s M i]
  infer_instance

lemma stableLow (E : Sheet C) {J'} (h : Ready C J) (h' : Ready C J')
    (s : S ⊆ T) (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M)
    (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 2) :
    defect D J M i = defect E J' (inflateRep s M) i := by
  obtain ⟨K,k,b⟩ := larger_room h.live 0
  obtain ⟨K',k',b'⟩ := larger_room h'.live 0
  rw [defect_omit h b k.live i (by omega), defect_omit h' b' k'.live i (by omega)]
  exact cc.stable D E k k' s M hm i hi hi'

lemma eulerLow (h : Ready C J) (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M) :
    defect D J M 0 - defect D J M 1 + defect D J M 2 = 0 := by
  obtain ⟨K,k,s⟩ := larger_room h.live 0
  rw [defect_omit h s k.live 0 (by decide),defect_omit h s k.live 1 (by decide),
    defect_omit h s k.live 2 (by decide)]
  exact cc.euler D k M hm

lemma clean (hr : Ready C J) (hm : PrimaryAt p M)
    {i} (hi : 0 ≤ i) (hi' : i ≤ 2) (h : defect D J M i = 0) : clearAt D J M i := by
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (D.nlen_nonneg _) (D.nlen_nonneg _)).mp h
  exact ⟨(D.nlen_cokernel_eq_zero _ (ar_len hm i)
    (cc.finiteLow D hr (by omega) M hm hi)).mp h₁,
    (D.nlen_kernel_eq_zero _ (ar_len hm (i+1))
      (cc.finiteLow D hr (by omega) M hm (by omega))).mp h₂⟩

lemma zero (hr : Ready C J) (hm : PrimaryAt p M) : defect D J M 0 = 0 := by
  obtain ⟨h,k⟩ := cc.base D hr M hm
  apply clearAt.zero
  exact (clearAt_iff (j := 1) rfl).mpr ⟨inferInstance,k⟩

lemma one_two (hr : Ready C J) (hm : PrimaryAt p M) :
    defect D J M 1 = defect D J M 2 := by
  have h := cc.eulerLow D hr M hm
  rwa [cc.zero D hr hm, zero_sub, neg_add_eq_zero] at h

lemma satisfy {i} (hr : Ready C J) (bound : i < (J.card : ℤ)) (hm : PrimaryAt p M)
    (hi : 0 ≤ i) (h : clearAt D J M 1) : IsIso (α M i) := by
  have h₂ := cc.clean D hr hm (i := 2) (by decide) le_rfl
    ((cc.one_two D hr hm).symm.trans h.zero)
  obtain ⟨a,m⟩ := cc.base D hr M hm
  by_cases h0 : i = 0
  · subst i; exact a
  rw [isIso_iff_mono_and_epi]
  by_cases h1 : i = 1
  · subst i; exact ⟨m,h.1⟩
  by_cases h2 : i = 2
  · subst i; exact ⟨((clearAt_iff (j := 2) rfl).mp h).2,h₂.1⟩
  refine ⟨?_,cc.sharpHigh D hr M hm (by omega) bound⟩
  by_cases h3 : i = 3
  · subst i; exact ((clearAt_iff (j := 3) rfl).mp h₂).2
  have := M.obj.subsingleton_Hc (rational S).ref hm.admissible i (by
    rw [Set.mem_Icc]; omega)
  have z : IsZero (ar M i) := ModuleCat.isZero_iff_subsingleton.mpr this
  exact (D.PW.map_isZero z).mono _

theorem criterion (h : ∀ {S} (D : Sheet C) {J}, Ready C J →
    ∀ (hp : p ∈ S), dyad ∈ S → Mono ((rational S).alpha D J (mu₁ hp) 3)) :
    Compact C p := by
  constructor
  intro S D J i hr bound M hm hi
  apply cc.satisfy D hr bound hm hi
  refine primary_induction (fun M => clearAt D J M 1) ?_ clearAt.exts hm
  intro M hm k
  obtain ⟨T,s,epi⟩ := cc.one D hr M hm
  apply cc.clean D hr hm (by decide) (by decide)
  rw [cc.stableLow D D hr hr s M hm 1 (by decide) (by decide)]
  exact (clearAt_of epi (mono_two (hm.inflate s) k
    (h D hr _ (s hm.two)))).zero

lemma mu_stable_one (E : Sheet C) {J'} (hr : Ready C J) (hr' : Ready C J')
    (hp : p ∈ S) (hd : dyad ∈ S) (hp' : p ∈ T) (hd' : dyad ∈ T)
    {n : ℕ} (hn : SupportedOn {p} n) (hs : SupportedOn S n) (ht : SupportedOn T n) :
    defect D J (mu hs) 1 = defect E J' (mu ht) 1 := by
  rw [cc.stableLow D D hr hr (Finset.subset_union_left (s₂ := T))
        _ (primary_mu hs hn hp hd) 1 (by decide) (by decide),
      cc.stableLow E D hr' hr (Finset.subset_union_right (s₁ := S))
        _ (primary_mu ht hn hp' hd') 1 (by decide) (by decide),
      mu_inflate, mu_inflate]

/-! ## Compact comparison with trivial coefficients -/

lemma iso_trivial_prime {i} (hr : Ready C J) (bound : i < (J.card : ℤ)) (hd : dyad ∈ S)
    (hp : p ∈ S) (hc : Nat.card M.obj = p.val)
    (triv : ∀ g x, M.obj.ρ g x = x) :
    IsIso (α M i) := by
  rcases le_total i 0 with h | h
  · exact (rational_partitions S).isIso_alpha_nonpos D J M h
  have hm : PrimaryAt p M :=
    primary hp hd (hc ▸ KilledBy.card M.obj)
  apply cc.satisfy D hr bound hm h
  apply cc.clean D hr hm (by decide) (by decide)
  let q : Nat.Primes := ⟨3, by decide⟩
  have e := Finset.subset_insert q S
  rw [cc.stableLow D D hr hr e M hm 1 (by decide) (by decide)]
  obtain ⟨a, b⟩ := cc.seed D hr _ (hm.inflate e) (Finset.mem_insert_self ..) hc
    (fun _ _ => triv _ _)
  exact (clearAt_of a b).zero

-- Sharpen by omission.
lemma trivial_prime (live : (J : Set ℝ) ⊆ C.model.axes)
    (hd : dyad ∈ S) (hp : p ∈ S) (hc : Nat.card M.obj = p.val)
    (triv : ∀ g x, M.obj.ρ g x = x) : Attains J.card (α M) := by
  obtain ⟨K,r,e⟩ := larger_room live J.card
  have ready' := ready (r.low (by decide))
  rw [← funext ((rational S).alpha_omit D e M)]
  have u := rational_partitions S
  exact (Attains.of_isIso (fun _ l => cc.iso_trivial_prime D ready'
    (by have := r.le; omega) hd hp hc triv)).comp
    ⟨u.isIso_compactOmit D e r.live M, u.mono_compactOmit D e r.live M⟩

omit cc in
lemma attains_iff_clear {n : ℤ} : Attains n (α M) ↔ ∀ i < n, clearAt D J M i := by
  constructor
  · intro h i hi
    have := h.iso i hi
    exact ⟨inferInstance, h.mono _ (by omega)⟩
  · intro h
    have m i (hi : i ≤ n) : Mono (α M i) :=
      ((clearAt_iff (j := i) (sub_add_cancel i 1)).mp (h _ (by omega))).2
    exact ⟨fun i l => (isIso_iff_mono_and_epi _).mpr ⟨m i l.le, (h i l).1⟩, m⟩

omit cc in
private lemma null (z : Nat.card M.obj = 1) (i : ℤ) : IsIso (α M i) := by
  have : Subsingleton M.obj := KilledBy.subsingleton (z ▸ KilledBy.card M.obj)
  have hm : IsZero M := (IsZero.iff_id_eq_zero M).mpr
    ((finiteRep _).hom_ext (CRep.hom_ext fun _ => Subsingleton.elim _ _))
  exact IsZero.isIso
    (D.PW.map_isZero ((CRep.HcFunctor ℤ S (rational S).ref i).map_isZero
      ((FRep.incl _).map_isZero hm)))
    ((HomologicalComplex.homologyFunctor _ _ i).map_isZero
      (((rational S).compactFunctor D J).map_isZero hm)) _

omit cc in
private lemma peel {k : ℕ} (p : Nat.Primes)
    (hc : Nat.card M.obj = p.val * k) (triv : ∀ g x, M.obj.ρ g x = x) :
    ∃ (A B : FRep (GalS ℚ S)) (f : A ⟶ M) (g : M ⟶ B),
      FRep.SES f g ∧ Nat.card A.obj = p.val ∧ (∀ g y, A.obj.ρ g y = y) ∧
        Nat.card B.obj = k ∧ (∀ g y, B.obj.ρ g y = y) := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p ⟨k,hc⟩
  let U : Submodule ℤ M.obj := {
    AddSubgroup.zmultiples x with
    smul_mem' := by
      intro n y hy
      rw [← Int.cast_id (n := n), Int.cast_smul_eq_zsmul]
      exact AddSubgroup.zsmul_mem _ hy _
  }
  have c : Nat.card U = p.val := (Nat.card_zmultiples x).trans hx
  have u : M.obj.Stable U := by intro g y hy; change M.obj.ρ g y ∈ U; rw [triv]; exact hy
  let A := FRep.of (M.obj.subrep U u)
  have := CRep.finite_quotient U u
  have := CRep.discrete_quotient U u
  let B := FRep.of (M.obj.quotient U u)
  refine ⟨A, B, ⟨CRep.subtype U u⟩, ⟨CRep.mkQ U u⟩,
    FRep.ses_iff_strict.mpr (CRep.strictSES_quotient U u),
    c, fun g y => Subtype.ext (triv g y.val), ?_, ?_⟩
  · change Nat.card (M.obj ⧸ U) = k
    apply mul_left_cancel₀ p.prop.ne_zero
    rw [← hc, ← c, ← Submodule.card_eq_card_quotient_mul_card]
  · intro g y
    obtain ⟨x,rfl⟩ := CRep.surjective_mkQ U u y
    exact congrArg (CRep.mkQ U u) (triv g x)

theorem trivial (live : (J : Set ℝ) ⊆ C.model.axes) (hd : dyad ∈ S)
    (hm : Admissible S M.obj) (triv : ∀ g x, M.obj.ρ g x = x) :
    Attains J.card (α M) := by
  rw [attains_iff_clear D]
  intro i hi
  refine hm.supported.induction (P := fun n => ∀ {M : FRep (GalS ℚ S)}, Nat.card M.obj = n →
    (∀ g x, M.obj.ρ g x = x) → clearAt D J M i) ?_ ?_ rfl triv
  · intro A z _
    have h := null (J := J) D z i
    have k := null (J := J) D z (i+1)
    exact ⟨inferInstance, inferInstance⟩
  · intro p k hp _ ih M e t
    obtain ⟨A, B, f, g, s, a, at_, b, bt⟩ := peel p e t
    exact clearAt.exts s
      ((attains_iff_clear D).mp (cc.trivial_prime D live hd hp a at_) i hi) (ih b bt)

omit cc in
-- The Galois action fixes both square roots of unity because 1 and −1 are rational.
private lemma triv_two (hd : dyad ∈ S) (g x) : (mu₁ hd).obj.ρ g x = x := by
  obtain ⟨a, rfl⟩ := GalRam.proj_surjective ℚ S g
  apply muRep.ext
  change muRep.val ((muRep ℚ 2).ρ a x) = muRep.val x
  rw [muRep.val_ρ]
  rcases sq_eq_one_iff.mp (muRep.pow_val x) with e|e <;> simp [e]

lemma trivial_two (hr : Ready C J) (hd : dyad ∈ S) :
    Attains J.card (α (mu₁ hd)) :=
  cc.trivial D hr.live hd (primary_mu₁ hd hd).admissible (triv_two hd)

lemma dyad_zero (hr : Ready C J) (hd : dyad ∈ S) :
    defect D J (mu₁ hd) 1 = 0 :=
  ((attains_iff_clear D).mp (cc.trivial_two D hr hd) _ (by have := hr.size; omega)).zero

theorem two : Compact C dyad :=
  cc.criterion fun D _ hr hd _ =>
    (cc.trivial_two D hr hd).mono _ (by have := hr.size; omega)

/-! ## The baseline -/

local notation "src" => Atlas.uSrc (rational S)
local notation "ua" => Atlas.uAr (rational S)
local notation "u" => Atlas.u (rational S) D J

omit cc in
lemma usrc_fin (M : FRep (GalS ℚ S)) (i) : Finite (src M i) :=
  have (v : SFPlace ℚ S) := CRep.finite_H_place v.toSPlace.val
    (M.obj.loc (rational S).ref v.toSPlace) i
  inferInstanceAs (Finite ((v : SFPlace ℚ S) →
    (M.obj.loc (rational S).ref v.toSPlace).H i))

omit cc in
lemma usrc_len (M : FRep (GalS ℚ S)) (i) : FinLen (D.PW.obj (src M i)) :=
  letI := usrc_fin M i; D.finite_PW _

lemma finite_u (hr : Ready C J) (hm : PrimaryAt p M) :
    FinLen (cokernel (u M 0)) ∧ FinLen (kernel (u M 1)) :=
  ⟨(usrc_len D M 0).cokernel _ (cc.finiteLow D hr (by decide) M hm (by decide)),
   (usrc_len D M 1).kernel _ (cc.finiteLow D hr (by decide) M hm (by decide))⟩

lemma plus_left (hr : Ready C J) (hm : PrimaryAt p M)
    {i j} (e : i+1 = j) (lo : 0 ≤ j) (hi : j ≤ 4) (m : Mono (α M j)) :
    D.nlen (cokernel (u M i)) =
      D.nlen (cokernel (D.PW.map (ua M i))) + D.nlen (cokernel (α M j)) := by
  subst j
  exact D.nlen_cokernel_comp_mono _ (α M (i+1)) (usrc_len D M i)
    (ar_len hm _) (cc.finiteLow D hr hi M hm lo)

lemma plus_T (hr : Ready C J) (hm : PrimaryAt p M) (e : Epi (ua M 1)) :
    (rational S).T D J M =
      (D.nlen (cokernel (D.PW.map (ua M 0))) + D.nlen (kernel (D.PW.map (ua M 1)))) +
        defect D J M 1 := by
  have L := cc.plus_left D hr hm (i := 0) (j := 1) rfl (by decide) (by decide)
    (cc.base D hr M hm).2
  have R : D.nlen (kernel (u M 1)) =
      D.nlen (kernel (D.PW.map (ua M 1))) + D.nlen (kernel (α M (1+1))) :=
    D.nlen_kernel_epi_comp (D.PW.map (ua M 1)) _ (usrc_len D M 1)
      (ar_len hm _) (cc.finiteLow D hr (by decide) M hm (by decide))
  rw [Atlas.T, L, R, defect, add_add_add_comm]

omit cc in
lemma log_rule {a b n k : ℕ} (h : a * b = n ^ k) (hn : n ≠ 0) :
    Real.log a + Real.log b = k * Real.log n := by
  have nz : (a : ℝ) * b ≠ 0 := by
    rw [← Nat.cast_mul,h]; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hn)
  rw [← Real.log_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
      ← Nat.cast_mul,h,Nat.cast_pow,Real.log_pow]

theorem baseline (hr : Ready C J) {n : ℕ} (hn : SupportedOn S n)
    (hm : PrimaryAt p (mu hn)) :
    (rational S).T D J (mu hn) = S.card * Real.log n + defect D J (mu hn) 1 := by
  have e : Epi (ua (mu hn) 1) :=
    (ModuleCat.epi_iff_surjective _).mpr (muS.surjective_toCompactFin_one hn _)
  have := ar_fin hm (0+1)
  have := usrc_fin (mu hn) 1
  rw [cc.plus_T D hr hm e, D.nlen_cokernel_PW, D.nlen_kernel_PW]
  exact congrArg (· + _) (log_rule (muS.baseline hn (rational S).ref) hn.ne_zero)

theorem dyad_T (hr : Ready C J) (hd : dyad ∈ S) :
    (rational S).T D J (mu₁ hd) = S.card * Real.log 2 := by
  have h := cc.baseline D hr _ (primary_mu₁ hd hd)
  change _ = _ + defect _ _ (mu₁ hd) _ at h
  rw [cc.dyad_zero D hr hd, add_zero] at h
  simpa [dyad] using h

/-! ## From high powers to exponent one -/

def loss (D : Sheet C) (J : Finset ℝ) (M : FRep (GalS ℚ S)) : ℝ :=
  D.nlen (kernel ((rational S).alpha D J M 3))

omit cc in
lemma ker_le {i j} (e : i+1 = j) : D.nlen (kernel (α M j)) ≤ defect D J M i := by
  subst j; exact le_add_of_nonneg_left (D.nlen_nonneg _)

lemma loss_mono (hr : Ready C J) (hm : PrimaryAt p M) :
    loss D J M ≤ defect D J M 1 :=
  (ker_le D (i := 2) (j := 3) rfl).trans (cc.one_two D hr hm).symm.le

lemma loss_add (hr : Ready C J) {n : ℕ} (hn : SupportedOn S n)
    (hm : PrimaryAt p (mu hn)) :
    Real.log n = loss D J (mu hn) + D.nlen (geo (mu hn) 3) := by
  have := cc.sharpHigh D hr _ hm le_rfl (by have := hr.size; omega)
  have := ar_fin hm 3
  have e := D.nlen_of_epi (α (mu hn) 3) (ar_len hm _) (cc.finiteLow D hr (by decide) _ hm (by decide))
  have card : Nat.card (ar (mu hn) 3) = n := muS.card_Hc_three hn (rational S).ref
  rwa [D.nlen_PW,card] at e

lemma geo_le (hr : Ready C J) {A B C' : FRep (GalS ℚ S)}
    (a : PrimaryAt p A) (b : PrimaryAt p B) (c : PrimaryAt p C')
    {f : A ⟶ B} {g : B ⟶ C'} (e : FRep.SES f g) :
    D.nlen (geo B 3) ≤ D.nlen (geo A 3) + D.nlen (geo C' 3) :=
  have h : (3 : ℤ) ≤ 4 := by decide
  D.nlen_exact_le (((rational S).compact_isSES D J e).exact₂ 3).exact
    (cc.finiteLow D hr h _ a (by decide)) (cc.finiteLow D hr h _ b (by decide))
    (cc.finiteLow D hr h _ c (by decide))

lemma loss_mul (hr : Ready C J) {m n k : ℕ} (e : k = m*n)
    {hm : SupportedOn S m} {hn : SupportedOn S n} {hk : SupportedOn S k}
    (am : PrimaryAt p (mu hm)) (an : PrimaryAt p (mu hn)) (ak : PrimaryAt p (mu hk)) :
    loss D J (mu hm) + loss D J (mu hn) ≤ loss D J (mu hk) := by
  subst k
  have geo_le' := cc.geo_le D hr am ak an (f := ⟨muS.inclusion ℚ _ hk (dvd_mul_right _ _)⟩)
    (g := ⟨muS.power ℚ hk⟩) (FRep.ses_iff_strict.mpr (muS.strictSES_power ℚ hk))
  have l := cc.loss_add D hr _ ak
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm.ne_zero) (Nat.cast_ne_zero.mpr hn.ne_zero),
    cc.loss_add D hr _ am, cc.loss_add D hr _ an, add_add_add_comm] at l
  exact (le_of_add_le_add_right (l.le.trans (add_le_add le_rfl geo_le')))

lemma loss_pow (hr : Ready C J) (hp : p ∈ S) (hd : dyad ∈ S) (a : ℕ) :
    a * loss D J (mu₁ hp) ≤ loss D J (muPower hp a) := by
  induction a with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact D.nlen_nonneg _
  | succ a ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add ih le_rfl).trans (cc.loss_mul D hr (pow_succ p.val a)
      (primary_muPower hp hd a) (primary_mu₁ hp hd) (primary_muPower hp hd _))

lemma loss_bound (hr : Ready C J) (hp : p ∈ S) (hd : dyad ∈ S)
    (bound : Bound C p) : loss D J (mu₁ hp) = 0 := by
  have l : 0 < Real.log p.val :=
    Real.log_pos (by exact_mod_cast p.property.one_lt)
  refine le_antisymm (le_of_forall_pos_le_add fun ε εpos => ?_) (D.nlen_nonneg _)
  obtain ⟨T,E,K,a,hp',hd',hr',ha,small⟩ := bound _ (div_pos εpos l)
  have lt : defect E K (muPower hp' a) 1 ≤
      ε / Real.log p.val * Real.log (↑(p.val ^ a) : ℝ) := by
    have t := cc.baseline E hr' _ (primary_muPower hp' hd' a)
    rw [add_mul] at small
    exact le_of_add_le_add_left (t.symm.le.trans small)
  rw [zero_add, ← mul_le_mul_iff_right₀ (show (0 : ℝ) < a by exact_mod_cast ha)]
  apply (cc.loss_pow D hr hp hd a).trans
  apply (cc.loss_mono D hr (primary_muPower hp hd a)).trans
  apply le_trans ((cc.mu_stable_one D E hr hr' hp hd hp' hd'
    (.pow (.prime (Finset.mem_singleton_self _)) a) _ _).le.trans lt)
  rw [Nat.cast_pow, Real.log_pow, mul_left_comm, div_mul_cancel₀ _ l.ne']

theorem of_bound (bound : Bound C p) : Compact C p :=
  cc.criterion fun D _ hr hp hd =>
    have hm := primary_mu₁ hp hd
    (D.nlen_kernel_eq_zero _ (ar_len hm _)
      (cc.finiteLow D hr (by decide) _ hm (by decide))).mp
      (cc.loss_bound D hr hp hd bound)

end Start

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
