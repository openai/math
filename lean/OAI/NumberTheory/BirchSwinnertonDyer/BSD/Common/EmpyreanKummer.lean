module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerMod

/-!
# Kummer and torsion in Selmer groups

At finite and p-primary level: compatibility with the usual finite-level
maps (`GS.kummerMod`); surjectivity onto Sha[n] and primary part of Sha;
Sel_{p∞}[pⁱ] is covered by Sel_{pⁱ}, even isomorphic when the rational
p-torsion vanishes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common

namespace CRep
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (M : CRep ℤ Γ)

lemma smul_lev_H1 (n : ℕ) (c : ((Slice.lev n).rep M).H1) : n • c = 0 := by
  cases c with
  | mk z =>
    have : n • z = 0 := Z1.ext fun σ => Subtype.ext (z σ).property
    rw [← map_nsmul, this, map_zero]

variable (p : Nat.Primes)

lemma pri_H1 [CompactSpace Γ] [DiscreteTopology M] (c : ((Slice.pri p).rep M).H1) :
    ∃ i : ℕ, p.val ^ i • c = 0 := by
  cases c with
  | mk z =>
    let := (isCompact_range z.continuous).finite_of_discrete.fintype
    have (x : Set.range z) : ∃ i : ℕ, p.val ^ i • x.val = 0 :=
      x.val.property.imp fun _ h => Subtype.ext h
    choose i hi using this
    refine ⟨Finset.univ.sup i, ?_⟩
    rw [← map_nsmul, ← H1.mk.map_zero]
    apply congrArg H1.mk
    refine Z1.ext fun σ => ?_
    let x : Set.range z := ⟨z σ, σ, rfl⟩
    exact Slice.lev_mono (pow_dvd_pow p.val
      (Finset.le_sup (f := i) (Finset.mem_univ x))) _ (hi x)

variable {p} {n : ℕ} (h : Slice.lev n ≤ .pri p)

lemma raise_pri_SES (hs : Surjective fun x : M => n • x) :
    LeftStrictSES (Slice.raise M h) (n • 𝟙 _) where
  injective _ _ h := Subtype.ext (by have := congrArg Subtype.val h; exact this)
  inducing := .of_comp (Slice.raise M h).cont continuous_subtype_val .subtypeVal
  exact x := by
    constructor
    · intro hx
      exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext y.property
  surjective y := by
    obtain ⟨k,hk⟩ := y.property
    obtain ⟨x,hx⟩ := hs y
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change n • x = y.val at hx
    have h' : n • p.val ^ k • x = 0 := by rw [smul_comm, hx]; exact hk
    obtain ⟨i,hi⟩ := h M h'
    exact ⟨i+k, by rw [pow_add, mul_smul]; exact hi⟩

lemma LeftStrictSES.H1_injective {M N P : CRep ℤ Γ} {f : M ⟶ N} {g : N ⟶ P}
    (s : LeftStrictSES f g) (h : Subsingleton P.invariants) :
    Injective f.H1 :=
  (injective_iff_map_eq_zero _).mpr fun x hx => by
    obtain ⟨y,rfl⟩ := (s.exact_connecting_right x).mp hx
    rw [h.allEq y 0, map_zero]

end CRep

lemma Slice.lev_le_pri (p : Nat.Primes) : Slice.lev p ≤ .pri p := by
  simpa only [pow_one] using Slice.pow_le_pri p 1

/-- Absence of p-torsion. -/
def NoP (A : Type) [AddCommGroup A] (p : Nat.Primes) : Prop :=
  ∀ x : A, p.val • x = 0 → x = 0

namespace NoP
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {p : Nat.Primes}

lemma injective (h : NoP A p) : Injective fun x : A => p.val • x :=
  (injective_iff_map_eq_zero (nsmulAddMonoidHom p.val : A →+ A)).mpr h

lemma pri (h : NoP A p) {x : A} (hx : x ∈ PPrimary.part A p) : x = 0 := by
  obtain ⟨i,hi⟩ := hx
  induction i with
  | zero => simpa using hi
  | succ i ih =>
    rw [pow_succ', mul_smul] at hi
    exact ih (h _ hi)

lemma lev (h : NoP A p) {n : ℕ} (hn : Slice.lev n ≤ .pri p) (x : A) (hx : n • x = 0) :
    x = 0 := h.pri (hn A hx)

lemma pri_subsingleton (h : NoP A p) : Subsingleton (PPrimary.part A p) where
  allEq x y := Subtype.ext ((h.pri x.property).trans (h.pri y.property).symm)

lemma of_pri (h : Subsingleton (PPrimary.part A p)) : NoP A p :=
  fun x hx => congrArg Subtype.val (h.allEq ⟨x, Slice.lev_le_pri p A hx⟩ 0)

lemma lev_subsingleton (h : NoP A p) : Subsingleton (ntors A p) where
  allEq x y := Subtype.ext ((h _ x.property).trans (h _ y.property).symm)

lemma of_lev (h : Subsingleton (ntors A p)) : NoP A p :=
  fun x hx => congrArg Subtype.val (h.allEq ⟨x, hx⟩ 0)

lemma of_injective (h : NoP B p) (f : A →+ B) (hf : Injective f) : NoP A p := by
  intro x hx
  apply hf
  rw [map_zero]
  exact h _ (by rw [← map_nsmul, hx, map_zero])

lemma of_free [IsAddTorsionFree A] : NoP A p :=
  fun _ hx => nsmul_right_injective p.prop.ne_zero (hx.trans (smul_zero _).symm)
end NoP

namespace GS
open CRep

variable {K : Type} [Field K] (G : GS K)

section
variable [G.LocallyFiniteType]

lemma pri_invariants [CharZero K] {p : Nat.Primes} (h : NoP (G.pts K) p) :
    Subsingleton ((Slice.pri p).rep G.galPts).invariants := by
  have (x : ((Slice.pri p).rep G.galPts).invariants) : x = 0 := by
    obtain ⟨y,hy⟩ := G.galPoint_surj x.val
      (fun σ => by have := congrArg Subtype.val (x.property σ); exact this)
    obtain ⟨i,hi⟩ := x.val.property
    refine Subtype.ext (Subtype.ext ?_)
    have : y = 0 :=
      h.pri ⟨i, G.galPoint_injective (by rw [map_nsmul, hy, hi, map_zero])⟩
    exact hy.symm.trans (by rw [this,map_zero]; rfl)
  exact ⟨fun x y => (this x).trans (this y).symm⟩

variable [NumberField K] [Places K]

lemma smul_selLev (n : ℕ) (x : G.SelLev n) : n • x = 0 :=
  Subtype.ext (smul_lev_H1 _ _ x.val)

lemma pri_selPri {p : Nat.Primes} (x : G.SelPri p) :
    ∃ i : ℕ, p.val ^ i • x = 0 :=
  (pri_H1 _ _ x.val).imp fun _ h => Subtype.ext h

def selObsLev (n : ℕ) : G.SelLev n →+ ntors G.Sha n :=
  (G.selObsSlice (.lev n)).codRestrict _ fun x =>
    ntors.mem_iff.mpr (by rw [← map_nsmul, G.smul_selLev, map_zero])

@[simp] lemma val_selObsLev (n : ℕ) (x : G.SelLev n) :
    (G.selObsLev n x).val = G.selObsSlice (.lev n) x := rfl

def selObsPri (p : Nat.Primes) : G.SelPri p →+ G.ShaPrimary p :=
  (G.selObsSlice (.pri p)).codRestrict _ fun x => by
    obtain ⟨i,hi⟩ := G.pri_selPri x
    exact ⟨i, by rw [← map_nsmul, hi, map_zero]⟩

@[simp] lemma val_selObsPri (p : Nat.Primes) (x : G.SelPri p) :
    (G.selObsPri p x).val = G.selObsSlice (.pri p) x := rfl

lemma selObsPri_zero (p : Nat.Primes) (h : NoP G.Sha p) (c : G.SelPri p) :
    G.selObsSlice (.pri p) c = 0 :=
  h.pri (G.selObsPri p c).property
end

variable [NumberField K] [Places K] [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
variable {H : GS K} [H.FiniteType] [H.IsSmooth] [H.GeomConnected]

section
variable (n : ℕ) [NeZero n]

lemma surjective_selObsLev : Surjective (G.selObsLev n) := by
  rintro ⟨z,hz⟩
  obtain ⟨c,hc⟩ := (G.kummerMod_ctors_exact n z.val).mp
    (congrArg Subtype.val (ntors.mem_iff.mp hz))
  refine ⟨⟨c,?_⟩, Subtype.ext (Subtype.ext hc)⟩
  change (G.galPts.ctorsIncl n).H1 c ∈ G.sha
  rw [hc]
  exact z.property

/-- The Kummer map into Sel. -/
def selKummer : G.pts K →+ G.SelLev n :=
  (show _ →+ ((Slice.lev n).rep G.galPts).H1 from G.kummerMod n).codRestrict _
    fun x => by
      change (G.galPts.ctorsIncl n).H1 (G.kummerMod n x) ∈ G.sha
      rw [(G.kummerMod_exact n).apply_apply_eq_zero]
      exact G.sha.zero_mem

lemma val_selKummer (x : G.pts K) : (G.selKummer n x).val = G.kummerMod n x := rfl

lemma selKummer_eq_zero (x : G.pts K) :
    G.selKummer n x = 0 ↔ ∃ y, n • y = x :=
  Subtype.ext_iff.trans (G.kummerMod_eq_zero_iff n x)

lemma exact_selKummer : Exact (G.selKummer n) (G.selObsSlice (.lev n)) := by
  intro x
  rw [Subtype.ext_iff]
  change (G.galPts.ctorsIncl n).H1 x.val = 0 ↔ _
  refine (G.kummerMod_exact n x.val).trans (exists_congr fun y => ?_)
  show (G.selKummer n y).val = x.val ↔ _
  exact Subtype.ext_iff.symm

lemma exact_selKummer_lev : Exact (G.selKummer n) (G.selObsLev n) :=
  fun x => Subtype.ext_iff.trans (G.exact_selKummer n x)

lemma onSel_selKummer (f : G ⟶ H) (x : G.pts K) :
    f.onSel (.lev n) (G.selKummer n x) = H.selKummer n (f.onPts _ x) :=
  Subtype.ext (G.kummerMod_natural n f x)

lemma selKummer_eq_mk_iff (x : G.pts K) (z : ((Slice.lev n).rep G.galPts).Z1) :
    (G.selKummer n x).val = H1.mk z ↔ ∃ t : G.galPts,
      n • t = G.galPoint x ∧ ((Slice.lev n).incl G.galPts).Z1 z = G.galPts.coboundary t :=
  (G.kummerSES n).connecting_eq_iff (G.galPointEquiv x) z

lemma selRaise_selKummer (m k : ℕ) [NeZero m] (hk : k * n = m)
    (h : Slice.lev n ≤ .lev m) (x : G.pts K) :
    G.selRaise h (G.selKummer n x) = G.selKummer m (k • x) := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (G.selKummer n x).val
  obtain ⟨t,ht,ht'⟩ := (G.selKummer_eq_mk_iff n x z).mp hz.symm
  symm
  apply Subtype.ext
  rw [val_selRaise, ← hz, Hom.H1_mk, selKummer_eq_mk_iff]
  exact ⟨t, by rw [map_nsmul, ← ht, ← mul_smul, hk], ht'⟩

variable {p : Nat.Primes} (h : Slice.lev n ≤ .pri p)

omit [Places K] in
lemma priSES : LeftStrictSES (Slice.raise G.galPts h) (n • 𝟙 _) :=
  G.galPts.raise_pri_SES h (G.kummerSES n).surjective

lemma selPri_smul_iff (x : G.SelPri p) : n • x = 0 ↔ ∃ y, G.selRaise h y = x := by
  have r := (G.priSES n h).H1_exact x.val
  rw [Hom.H1_nsmul, Hom.H1_id] at r
  refine Subtype.ext_iff.trans (r.trans ⟨?_,?_⟩)
  · rintro ⟨y,hy⟩
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    rw [mem_selSlice, ← Slice.incl_H1_raise h, hy]
    exact x.property
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩

lemma injective_selRaise_pri (ht : NoP (G.pts K) p) : Injective (G.selRaise h) :=
  fun _ _ he => Subtype.ext ((G.priSES n h).H1_injective (G.pri_invariants ht)
    (by have := congrArg Subtype.val he; exact this))

/-- Identify Sel_n with Sel_{p∞}[n] when n is p-primary and there is no
rational p-torsion. -/
def selLevEquiv (ht : NoP (G.pts K) p) : G.SelLev n ≃+ ntors (G.SelPri p) n :=
  AddEquiv.ofBijective ((G.selRaise h).codRestrict _ fun x =>
      ntors.mem_iff.mpr ((G.selPri_smul_iff n h _).mpr ⟨x, rfl⟩))
    ⟨fun _ _ he => G.injective_selRaise_pri n h ht (by have := congrArg Subtype.val he; exact this),
     fun y => by obtain ⟨x,hx⟩ := (G.selPri_smul_iff n h y.val).mp y.property; exact ⟨x, Subtype.ext hx⟩⟩

@[simp] lemma val_selLevEquiv (ht : NoP (G.pts K) p) (x : G.SelLev n) :
    (G.selLevEquiv n h ht x).val = G.selRaise h x := rfl

variable {n}

/-- Kummer class in Sel_{p∞} with denominator n, for n p-primary. -/
def kPri : G.pts K →+ G.SelPri p :=
  (G.selRaise h).comp (G.selKummer n)

lemma kPri_eq (x : G.pts K) : G.kPri h x = G.selRaise h (G.selKummer n x) := rfl

lemma onSel_kPri (f : G ⟶ H) (x : G.pts K) :
    f.onSel (.pri p) (G.kPri h x) = H.kPri h (f.onPts _ x) := by
  rw [kPri_eq, kPri_eq, onSel_selRaise, onSel_selKummer]

lemma kPri_eq_zero (ht : NoP (G.pts K) p) (x : G.pts K) :
    G.kPri h x = 0 ↔ ∃ y, n • y = x := by
  rw [kPri_eq, (G.injective_selRaise_pri n h ht).eq_iff' (map_zero _), selKummer_eq_zero]

lemma range_kPri (c : G.SelPri p) :
    n • c = 0 ∧ G.selObsSlice (.pri p) c = 0 ↔ ∃ x, G.kPri h x = c := by
  rw [G.selPri_smul_iff n h]
  constructor
  · rintro ⟨⟨y,rfl⟩,hy⟩
    rw [selObs_selRaise, G.exact_selKummer] at hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    rw [kPri_eq, selObs_selRaise, exact_selKummer]
    exact ⟨⟨_,rfl⟩, x,rfl⟩

lemma smul_kPri (x : G.pts K) : n • G.kPri h x = 0 :=
  ((G.range_kPri h _).mpr ⟨x,rfl⟩).1

lemma selObs_kPri (x : G.pts K) : G.selObsSlice (.pri p) (G.kPri h x) = 0 :=
  ((G.range_kPri h _).mpr ⟨x,rfl⟩).2

lemma kPri_mul {m : ℕ} [NeZero m] (h' : Slice.lev m ≤ .pri p) (k : ℕ)
    (hk : k * n = m) (x : G.pts K) :
    k • G.kPri h' x = G.kPri h x := by
  rw [← map_nsmul, kPri_eq, ← G.selRaise_selKummer n m k hk
    (Slice.lev_mono (by rw [← hk]; exact dvd_mul_left ..)), selRaise_trans, kPri_eq]

end

variable (p : Nat.Primes)

lemma surjective_selObsPri : Surjective (G.selObsPri p) := by
  rintro ⟨x,k,hk⟩
  obtain ⟨y,hy⟩ := G.surjective_selObsLev (p.val ^ k) ⟨x,hk⟩
  refine ⟨G.selRaise (Slice.pow_le_pri p k) y, Subtype.ext ?_⟩
  rw [val_selObsPri, selObs_selRaise]
  have := congrArg Subtype.val hy
  exact this

lemma selObsPri_kernel (c : G.SelPri p) :
    G.selObsSlice (.pri p) c = 0 ↔ ∃ k x, G.kPri (Slice.pow_le_pri p k) x = c := by
  constructor
  · obtain ⟨k,hk⟩ := G.pri_selPri c
    exact fun hc => ⟨k,(G.range_kPri _ _).mp ⟨hk,hc⟩⟩
  · rintro ⟨k,x,rfl⟩
    exact G.selObs_kPri ..

lemma selObsPri_div (k : ℕ) (c : G.SelPri p) (hc : G.selObsSlice (.pri p) c = 0) :
    ∃ d, G.selObsSlice (.pri p) d = 0 ∧ p.val ^ k • d = c := by
  obtain ⟨i,x,rfl⟩ := (G.selObsPri_kernel p c).mp hc
  exact ⟨G.kPri (Slice.pow_le_pri p (k+i)) x, G.selObs_kPri ..,
    G.kPri_mul _ _ _ (pow_add ..).symm _⟩

lemma selPri_div (h : NoP G.Sha p) (k : ℕ) (c : G.SelPri p) :
    ∃ d, p.val ^ k • d = c := by
  obtain ⟨d,_,hd⟩ := G.selObsPri_div p k c (G.selObsPri_zero p h c)
  exact ⟨d,hd⟩

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
