module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Algebraic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.FieldClose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Controlled division towers

Over any level extending the field of definition and unramified away
from a specified set, build normal fields splitting torsion and the
Sha cocycle; record a degree **multiple**, not just an upper bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed

open Common P2
namespace Tower

variable {X : Surface}

abbrev T (X : Surface) (n : ℕ) := ntors X.Pt n

variable {n : ℕ}

lemma card (hn : n ≠ 0) (X : Surface) : Nat.card (T X n) = n ^ (2 * X.g) := by
  have : NeZero (n : Qbar) := ⟨Nat.cast_ne_zero.mpr hn⟩
  exact X.A.card_ntors _ n

lemma finite (hn : n ≠ 0) (X : Surface) : Finite (T X n) :=
  Nat.finite_of_card_ne_zero ((card hn X) ▸ pow_ne_zero _ hn)

lemma divisible (hn : n ≠ 0) (x : X.Pt) : ∃ y, n • y = x := by
  have : NeZero (n : Qbar) := ⟨Nat.cast_ne_zero.mpr hn⟩
  exact X.A.surjective_nsmul _ n x

/-- A level built so far is always clear over the test set S. -/
structure Clear (X : Surface) (S : Set Nat.Primes) (F : Level) : Prop where
  le : X.K ≤ F
  good : ∀ q ∈ S, X.Good q
  unram : ∀ q ∈ S, ∀ u : Above q, u.inertia ≤ Gal F

variable {F : Level} {S : Set Nat.Primes}

def Fixes (F : Level) (P : Gal X.K → Prop) :=
  ∀ σ, σ.val ∈ Gal F → P σ

abbrev Clear.inc (h : Clear X S F) : Gal F →* Gal X.K :=
  Subgroup.inclusion (Gal.antitone h.le)

def Reaches (S : Set Nat.Primes) (F : Level) (P : Gal X.K → Prop) (d : ℕ) :=
  ∃ L : Level, Clear X S L ∧ F ≤ L ∧ Fixes L P ∧ L.degree ∣ d * F.degree

/-- A general construction step. -/
lemma reach (h : Clear X S F) (P : Gal X.K → Prop)
    (hop : IsOpen {σ | P σ})
    (hconj : ∀ τ σ, σ.val ∈ Gal F → P σ → P (τ * σ * τ⁻¹))
    (hi : ∀ q ∈ S, ∀ (u : Above q) σ, σ.val ∈ u.inertia → P σ)
    {G : Type} [Group G] [Finite G] (f : Gal F →* G)
    (hf : ∀ σ, f σ = 1 ↔ P (h.inc σ)) :
    Reaches S F P (Nat.card G ^ X.K.degree) := by
  have hopen : IsOpen (f.ker : Set (Gal F)) := by
    have : (f.ker : Set (Gal F)) = h.inc ⁻¹' {σ | P σ} := Set.ext hf
    rw [this]
    exact hop.preimage (continuous_subtype_val.subtype_mk _)
  obtain ⟨L, hL, hd, hg, hfix⟩ := Gal.action X.K f hopen (by
    intro τ hτ σ hσ
    exact (hf _).mpr (hconj ⟨τ,hτ⟩ (h.inc σ) σ.property ((hf _).mp hσ)))
  refine ⟨L, ⟨h.le.trans hL, h.good, ?_⟩, hL, ?_, hd⟩
  · intro q hq u σ hσ
    apply (hg ⟨σ,h.unram _ hq u hσ⟩).mpr
    intro τ
    apply (hf _).mpr
    apply hi q hq (τ • u)
    change τ * σ * τ⁻¹ ∈ _
    simpa [u.mem_inertia_smul, ← mul_assoc]
  · intro σ hs
    exact (hf ⟨_,Gal.antitone hL hs⟩).mp (hfix _ hs)

/-- Predicate on the Galois group: fixing n-torsion. -/
def Split (X : Surface) (n : ℕ) (σ : Gal X.K) :=
  ∀ x : X.Pt, n • x = 0 → X.act σ x = x

lemma split_mono {σ} (h : Split X n σ) {m : ℕ} (hm : m ∣ n) : Split X m σ :=
  fun x hx => h x (by obtain ⟨d,rfl⟩ := hm; rw [mul_comm, mul_smul, hx, smul_zero])

lemma reach_split (h : Clear X S F) (hn : n ≠ 0)
    (hs : ∀ q ∈ S, ¬ q.val ∣ n)
    {G : Type} [Group G] [Finite G] (f : Gal F →* G)
    (hf : ∀ σ, f σ = 1 ↔ Split X n (h.inc σ)) :
    Reaches S F (Split X n) (Nat.card G ^ X.K.degree) := by
  refine reach h _ ?_ ?_ ?_ f hf
  · have : {σ | Split X n σ} = ⋂ x : T X n, {σ | X.act σ x = x} := by
      ext σ
      rw [Set.mem_iInter]
      exact ⟨fun h x => h _ x.property, fun h x hx => h ⟨x,hx⟩⟩
    rw [this]
    have := finite hn X
    exact isOpen_iInter_of_finite fun x => X.locallyConstant_act x.val {x.val}
  · intro τ σ _ hσ x hx
    rw [mul_assoc, X.act_mul, X.act_mul, hσ _ (by rw [← map_nsmul, hx, map_zero]),
      X.act_act_inv]
  · intro q hq u σ hσ x hx
    exact (h.good q hq).inertia_fix hσ (hs q hq) (by rw [hx, map_zero])

def baseCost (X : Surface) (n : ℕ) := Nat.card (Equiv.Perm (T X n)) ^ X.K.degree

lemma baseCost_pos (X : Surface) (hn : n ≠ 0) : 0 < baseCost X n :=
  have := finite hn X
  pow_pos Nat.card_pos _

lemma first (h : Clear X S F) (hn : n ≠ 0)
    (hs : ∀ q ∈ S, ¬ q.val ∣ n) :
    Reaches S F (Split X n) (baseCost X n) := by
  have := finite hn X
  let f : Gal X.K →* Equiv.Perm (T X n) :=
    { toFun := fun σ =>
        { toFun := ntors.map n (X.act σ)
          invFun := ntors.map n (X.act σ⁻¹)
          left_inv := fun _ => Subtype.ext (X.act_inv_act ..)
          right_inv := fun _ => Subtype.ext (X.act_act_inv ..) }
      map_one' := Equiv.ext fun _ => Subtype.ext (X.act_one _)
      map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext (X.act_mul ..) }
  refine reach_split h hn hs (f.comp h.inc) (fun σ => ⟨?_,?_⟩)
  · exact fun he x hx => congrArg Subtype.val (congrArg (· (⟨x,hx⟩ : T X n)) he)
  · exact fun hp => Equiv.ext fun x => Subtype.ext (hp x x.property)

/-- Successive-layer exponent paid per step. -/
def rate (X : Surface) (n : ℕ) := ((2*X.g) * n^(2*X.g)) * X.K.degree

lemma step (h : Clear X S F) {m : ℕ} (hm : m ≠ 0) (hnm : n ∣ m)
    (hs : ∀ q ∈ S, ¬ q.val ∣ n*m) (hprev : Fixes F (Split X m)) :
    Reaches S F (Split X (n*m)) (n ^ rate X n) := by
  have hn := ne_zero_of_dvd_ne_zero hm hnm
  have := finite hn X
  choose w hw using (fun x : T X n => divisible hm x.val)
  have hwn (x) : (n*m) • w x = 0 := by rw [mul_smul, hw]; exact x.property
  let g (σ : Gal F) (x : T X n) : T X n :=
    ⟨X.act (h.inc σ) (w x) - w x, by
      rw [ntors.mem_iff, smul_sub, ← map_nsmul, sub_eq_zero]
      exact hprev _ σ.property _ (by rw [← mul_smul, mul_comm, hwn])⟩
  let f : Gal F →* Multiplicative (T X n → T X n) :=
    { toFun := fun σ => Multiplicative.ofAdd (g σ)
      map_one' := by
        apply Multiplicative.toAdd.injective
        exact funext fun x => Subtype.ext (show _ - _ = 0 from sub_eq_zero.mpr (X.act_one _))
      map_mul' := fun σ τ => by
        apply Multiplicative.toAdd.injective
        refine funext fun x => Subtype.ext ?_
        change X.act (h.inc (σ*τ)) (w x) - w x =
          (X.act (h.inc σ) _ - _) + (X.act (h.inc τ) _ - _)
        have he := split_mono (hprev (h.inc σ) σ.property) hnm _ (g τ x).property
        change X.act _ (_ - _) = X.act (h.inc τ) _ - _ at he
        rw [map_mul, X.act_mul, ← he, map_sub]
        abel }
  have e : Nat.card (Multiplicative (T X n → T X n)) ^ X.K.degree = n ^ rate X n := by
    change Nat.card (T X n → T X n) ^ _ = _
    rw [Nat.card_fun, card hn, rate, ← pow_mul, ← pow_mul, ← mul_assoc (2*X.g)]
  rw [← e]
  refine reach_split h (mul_ne_zero hn hm) hs f (fun σ => ⟨?_,?_⟩)
  · intro he y hy
    let x : T X n := ⟨m • y, by rwa [ntors.mem_iff, ← mul_smul]⟩
    have hw' : X.act (h.inc σ) (w x) = w x :=
      sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrArg Multiplicative.toAdd he) x))
    have hd := hprev (h.inc σ) σ.property (y - w x) (by rw [smul_sub, hw]; exact sub_self _)
    rwa [map_sub, hw', sub_left_inj] at hd
  · intro he
    apply Multiplicative.toAdd.injective
    exact funext fun x => Subtype.ext (sub_eq_zero.mpr (he _ (hwn x)))

lemma split_tower (h : Clear X S F) (hn : n ≠ 0) (hs : ∀ q ∈ S, ¬ q.val ∣ n) (a : ℕ) :
    Reaches S F (Split X (n^a)) (baseCost X n * (n^a)^(rate X n)) := by
  induction a with
  | zero =>
    rw [pow_zero]
    refine ⟨F,h,le_rfl,fun _ _ x hx => ?_,dvd_mul_left _ _⟩
    rw [one_smul] at hx
    rw [hx, map_zero]
  | succ a ih =>
    by_cases ha : a = 0
    · subst a
      rw [pow_one]
      obtain ⟨L,hL,hle,hfix,hd⟩ := first h hn hs
      exact ⟨L,hL,hle,hfix, hd.trans (mul_dvd_mul_right (dvd_mul_right ..) _)⟩
    obtain ⟨M,hM,hle,hfix,hd⟩ := ih
    obtain ⟨L,hL,hle',hf',hd'⟩ := step hM (pow_ne_zero a hn) (dvd_pow_self _ ha)
      (by rw [← pow_succ']; exact fun q hq h => hs q hq (q.property.dvd_of_dvd_pow h))
      hfix
    rw [pow_succ']
    refine ⟨L,hL,hle.trans hle',hf', ?_⟩
    rw [mul_pow, mul_left_comm, mul_assoc]
    exact hd'.trans (mul_dvd_mul_left _ hd)

/-- Pay for splitting the cocycle itself after torsion is rational. -/
lemma net (h : Clear X S F) (d : Net X n) (hn : n ≠ 0)
    (hs : ∀ q ∈ S, ¬ q.val ∣ n) (hprev : Fixes F (Split X n)) :
    Reaches S F (fun σ => d.c σ = 0) (n^(2*X.g*X.K.degree)) := by
  have := finite hn X
  let f : Gal F →* Multiplicative (T X n) :=
    { toFun := fun σ => Multiplicative.ofAdd ⟨d.c (h.inc σ), d.tors _⟩
      map_one' := Multiplicative.toAdd.injective (Subtype.ext d.one)
      map_mul' := fun σ τ => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change d.c (h.inc (σ*τ)) = d.c (h.inc σ) + d.c (h.inc τ)
        rw [map_mul, d.mul, hprev _ σ.property _ (d.tors _), add_comm] }
  rw [pow_mul, ← card hn X]
  refine reach (G := Multiplicative (T X n)) h (fun σ => d.c σ = 0)
    (d.cont {0}) ?_ ?_ f (fun σ => ⟨?_,?_⟩)
  · intro τ σ hs' hz
    rw [mul_assoc, d.mul, d.mul, hz, add_zero, hprev _ hs' _ (d.tors _),
      ← d.mul, mul_inv_cancel, d.one]
  · intro q hq u σ hσ
    exact d.inertia (h.good q hq) (hs q hq) _ _ hσ
  · exact fun e => congrArg Subtype.val (congrArg Multiplicative.toAdd e)
  · exact fun e => Multiplicative.toAdd.injective (Subtype.ext e)

variable (X)

/-- Constants independent of exponents. -/
def fixed (K : Level) (p : ℕ) := baseCost X 2 * K.degree * baseCost X p
def slope (p : ℕ) := rate X p + 2 * X.g * X.K.degree

lemma fixed_pos (K : Level) (hp : n ≠ 0) : 0 < fixed X K n :=
  mul_pos (mul_pos (baseCost_pos X (by decide)) K.degree_pos) (baseCost_pos X hp)

variable {X}

lemma pair (h : Clear X S F) (a : ℕ) (h2 : ∀ q ∈ S, ¬ q.val ∣ 2)
    (hn : n ≠ 0) (hs : ∀ q ∈ S, ¬ q.val ∣ n)
    (b : ℕ) (d : Net X (n^b)) :
    ∃ E L : Level, F ≤ E ∧ E ≤ L ∧ Clear X S L ∧
      Fixes E (Split X (2^a)) ∧
      Fixes L (fun σ => d.c σ = 0) ∧
      (∀ σ, X.Over L.toIntermediateField (d.c σ)) ∧
      E.degree ∣ fixed X F n * (2^a)^(rate X 2) ∧
      L.degree ∣ fixed X F n * (2^a)^(rate X 2) * (n^b)^(slope X n) := by
  obtain ⟨E,hE,fe,he,de⟩ := split_tower h (by decide) h2 a
  obtain ⟨J,hJ,ej,hj,dj⟩ := split_tower hE hn hs b
  obtain ⟨L,hL,jl,hl,dl⟩ := net hJ d (pow_ne_zero _ hn)
    (fun q hq hh => hs q hq (q.property.dvd_of_dvd_pow hh)) hj
  refine ⟨E,L,fe,ej.trans jl,hL,he,hl,fun σ τ hτ =>
    hj _ (Gal.antitone jl hτ) _ (d.tors σ), ?_, ?_⟩
  · apply de.trans
    refine ⟨baseCost X n, ?_⟩
    unfold fixed
    ac_rfl
  · have hh := dl.trans (mul_dvd_mul_left _ (dj.trans (mul_dvd_mul_left _ de)))
    rw [slope, fixed, pow_add]
    apply hh.trans
    exact dvd_of_eq (by ac_rfl)

lemma roots_level (K : Level) (hn : n ≠ 0) :
    ∃ F : Level, K ≤ F ∧ ∀ x : Qbar, x^n = 1 → x ∈ F.toIntermediateField := by
  let T := Polynomial.nthRootsFinset n (1 : Qbar)
  let E := adjoinTuple K.toIntermediateField (fun x : T => x.val)
  obtain ⟨F,hf⟩ := exists_ge_level E
  exact ⟨F, adjoinTuple.le.trans hf,
    fun x hx => hf (adjoinTuple.mem (x := fun x : T => x.val) ⟨x, (Polynomial.mem_nthRootsFinset
      (Nat.pos_of_ne_zero hn) _).mpr hx⟩)⟩

/-- The level L is detected by subfields of bounded relative degree over F. -/
structure Cover (F L : Level) (B : ℕ) : Prop where
  le : F ≤ L
  detect : ∀ σ ∉ Gal L, ∃ J : Subgroup GQ,
    Gal L ≤ J ∧ J ≤ Gal F ∧ J.relIndex (Gal F) ≤ B ∧ σ ∉ J

def Powers (J : Subgroup GQ) (q : Nat.Primes) (a : ℕ) :=
  ∀ u : Above q, ∀ σ ∈ u.inertia, σ^a ∈ J

lemma normal_closure {ι : Type*} [Finite ι] [Nonempty ι]
    (E : ι → IntermediateField ℚ Qbar) [∀ i, FiniteDimensional ℚ (E i)]
    (h : ∀ i, F.toIntermediateField ≤ E i) {B : ℕ}
    (hb : ∀ i, Module.finrank ℚ (E i) ≤ Module.finrank ℚ F * B) :
    ∃ L : Level, (∀ i, E i ≤ L.toIntermediateField) ∧ Cover F L B ∧
      ∀ q a, (∀ i, Powers (E i).fixingSubgroup q a) → Powers (Gal L) q a := by
  let J := ⨅ i, (E i).fixingSubgroup
  have hop : IsOpen (J : Set GQ) := by
    unfold J
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => (E i).fixingSubgroup_isOpen
  obtain ⟨L,hle,he⟩ := Gal.exists_core F J hop
    (iInf_le_of_le (Classical.ofNonempty) (fixing_le.mpr (h _)))
  have hi (i) : Gal L ≤ (E i).fixingSubgroup :=
    he.le.trans (J.normalCore_le.trans (iInf_le _ i))
  refine ⟨L, fun i => fixing_le.mp (hi i), ⟨hle, ?_⟩, ?_⟩
  · intro σ hs
    rw [he] at hs
    change ¬ ∀ τ : GQ, τ * σ * τ⁻¹ ∈ J at hs
    simp only [J, Subgroup.mem_iInf] at hs
    push Not at hs
    obtain ⟨τ,i,hτ⟩ := hs
    let c := (MulAut.conj τ).toMonoidHom
    have e : (Gal F).map c = Gal F := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact Gal.conj_mem F hy _
      · intro hx
        exact ⟨_, Gal.conj_mem F hx τ⁻¹, by change τ * _ * _ = _; group⟩
    refine ⟨(E i).fixingSubgroup.comap c, ?_, ?_, ?_, hτ⟩
    · exact fun _ h => hi i (Gal.conj_mem L h τ)
    · intro x hx
      have := Gal.conj_mem F (fixing_le.mpr (h i) hx) τ⁻¹
      rwa [show τ⁻¹ * c x * τ⁻¹⁻¹ = x by change τ⁻¹ * (τ * x * τ⁻¹) * τ⁻¹⁻¹ = x; group] at this
    · rw [Subgroup.relIndex_comap, e]
      exact (Nat.mul_le_mul_left_iff F.degree_pos).mp
        ((finrank_eq_relIndex (h i)).symm.trans_le (hb i))
  · intro q a he' u σ hs
    rw [he]
    intro τ
    refine Subgroup.mem_iInf.mpr (fun i => ?_)
    rw [← conj_pow]
    exact he' i (τ • u) _ (u.mem_inertia_smul.mpr (by simpa [← mul_assoc]))

variable {L : Level} {B : ℕ}

/-- Testing on any local group, one can detect movement with an index
factorization. The second factor is paid by relative-degree bound;
the first actually divides the base degree (normality). -/
lemma Cover.moves (h : Cover F L B) {G : Type*} [Group G]
    (φ : G →* L.G) {σ : G} (hs : φ σ ≠ 1) :
    ∃ J : Subgroup G, σ ∉ J ∧ ∃ d e, J.index = d * e ∧ d ∣ F.degree ∧ e ≤ B := by
  obtain ⟨τ,hτ⟩ := L.surjective_res (φ σ)
  obtain ⟨K,hK,hF,hd,hτ'⟩ := h.detect τ (by rwa [mem_gal_iff, hτ])
  have hK' : L.res.ker ≤ K := L.ker_res.le.trans hK
  have hF' := hK'.trans hF
  let U := K.map L.res
  let V := (Gal F).map L.res
  let J := U.comap φ
  let H := V.comap φ
  have : V.Normal := (Gal.normal F).map _ L.surjective_res
  refine ⟨J, fun hj => hτ' ?_, H.index, J.relIndex H, ?_, ?_, ?_⟩
  · rw [← Subgroup.comap_map_eq_self hK', Subgroup.mem_comap, hτ]
    exact hj
  · rw [mul_comm, Subgroup.relIndex_mul_index]
    exact Subgroup.comap_mono (Subgroup.map_mono hF)
  · have : V.index = F.degree := by
      rw [Subgroup.index_map, sup_eq_left.mpr hF', Gal.index,
        (MonoidHom.range_eq_top.mpr L.surjective_res), Subgroup.index_top, mul_one]
    rw [← this, Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal ..
  · have : U.relIndex V ≤ B := by
      rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hK', sup_eq_left.mpr hF']
      exact hd
    rw [Subgroup.relIndex_comap]
    exact (Subgroup.relIndex_le_of_le_right (Subgroup.map_comap_le _ _)
      (show U.relIndex V ≠ 0 from (Nat.card_pos (α := V ⧸ U.subgroupOf V)).ne')).trans this

lemma cover_self (F : Level) : Cover F F 1 :=
  ⟨le_rfl, fun _ h => ⟨_,le_rfl,le_rfl,by simp,h⟩⟩

lemma point_degree (hn : n ≠ 0) {E : IntermediateField ℚ Qbar}
    [FiniteDimensional ℚ E] (he : X.K.toIntermediateField ≤ E)
    (x : X.Pt) (hx : X.Over E (n • x)) :
    Module.finrank ℚ (X.adjoinPoint E x) ≤ Module.finrank ℚ E * n^(2*X.g) := by
  have := finite hn X
  let f := fun y : T X n => y.val + x
  have hi : Function.Injective f := fun _ _ eq => Subtype.ext (add_right_cancel eq)
  rw [← card hn X, ← Set.ncard_range_of_injective hi]
  apply Surface.degree_le he (Set.finite_range f)
  intro σ hs
  refine ⟨⟨X.act σ x - x, ?_⟩, sub_add_cancel _ _⟩
  rw [ntors.mem_iff, smul_sub, ← map_nsmul, hx _ hs, sub_self]

/-- Adjoin the given division points and pass to normal closure. -/
lemma point_closure {ι : Type*} [Finite ι] [Nonempty ι]
    (x : ι → X.Pt) (E : ι → IntermediateField ℚ Qbar)
    [∀ i, FiniteDimensional ℚ (E i)] (hn : n ≠ 0)
    (hx : ∀ i, X.Over (E i) (n • x i))
    (h0 : X.K ≤ F) (h : ∀ i, F.toIntermediateField ≤ E i)
    (hb : ∀ i, Module.finrank ℚ (E i) ≤ Module.finrank ℚ F * B) :
    ∃ L : Level, (∀ i, E i ≤ L.toIntermediateField) ∧
      (∀ i, X.Over L.toIntermediateField (x i)) ∧
      Cover F L (B * n^(2*X.g)) ∧
      ∀ q, X.Good q → ¬ q.val ∣ n →
        ∀ a, (∀ i, Powers (E i).fixingSubgroup q a) → Powers (Gal L) q a := by
  have he (i) : X.K.toIntermediateField ≤ E i := (Level.le_iff.mp h0).trans (h i)
  obtain ⟨L,hL,hc,hp⟩ := normal_closure (F := F) (B := B * n^(2*X.g))
    (fun i => X.adjoinPoint (E i) (x i)) (fun i => (h i).trans Surface.le_adjoinPoint)
    (fun i => (point_degree hn (he i) _ (hx i)).trans
      ((Nat.mul_le_mul_right _ (hb i)).trans_eq (mul_assoc ..)))
  refine ⟨L,fun i => Surface.le_adjoinPoint.trans (hL i),
    fun i => Surface.over_adjoinPoint.mono (hL i),hc, ?_⟩
  intro q g hq a ha
  apply hp
  intro i u σ hs
  have hsa := ha i u σ hs
  let τ : Gal X.K := ⟨σ^a, fixing_le.mpr (he i) hsa⟩
  exact (Surface.fixing_adjoinPoint (σ := τ)).mpr
    ⟨hsa, g.inertia_fix (σ := τ) (pow_mem hs a) hq (hx i τ hsa)⟩

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
