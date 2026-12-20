module
public import OAI.NumberTheory.BSD.C02.Model.CrossFacts
public import OAI.NumberTheory.BSD.C02.Model.MatrixFacts
import OAI.NumberTheory.BSD.C02.Model.SlotAlgebra
import OAI.NumberTheory.BSD.C02.Model.BoxProof
import OAI.NumberTheory.RankCircuits.Rectangle.Local.Axes
import OAI.NumberTheory.RankCircuits.Rectangle.Local.Interpolate
import OAI.NumberTheory.RankCircuits.Spindle.Prism
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Compatibility results for slot lattices
-/

noncomputable section
set_option autoImplicit false

/-!
## Slot crossings and splitting

We prove `CrossFacts`. The algebra takes place in a single prism.
Crucially, for a tint we can work with the branch over its own
subfield: the cluster formula identifies its extension with the
whole block. Thus top-field ramification need not be considered
in the tinted crossing.
-/

namespace OAI.NumberTheory.BSD.C02

open RankCircuits RankCircuits.WPrism

variable {p : Nat.Primes} {F K : NF} {v : K.Pl}

/-! ### Branch contact -/

namespace BranchPacket

variable {w : FinEmb F p} {P : RingPrism p} (B : BranchPacket P w)
  {j j' : Shift P.J} {n : ℕ}

private lemma contact_all (h : n ≤ P.e j) (h' : n ≤ P.e j') :
    B.block j' .univ ∈ box (B.block j .univ) (P.uC F ^ n) := by
  have hp : (p.val : P.C F) ∈ box (B.block j .univ) (P.uC F ^ n) := by
    refine box_mono dvd_rfl (pow_dvd_pow _ h) ?_
    rw [← block_switch]
    exact box_right _ _
  obtain ⟨a, b, _, _, e⟩ := P.Xi_eq j'
  rw [B.block_univ j', e, map_sub, map_mul, map_mul, map_natCast, map_pow]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hp)
    (Ideal.mul_mem_right _ _ (box_of_dvd_right _ (pow_dvd_pow (P.uC F) h')))

private lemma box_factor (σ τ : F.Gal) (ne : j ≠ j') :
    box (B.factor j σ) (B.factor j' τ) =
    box (B.factor j σ) (P.uC F ^ B.c (j, σ) (j', τ)) :=
  B.bp.box_beta (fun e => ne (congrArg Prod.fst e))

private lemma c_lt (hu : Unram F p) (σ : F.Gal) (hlt : j < j')
    {i : ℤ} (e : j'.val = j.val + i) :
    B.c (j, σ) (j', frobeniusAt w ^ i * σ) = P.e j' := by
  have h : j.val < j'.val := hlt
  have a : i = (i.toNat : ℤ) := by omega
  rw [a, zpow_natCast]
  exact B.bp.c_unram_lt hu hlt _ (by rwa [← a]) σ

private lemma contact_factor (hu : Unram F p) (σ : F.Gal)
    (h : n ≤ P.e j) (h' : n ≤ P.e j') {i : ℤ} (e : j'.val = j.val - i) :
    B.factor j' (frobeniusAt w ^ (-i) * σ) ∈ box (B.factor j σ) (P.uC F ^ n) := by
  obtain rfl | ne := eq_or_ne j j'
  · rw [show i = 0 by omega, neg_zero, zpow_zero, one_mul]
    exact box_left _ _
  have m : n ≤ B.c (j, σ) (j', frobeniusAt w ^ (-i) * σ) := by
    rcases ne.lt_or_gt with lt | gt
    · rwa [B.c_lt hu σ lt (i := -i) e]
    · have t := B.c_lt hu (frobeniusAt w ^ (-i) * σ) gt (i := i) (by omega)
      rw [show frobeniusAt w ^ i * (frobeniusAt w ^ (-i) * σ) = σ by
        rw [zpow_neg, mul_inv_cancel_left]] at t
      rwa [c_symm, t]
  refine box_mono dvd_rfl (pow_dvd_pow _ m) ?_
  rw [← B.box_factor _ _ ne]
  exact box_right _ _

end BranchPacket

namespace SimPrism

variable (S : SimPrism v) (leF : F ≤ K) (hu : Unram F v.1)

include hu

private lemma contact_cluster (σ : F.Gal) {j j' : Shift S.J} {n : ℕ}
    (h : n ≤ S.e j) (h' : n ≤ S.e j') {i : ℤ} (e : j'.val = j.val - i) :
    (S.packet le_rfl).block j'
        (clusterColors leF (frobeniusAt (v.restrict leF).2 ^ (-i) * σ)) ∈
      box ((S.packet le_rfl).block j (clusterColors leF σ)) (S.uC K ^ n) := by
  rw [← S.inclC_factor, ← S.inclC_factor]
  obtain ⟨a, b, g⟩ := mem_box.mp ((S.packet leF).contact_factor hu σ h h' e)
  rw [g, map_add, map_mul, map_mul, map_pow, RingPrism.inclC_u]
  exact mem_box.mpr ⟨_, _, rfl⟩

private lemma cop_cluster {σ τ : F.Gal} (ne : σ ≠ τ) (j : Shift S.J) :
    IsCoprime ((S.packet le_rfl).block j (clusterColors leF σ))
      ((S.packet le_rfl).block j (clusterColors leF τ)) := by
  rw [← S.inclC_factor, ← S.inclC_factor]
  apply IsCoprime.map
  exact (S.packet leF).bp.cop_beta (fun e => ne (congrArg Prod.snd e))
    ((S.packet leF).bp.c_unram hu j σ τ)

private lemma cop_block (j : Shift S.J) {A A' : Finset K.Gal}
    (apart : ∀ σ ∈ A, ∀ τ ∈ A', NF.res leF σ ≠ NF.res leF τ) :
    IsCoprime ((S.packet le_rfl).block j A) ((S.packet le_rfl).block j A') := by
  refine IsCoprime.prod_left fun σ hσ => IsCoprime.prod_right fun τ hτ => ?_
  have d (η : K.Gal) : (S.packet le_rfl).factor j η ∣
      (S.packet le_rfl).block j (clusterColors leF (NF.res leF η)) :=
    (S.packet le_rfl).factor_dvd j ((mem_cluster ..).mpr rfl)
  exact ((S.cop_cluster leF hu (apart σ hσ τ hτ) j).of_isCoprime_of_dvd_left
    (d σ)).of_isCoprime_of_dvd_right (d τ)

end SimPrism

/-! ### Splitting -/

namespace CrossProof

open Tower

variable {R : Type} [CommRing R] {ι : Type}

private lemma split_box (s₀ : Finset ι) (f : ι → R) (u : R) (J : Ideal R)
    (h : ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → IsCoprime (f i) (f j)) :
    box (∏ i ∈ s₀, f i) u ⊔ J = s₀.inf (fun i => box (f i) u ⊔ J) := by
  let I := Ideal.span {u} ⊔ J
  let φ := Ideal.Quotient.mk I
  have test (x y : R) : y ∈ box x u ⊔ J ↔ φ x ∣ φ y := by
    rw [box, Ideal.span_insert, sup_assoc, sup_comm]
    change y ∈ I ⊔ Ideal.span {x} ↔ _
    rw [← Ideal.comap_map_quotientMk, Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
  ext x
  simp only [Submodule.mem_finsetInf, test, map_prod]
  constructor
  · exact fun d i hi => (Finset.dvd_prod_of_mem _ hi).trans d
  · exact Finset.prod_dvd_of_coprime (fun i hi j hj ne => (h i hi j hj ne).map φ)

variable (T : Tower v) (leF : F ≤ K) {s : Scale}

private lemma split_slot (hu : Unram F v.1)
    (X : Coord s) (k : ℕ) (B : Box) (D : ℝ) (A : Finset K.Gal)
    (s₀ : Finset ι) (a : ι → Finset K.Gal)
    (union : ∀ σ, σ ∈ A ↔ ∃ i ∈ s₀, σ ∈ a i)
    (apart : ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ σ ∈ a i, ∀ τ ∈ a j,
      NF.res leF σ ≠ NF.res leF τ) :
    T.slot le_rfl X k B A D =
      s₀.inf (fun i => T.slot le_rfl X k B (a i) D) := by
  classical
  refine (T.staged_slot ..).eq (.finset_inf (fun i => T.staged_slot ..) s₀)
    (.of_forall fun n c => ?_)
  by_cases h : T.Lit B.band c
  · obtain ⟨j, hj⟩ := h
    have dis : (s₀ : Set ι).PairwiseDisjoint a :=
      fun i hi k hk ne => Finset.disjoint_left.mpr fun _ hx hy =>
        apart i hi k hk ne _ hx _ hy rfl
    have e : (T.packet n le_rfl).block j A =
        ∏ i ∈ s₀, (T.packet n le_rfl).block j (a i) := by
      rw [show A = s₀.biUnion a from Finset.ext fun σ => (union σ).trans Finset.mem_biUnion.symm]
      exact Finset.prod_biUnion dis
    simp only [T.slotBox_eq le_rfl B _ D hj]
    rw [e, ← Finset.prod_pow]
    exact split_box _ _ _ _ fun i hi m hm ne =>
      ((T.sim n).cop_block leF hu j (apart i hi m hm ne)).pow
  · rw [T.slotBox_top le_rfl B A D h, top_sup_eq]
    symm
    refine top_unique (Finset.le_inf fun i _ => ?_)
    rw [T.slotBox_top le_rfl B (a i) D h, top_sup_eq]

/-! ### Crossing -/

private lemma cross (X : Coord s) (k : ℕ)
    (A A' : Finset F.Gal) (B C : Box) (D : ℝ) (i : ℤ)
    (hb : C.band = B.band.shift (i * Real.log v.1.val))
    (hd : D ≤ (C.h - B.h) * Real.log v.1.val * min B.band.lower C.band.lower)
    (contact : ∀ n (j j' : T.Idx n) m,
      m ≤ (T.P n).e j → m ≤ (T.P n).e j' → j'.val = j.val - i →
      (T.packet n leF).block j' A' ∈ box ((T.packet n leF).block j A) ((T.P n).uC F ^ m)) :
    T.slot leF X k C A' D ≤ T.slot leF X k B A D := by
  rcases le_or_gt D 0 with hD|hD
  · rw [T.slot_top_of_nonpos leF B _ _ _ _ hD]
    exact le_top
  have hp : 0 < Real.log v.1.val := Real.log_pos (by exact_mod_cast v.1.property.one_lt)
  have hq := (pos_of_mul_pos_left (hD.trans_le hd)
    (le_min B.band.lower_pos.le C.band.lower_pos.le)).le
  have hh : B.h ≤ C.h :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hq hp)
  have hB := T.cross_layers B.band B.pos.le hh
    (hd.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hq))
  have hC := T.cross_layers C.band B.pos.le hh
    (hd.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hq))
  apply T.slot_le_of_box
  filter_upwards [hB, hC, T.eventually_active_le C.band] with n hB hC hc c
  by_cases h : T.Lit B.band c
  · obtain ⟨j, hj⟩ := h
    have l : Active v.1 C.band (j.val - i) (c.left v.1) := hb.symm ▸ hj.shift i
    let j' : T.Idx n := ⟨_, hc c _ l⟩
    rw [T.slotBox_eq leF B A D hj, T.slotBox_eq leF C A' D (j := j') l]
    refine box_le (power_box
      (contact n j j' _ (min_le_left ..) (min_le_right ..) rfl) (thick_mono hh n) ?_)
      (box_right _ _)
    rcases min_choice ((T.P n).e j) ((T.P n).e j') with e | e
    · rw [e]; exact hB c j hj
    · rw [e]; exact hC c j' l
  · rw [T.slotBox_top leF B A D h]
    exact le_top

end CrossProof

public theorem crossFacts : CrossFacts where
  slot_cross T leF _ X k B C D i hb hd :=
    CrossProof.cross T leF X k _ _ B C D i hb hd fun n _ _ _ h h' _ =>
      (T.packet n leF).contact_all h h'
  slot_cross_tint T leF hu _ X k σ B C D i hb hd :=
    CrossProof.cross T le_rfl X k _ _ B C D i hb hd fun n _ _ _ h h' e =>
      (T.sim n).contact_cluster leF hu σ h h' e
  slot_split T leF hu _ X k B D A _ s₀ :=
    CrossProof.split_slot T leF hu X k B D A s₀

end OAI.NumberTheory.BSD.C02

/-!
## Matrix action on slots

We prove `MatrixFacts`. Pack the expanded table vectors into the
prism coefficient ring; the action then uses ordinary ring operations
and the coefficient inclusion. Compatibility on slots follows from the
cluster formula. Local annihilation is checked without splitting the
slot or any unramified hypothesis.

We also include the additional radix estimate between boxes of different
thickness.
-/

namespace OAI.NumberTheory.BSD.C02

open NumberField RankCircuits RankCircuits.WPrism Filter

variable {p : Nat.Primes} {F K : NF} {v : K.Pl} {s : Scale}

/-! ### Matrix packing -/

namespace NF

private def basisO (F : NF) : F.Ix → 𝓞 F :=
  RingOfIntegers.basis F

private def showO (F : NF) : 𝓞 F →+* ℂ :=
  F.field.val.toRingHom.comp (algebraMap _ _)

private lemma showO_injective (F : NF) : Function.Injective F.showO :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private lemma show_basis (F : NF) (l : F.Ix) :
    F.showO (F.basisO l) = F.ib l := by
  rw [ib, integralBasis_apply]
  rfl

private lemma show_incl (leF : F ≤ K) (x : 𝓞 F) :
    K.showO (RingOfIntegers.mapRingHom (inclusion leF).toRingHom x) = F.showO x :=
  rfl

private lemma exists_show (F : NF) (x : ℂ) (h : x ∈ F.field) (hi : IsIntegral ℤ x) :
    ∃ z : 𝓞 F, F.showO z = x :=
  ⟨⟨⟨x, h⟩, (F.isIntegral_coe ⟨x, h⟩).mp hi⟩, rfl⟩

end NF

namespace RingPrism

variable (P : RingPrism p)

private def basisC (F : NF) (l : F.Ix) : P.C F :=
  P.ofO F (F.basisO l)

set_option backward.isDefEq.respectTransparency false in
private lemma expand_C (leF : F ≤ K) (a : 𝓞 K) (z : K.Ix → ℤ) (l : F.Ix)
    (h : ∑ k, (z k : ℂ) * K.ib k = K.showO a * F.ib l) :
    ∑ k, (z k : P.C K) * P.basisC K k =
      P.ofO K a * P.inclC leF (P.basisC F l) := by
  have e : ∑ k, (z k : 𝓞 K) * K.basisO k = a *
      RingOfIntegers.mapRingHom (NF.inclusion leF).toRingHom (F.basisO l) := by
    apply K.showO_injective
    simpa only [map_sum, map_mul, map_intCast, NF.show_incl, NF.show_basis] using h
  simpa only [basisC, inclC, mapC_ofO, map_sum, map_mul, map_intCast]
    using congrArg (P.ofO K) e

private def moduleBasis (F : NF) : Module.Basis F.Ix P.R (P.C F) :=
  (RingOfIntegers.basis F).baseChange P.R

private lemma moduleBasis_apply (F : NF) (l : F.Ix) :
    P.moduleBasis F l = P.basisC F l :=
  ((RingOfIntegers.basis F).baseChange_apply P.R l).trans
    (Over.ofR_apply (R := P.R) _).symm

variable {ι κ : Type}

private lemma pack_sum (x : ι × F.Ix → P.R) (i : ι) :
    P.packC F ι x i = ∑ l, algebraMap P.R (P.C F) (x (i, l)) * P.basisC F l := by
  change (P.moduleBasis F).equivFun.symm (fun l => x (i, l)) = _
  simp only [Module.Basis.equivFun_symm_apply, moduleBasis_apply, Algebra.smul_def]

set_option backward.isDefEq.respectTransparency false in
private lemma pack_expansion (leF : F ≤ K) [Fintype κ]
    (a : ι → κ → 𝓞 K) (b : ι × K.Ix → κ × F.Ix → ℤ)
    (h : ∀ i j l, ∑ k, (b (i, k) (j, l) : ℂ) * K.ib k = K.showO (a i j) * F.ib l)
    (x : κ × F.Ix → P.R) (i : ι) :
    P.packC K ι (fun s => ∑ t, (b s t : P.R) * x t) i =
      ∑ j, P.ofO K (a i j) * P.inclC leF (P.packC F κ x j) := by
  rw [pack_sum]
  simp only [map_sum, map_mul, map_intCast, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pack_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e := P.expand_C leF (a i j) (fun k => b (i, k) (j, l)) l (h i j l)
  rw [map_mul, mul_left_comm (P.ofO K _), ← e, inclC, mapC_algebraMap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

end RingPrism

namespace Tower

variable (T : Tower v) (leF : F ≤ K) {X Y : Coord s}
  {a : Tbl X Y ℂ}

private lemma eventually_pack (ha : a.Intg K) :
    ∀ᶠ n in divF, ∃ z : X n → Y n → 𝓞 K, (∀ i j, K.showO (z i j) = a n i j) ∧
    ∀ x i, (T.P n).packC K (X n) (T.act (a.expand K F) n x) i =
      ∑ j, (T.P n).ofO K (z i j) * (T.P n).inclC leF ((T.P n).packC F (Y n) x j) := by
  filter_upwards [ha.based, ha.isIntegral, Tbl.expand_spec leF ha] with n hb hi spec
  choose z hz using fun i j => K.exists_show (a n i j) (hb i j) (hi i j)
  refine ⟨z, hz, fun x i =>
    (T.P n).pack_expansion leF z (a.expand K F n) ?_ x i⟩
  intro i j l
  rw [hz]
  exact spec i j l

private lemma le_comap {k : ℕ} (ha : a.Intg K)
    {L : T.Lat (Y.base F) k} {M : T.Lat (X.base K) k}
    {I : T.IdealSeq F} {J : T.IdealSeq K}
    (hl : T.Staged L I) (hm : T.Staged M J)
    (h : ∀ᶠ n in divF, ∀ c i j (z : 𝓞 K), K.showO z = a n i j → ∀ y ∈ I n c,
      (T.P n).ofO K z * (T.P n).inclC leF y ∈ J n c) :
    L ≤ M.comap (a.expand K F) := by
  rw [Lat.le_def]
  filter_upwards [hl, hm, M.eventually_comap (a.expand K F), h, T.eventually_pack leF ha]
    with n hl hm he h pack c
  obtain ⟨z, hz, pack⟩ := pack
  rw [he c, hl c, hm c]
  intro x hx
  rw [RingPrism.mem_byIdeal] at hx
  rw [Submodule.mem_comap, RingPrism.mem_byIdeal]
  intro i
  rw [pack]
  exact Submodule.sum_mem _ fun j _ => h c i j _ (hz i j) _ (hx j)

end Tower

/-! ### Compatibility -/

private lemma SimPrism.dvd_block (S : SimPrism v) (leF : F ≤ K) (j : Shift S.J)
    {A : Finset K.Gal} {A' : Finset F.Gal} (hc : ∀ σ ∈ A, NF.res leF σ ∈ A') :
    (S.packet le_rfl).block j A ∣ S.inclC leF ((S.packet leF).block j A') := by
  classical
  rw [BranchPacket.block, BranchPacket.block, map_prod,
    ← Finset.prod_fiberwise_of_maps_to hc]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun σ _ => ?_
  rw [S.inclC_factor]
  exact (S.packet le_rfl).block_dvd j fun τ hτ =>
    (mem_cluster ..).mpr (Finset.mem_filter.mp hτ).2

namespace Tower

private lemma slot_incl (T : Tower v) (leF : F ≤ K) (k : ℕ) (B : Box) (D : ℝ)
    {A : Finset K.Gal} {A' : Finset F.Gal} (hc : ∀ σ ∈ A, NF.res leF σ ∈ A')
    (n : ℕ+) (c : Cell n) :
    T.slotBox leF B A' D n c ⊔ T.pIdeal F k n ≤ Ideal.comap ((T.P n).inclC leF)
      (T.slotBox le_rfl B A D n c ⊔ T.pIdeal K k n) := by
  refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · by_cases h : T.Lit B.band c
    · obtain ⟨j, hj⟩ := h
      rw [T.slotBox_eq leF B A' D hj, T.slotBox_eq le_rfl B A D hj]
      apply box_le
      · rw [Ideal.mem_comap, map_pow]
        exact Submodule.mem_sup_left (box_of_dvd _
          (pow_dvd_pow_of_dvd ((T.sim n).dvd_block leF j hc) _))
      · rw [Ideal.mem_comap, map_pow, RingPrism.inclC_u]
        exact Submodule.mem_sup_left (box_right _ _)
    · rw [T.slotBox_top le_rfl B A D h, top_sup_eq, Ideal.comap_top]
      exact le_top
  · rw [Ideal.mem_comap, map_pow, map_natCast]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)

private lemma expand_slot (T : Tower v) (leF : F ≤ K) {X Y : Coord s} (k : ℕ)
    (B : Box) (D : ℝ) {A : Finset K.Gal} {A' : Finset F.Gal}
    {a : Tbl X Y ℂ} (ha : a.Intg K) (hc : ∀ σ ∈ A, NF.res leF σ ∈ A') :
    T.slot leF Y k B A' D ≤
      (T.slot le_rfl X k B A D).comap (a.expand K F) :=
  T.le_comap leF ha (T.staged_slot ..) (T.staged_slot ..) <|
    .of_forall fun n c _ _ _ _ _ hy =>
      Ideal.mul_mem_left _ _ (Ideal.mem_comap.mp (T.slot_incl leF k B D hc n c hy))

end Tower

/-! ### Annihilation -/

private lemma patch {R : Type} [CommRing R] (I : Ideal R) (x : R)
    {ι : Type} {A : Finset ι} {f : ι → R} {m : ℕ}
    (h : (∏ i ∈ A, f i)^m ∈ I)
    (loc : ∀ i ∈ A, ∃ y, IsCoprime (f i) y ∧ x*y ∈ I) :
    x ∈ I := by
  by_contra hx
  let J := Submodule.comap (LinearMap.mulLeft R x) I
  have ne : J ≠ ⊤ := fun e => hx (by
    rw [← mul_one x]
    exact Submodule.mem_comap.mp ((Ideal.eq_top_iff_one (I := J)).mp e))
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal J ne
  obtain ⟨i, hi, mem⟩ := Ideal.IsPrime.prod_mem_iff.mp
    (hM.isPrime.mem_of_pow_mem m (le (Submodule.mem_comap.mpr (Ideal.mul_mem_left I x h))))
  obtain ⟨y, ⟨a, b, e⟩, hy⟩ := loc i hi
  apply hM.ne_top
  rw [Ideal.eq_top_iff_one, ← e]
  exact M.add_mem (M.mul_mem_left a mem) (M.mul_mem_left b (le (Submodule.mem_comap.mpr hy)))

private lemma den (w : FinEmb F p) (a : 𝓞 F) (d : ℕ)
    (h : ‖w a‖ ≤ ((p.val : ℝ)^d)⁻¹) :
    ∃ b : 𝓞 F, ‖w b‖ = 1 ∧ (p.val : 𝓞 F)^d ∣ a*b := by
  let := RankCircuits.prismAPI
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hx : ‖w ((a : F) / p.val^d)‖ ≤ 1 := by
    rwa [map_div₀, map_pow, map_natCast, norm_div, norm_pow, cp_norm_p, inv_pow,
      div_le_one (by positivity)]
  obtain ⟨b, c, hb, e⟩ := PrismAPI.local_frac w _ hx
  have ne : (p.val : F)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
  rw [← mul_div_assoc, div_eq_iff ne, mul_comm, mul_comm (c : F)] at e
  refine ⟨b, hb, c, ?_⟩
  apply (FaithfulSMul.algebraMap_injective (𝓞 F) F)
  rw [map_mul, map_mul, map_pow, map_natCast]
  exact e

private lemma BranchPacket.coeff_mem {P : RingPrism p} {w : FinEmb F p}
    (B : BranchPacket P w) (j : Shift P.J) (A : Finset F.Gal) (a : 𝓞 F)
    (I : Ideal (P.C F)) {m d : ℕ}
    (ha : ∀ σ ∈ A, ‖w (σ a)‖ ≤ ((p.val : ℝ)^d)⁻¹)
    (hb : B.block j A ^ m ∈ I) (hp : (p.val : P.C F)^d ∈ I) :
    P.ofO F a ∈ I := by
  refine patch _ _ hb fun σ hσ => ?_
  obtain ⟨b, hn, h⟩ := den (PrismRaw.changeColor w σ) a d (ha σ hσ)
  refine ⟨P.ofO F b, ?_, ?_⟩
  · exact B.bp.cop_beta_unit (i := (j, σ)) (x := Over.ofR _ b) (by
      rw [PrismRaw.eval_ofR]
      exact hn)
  · have dvd := map_dvd (P.ofO F) h
    rw [map_pow, map_natCast, map_mul] at dvd
    exact I.mem_of_dvd dvd hp

namespace Tower

variable (T : Tower v) {X Y : Coord s} (k : ℕ) (B : Box) (D : ℝ) {A : Finset K.Gal}

private lemma slot_coeff (n : ℕ+) (c : Cell n) (a : 𝓞 K)
    (ha : ∀ σ ∈ A, ‖(v.twist σ).lift (K.showO a)‖ ≤ ((v.1.val : ℝ) ^ (n.val * k))⁻¹) :
    (T.P n).ofO K a ∈ T.slotBox le_rfl B A D n c ⊔ T.pIdeal K k n := by
  by_cases h : T.Lit B.band c
  · obtain ⟨j, hj⟩ := h
    rw [T.slotBox_eq le_rfl B A D hj]
    refine (T.packet n le_rfl).coeff_mem j A a _ (d := n.val * k) ?_
      (Submodule.mem_sup_left (box_left _ _))
      (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
    intro σ hσ
    have e := ha σ hσ
    have eq : (v.twist σ).lift (K.showO a) = (v.restrict le_rfl).2 (σ a) :=
      (v.twist σ).lift_coe (a : K)
    rwa [eq] at e
  · rw [T.slotBox_top le_rfl B A D h, top_sup_eq]
    trivial

private lemma killed {a : Tbl X Y ℂ} (ha : a.Intg K)
    (hz : ∀ σ ∈ A, ∀ᶠ n in divF, ∀ i j,
      ‖(v.twist σ).lift (a n i j)‖ ≤ ((v.1.val : ℝ) ^ (n.val * k))⁻¹) :
    (T.slot le_rfl X k B A D).comap (a.expand K K) = ⊤ := by
  refine top_unique (T.le_comap le_rfl ha .top (T.staged_slot ..) ?_)
  filter_upwards [(eventually_all_finset A).mpr hz] with n h c i j z e y _
  exact Ideal.mul_mem_right _ _ (T.slot_coeff k B D n c z fun σ hσ => by
    rw [e]
    exact h σ hσ i j)

end Tower

/-! ### Radix estimate for thickness difference -/

private lemma box_comap {R : Type} [CommRing R] (I : Ideal R)
    (x y r : R) {m m' : ℕ} (hm : m' ≤ m)
    (hr : r ∈ box (x^(m - m')) y) :
    box (x^m') y ⊔ I ≤ Submodule.comap (LinearMap.mulLeft R r) (box (x^m) y ⊔ I) := by
  refine sup_le (box_le ?_ ?_) (fun _ h => Submodule.mem_sup_right (I.mul_mem_left r h))
  · change r * x^m' ∈ box (x^m) y ⊔ I
    refine Submodule.mem_sup_left ?_
    rw [box_comm] at hr
    rw [box_comm, mul_comm]
    have h := mul_box (x^m') hr
    rwa [← pow_add, Nat.add_sub_of_le hm] at h
  · exact Submodule.mem_sup_left (Ideal.mul_mem_left _ r (box_right _ _))

namespace Tower

open Topology

set_option backward.isDefEq.respectTransparency false in
private lemma radix (T : Tower v) (leF : F ≤ K) (X : Coord s) (k : ℕ)
    {B B' : Box} (A : Finset F.Gal) {D t : ℝ} (e : ℕ+ → ℕ)
    (ht : Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 t))
    (hb : B'.band = B.band) (hh : B'.h ≤ B.h)
    (hd : D < (t - (B.h - B'.h) * Real.log v.1.val) * B.band.lower) :
    T.slot leF X k B' A D ≤
      (T.slot leF X k B A D).comap (Tbl.scalar _ (fun n => (v.1.val : ℤ)^e n)) := by
  rcases le_total D 0 with hD|hD
  · rw [T.slot_top_of_nonpos leF B _ _ _ _ hD, Tower.comap_top]
    exact le_top
  have hm : Tendsto (fun n => (↑(thick B.h n - thick B'.h n) : ℝ) / n) divF
      (𝓝 (B.h - B'.h)) :=
    ((tendsto_thick B.pos.le).sub (tendsto_thick B'.pos.le)).congr fun n => by
      rw [Nat.cast_sub (thick_mono hh n), sub_div]
  refine (T.staged_slot ..).le ((T.staged_slot ..).comap_scalar _) ?_
  filter_upwards [T.radix_layers B.band hD hm ht hd] with n h c
  rw [Int.cast_pow, Int.cast_natCast]
  by_cases g : T.Lit B.band c
  · obtain ⟨j, hj⟩ := g
    have l : Active v.1 B'.band j.val (c.left v.1) := by rwa [hb]
    rw [T.slotBox_eq leF B A D hj, T.slotBox_eq leF B' A D l]
    obtain ⟨a, b⟩ := h c j hj
    exact box_comap _ _ _ _ (thick_mono hh n) ((T.packet n leF).p_mem j A a b)
  · rw [T.slotBox_top leF B A D g, top_sup_eq, Submodule.comap_top]
    exact le_top

end Tower

public theorem matrixFacts : MatrixFacts where
  slot_expand T leF _ _ _ k := T.expand_slot leF k
  slot_expand_killed T _ _ _ k := T.killed k
  slot_radix_le T leF _ X := T.radix leF X

end OAI.NumberTheory.BSD.C02
