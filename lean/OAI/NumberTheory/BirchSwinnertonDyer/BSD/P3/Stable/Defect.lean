module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Passive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialPro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Raw P2 P4 Common SharedCat _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Context} (D : Sheet C) {S : Finset Nat.Primes}
  (M : FRep (GalS ℚ S)) {J : Finset ℝ} {k : ℤ}

local notation "A" => rational S
local notation "p" => rational_partitions S

open scoped Formal.Lengths in
/-- Finiteness by the cutoff argument, and identification of the
length with that measured on formal principal cohomology. -/
lemma compact_size {i : ℤ} (e : i+1=k) (j : Wide C J k) :
    FinLen (((A).compact D J M).homology k) ∧
    flen ((((A).M M).complexYC .f D J).homology i) =
      flen (((A).compact D J M).homology k) := by
  subst k
  obtain ⟨b,h⟩ := Beach.finite_compare D j.live M i j.lt
  let X := (A).M M
  have := X.isIso_complexYTag_ba D J
  let l : ((X.complexYC .b D J).homology i) ≅
      (Formal.castOut C).obj (((A).compact D J M).homology (i+1)) :=
    asIso (homologyMap (X.complexYTag D J).ba i) ≪≫ mapHomologyIso _ _ _ ≪≫
      (Formal.castOut C).mapIso (asIso ((p).toPrincipal D J M i (i+1) rfl)).symm
  refine ⟨(Formal.cast_fin _).mp (b.iso l), ?_⟩
  unfold flen
  rw [← Formal.cast_length]
  exact flen_iso ((asIso (homologyMap (((A).M M).complexYTag D J).bf i)).symm ≪≫ l)

lemma fin_compact (j : Wide C J k) :
    FinLen (((A).compact D J M).homology k) :=
  (compact_size D M (sub_add_cancel k 1) j).1

local notation "H" => M.obj.Hc (Atlas.ref (rational S))

variable {D} in
lemma compact_passive {E F : Sheet C} {i : ℝ} (hi : i ∉ J) (s : Sheet.Split i D E F) :
    Rect.Duo (homologyMap ((A).compactInc s.left J M) k)
      (homologyMap ((A).compactInc s.right J M) k) := by
  have h : Rect.Duo
      (homologyMap (((A).M M).complexIncY s.left J) (k-1))
      (homologyMap (((A).M M).complexIncY s.right J) (k-1)) :=
    (s.complexY ((A).M M) J hi).duo.map (homologyFunctor _ _ (k-1))
  exact h.of_iso
    ((p).toPrincipal E J M (k-1) k (sub_add_cancel ..))
    ((p).toPrincipal F J M (k-1) k (sub_add_cancel ..))
    ((p).toPrincipal D J M (k-1) k (sub_add_cancel ..))
    ((p).toPrincipal_inc ..) ((p).toPrincipal_inc ..)

variable {N : ModuleCat ℤ}

variable (J) in
/-- Comparison with a fixed precomposition. -/
abbrev pre (u : N ⟶ H k) :=
  D.PW.map u ≫ (A).alpha D J M k

lemma pre_scale (u : N ⟶ H k) (F : Arrow (Book C) ⥤ Book C) [F.Additive]
    (fin : ∀ {K}, Wide C K k → ∀ E, FinLen (F.obj (Arrow.mk (pre E M K u))))
    (j : Wide C J k) :
    flen (F.obj (Arrow.mk (pre D M J u))) =
      flen (F.obj (Arrow.mk (pre (.base C) M (bulk C k) u))) * D.volume := by
  refine stabilize (fun J D => F.obj (Arrow.mk (pre D M J u))) fin ?_ ?_ j D
  · intro L K j l h E
    have := (p).isIso_compactOmit E h l.live M k j.lt
    refine ⟨F.mapIso (Arrow.isoMk' _ _ (Iso.refl _)
      (asIso (homologyMap ((A).compactOmit E h M) k)) ?_)⟩
    simp [pre,(A).alpha_omit]
  · intro L i _ hi W U V s
    have sq {E} (d : E ≤ W) :
        (Sheet.pinc d).app _ ≫ pre W M L u =
          pre E M L u ≫ homologyMap ((A).compactInc d L M) k := by
      rw [pre, pre, ← NatTrans.naturality_assoc, Category.assoc, (A).alpha_inc]
    exact ⟨F.map (Arrow.homMk _ _ (sq s.left)), F.map (Arrow.homMk _ _ (sq s.right)),
      Rect.Duo.map (arrow_duo (s.PW.atObj N).duo (compact_passive M hi s)) _⟩


lemma wire_cost (B : ModuleCat ℤ) [Finite B] :
    FinLen (D.PW.obj B) ∧ flen (D.PW.obj B) = D.volume * Real.log (Nat.card B) := by
  have e : plen (D.PW.obj B) = elen (D.W.obj B) := plen_const _
  unfold FinLen flen
  rw [e]
  exact ⟨D.finite_W B,D.flen_W B⟩

attribute [local instance] ker_additive coker_additive

lemma pre_ker_scale (u : N ⟶ H k) [Finite N] (j : Wide C J k) :
    FinLen (kernel (pre D M J u)) ∧
    flen (kernel (pre D M J u)) =
      flen (kernel (pre (.base C) M (bulk C k) u)) * D.volume :=
  have f {K} (l : Wide C K k) (E : Sheet C) : FinLen (kernel (pre E M K u)) :=
    (wire_cost E N).1.kernel _ (fin_compact E M l)
  ⟨f j D,pre_scale D M u (ker _) f j⟩

lemma pre_coker_scale (u : N ⟶ H k) (j : Wide C J k) :
    FinLen (cokernel (pre D M J u)) ∧
    flen (cokernel (pre D M J u)) =
      flen (cokernel (pre (.base C) M (bulk C k) u)) * D.volume :=
  have f {K} (l : Wide C K k) (E : Sheet C) : FinLen (cokernel (pre E M K u)) :=
    (fin_compact E M l).cokernel_of _ (admitsLen_const _)
  ⟨f j D,pre_scale D M u (coker _) f j⟩

abbrev chargeH (i : ℤ) : ℝ := Real.log (Nat.card (H i))


variable (C k)

/-- Stable compact cohomology length, normalized by volume. -/
def load : ℝ :=
  flen (((A).compact (.base C) (bulk C k) M).homology k)

/-- Stable kernel length (when Galois source finite), normalized by volume. -/
def loss : ℝ :=
  flen (kernel ((A).alpha (.base C) (bulk C k) M k))

/-- Stable cokernel length, normalized by volume. -/
def extra : ℝ :=
  flen (cokernel ((A).alpha (.base C) (bulk C k) M k))

/-- Stable comparison defect (when Galois source finite). -/
def score : ℝ :=
  extra C M k + loss C M (k+1)

lemma load_nonneg : 0 ≤ load C M k := flen_nonneg _

lemma extra_nonneg : 0 ≤ extra C M k := flen_nonneg _

variable {C k}

theorem load_scale (j : Wide C J k) :
    flen (((A).compact D J M).homology k) = load C M k * D.volume :=
  pre_scale D M (𝟙 (H k)) Arrow.rightFunc (fun l E => fin_compact E M l) j

theorem loss_scale (j : Wide C J k) [Finite (H k)] :
    FinLen (kernel ((A).alpha D J M k)) ∧
    flen (kernel ((A).alpha D J M k)) = loss C M k * D.volume := by
  simpa only [pre, CategoryTheory.Functor.map_id, Category.id_comp, loss, extra] using
    pre_ker_scale D M (𝟙 _) j

theorem extra_scale (j : Wide C J k) :
    FinLen (cokernel ((A).alpha D J M k)) ∧
    flen (cokernel ((A).alpha D J M k)) = extra C M k * D.volume := by
  simpa only [pre, CategoryTheory.Functor.map_id, Category.id_comp, loss, extra] using
    pre_coker_scale D M (𝟙 _) j


lemma epi_of_extra (j : Wide C J k) (h : extra C M k = 0) :
    Epi ((A).alpha D J M k) := by
  apply Preadditive.epi_of_isZero_cokernel
  rw [← flen_eq_zero (extra_scale D M j).1, (extra_scale D M j).2, h, zero_mul]

variable (C) in
lemma load_low (hk : k ≤ 0) : load C M k = 0 :=
  flen_of_isZero ((p).exactAt_compact_nonpos _ _ M hk).isZero_homology

/-! ### Admissible coefficients -/

variable {M} (h : Admissible S M.obj)
include h

lemma van_source (hk : k ∉ Set.Icc (1 : ℤ) 3) :
    IsZero (D.PW.obj (H k)) := by
  apply D.PW.map_isZero
  rw [ModuleCat.isZero_iff_subsingleton]
  exact M.obj.subsingleton_Hc _ h k hk

lemma loss_adm (j : Wide C J k) :
    FinLen (kernel ((A).alpha D J M k)) ∧
    flen (kernel ((A).alpha D J M k)) = loss C M k * D.volume := by
  have := M.obj.finite_Hc (A).ref h k
  exact loss_scale D M j

variable (C)

lemma loss_van (hk : k ∉ Set.Icc (1 : ℤ) 3) : loss C M k = 0 :=
  flen_of_isZero ((van_source (.base C) h hk).of_mono (kernel.ι _))

lemma score_eq (hk : 3 ≤ k) : score C M k = extra C M k := by
  rw [score, loss_van C h (by rw [Set.mem_Icc]; omega), add_zero]


lemma balance (i : ℤ) :
    chargeH M i + score C M i = load C M i + loss C M i + loss C M (i+1) := by
  have := M.obj.finite_Hc (A).ref h i
  have g := wire_cost (.base C) (H i)
  have e := flen_add_cokernel ((A).alpha (.base C) (bulk C i) M i)
    g.1 (fin_compact _ M (wide_bulk ..))
  rw [g.2, Sheet.base_volume, one_mul] at e
  rw [score, ← add_assoc, add_comm (load ..) (loss ..)]
  exact congrArg (· + loss C M (i+1)) e

variable {C}

/-- High-degree vanishing once score vanishes. -/
lemma van_compact (j : Wide C J k) (hk : 3 < k) (hs : score C M k = 0) :
    IsZero (((A).compact D J M).homology k) := by
  rw [score_eq _ h hk.le] at hs
  have := epi_of_extra D M j hs
  exact (van_source D h (by rw [Set.mem_Icc]; omega)).of_epi ((A).alpha D J M k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
