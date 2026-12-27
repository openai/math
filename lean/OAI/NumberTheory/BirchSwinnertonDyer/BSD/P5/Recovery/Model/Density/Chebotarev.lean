module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density.Component
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.ComparatorDensity

/-!
# Counting components via Chebotarev

Apply ordinary finite Chebotarev to a condition avoiding finitely many
algebraic tests, by regularity and the component law. Natural density
among rational primes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density

open BSDSpec.Trace Matrix Set Filter MeasureTheory
open scoped Classical Topology ENNReal

open BSDSpec
local notation "G" => GalAbs ℚ

def Stable {H : Type} [Group H] (S : Set H) : Prop :=
  ∀ g f, g * f * g⁻¹ ∈ S ↔ f ∈ S

section

variable [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]

private lemma inner {S : Set G} (ho : IsOpen S) (hs : Stable S)
    {r} (hr : r < haarProb G S) :
    ∃ T ⊆ S, IsClopen T ∧ Stable T ∧ r < haarProb G T := by
  obtain ⟨K,hk,hkc,hkr⟩ := ho.exists_lt_isCompact hr
  obtain ⟨C,hc,hk',hs'⟩ := exists_clopen_of_closed_subset_open hkc.isClosed ho hk
  let U := {p : G × G | p.2 * p.1 * p.2⁻¹ ∈ C}
  have hu : IsClopen U := hc.preimage (by fun_prop)
  refine ⟨Prod.fst '' U, ?_, ⟨(hu.1.isCompact.image continuous_fst).isClosed,isOpenMap_fst _ hu.2⟩, ?_,
    hkr.trans_le (measure_mono ?_)⟩
  · rintro _ ⟨⟨x,g⟩,hx,rfl⟩
    exact (hs g _).mp (hs' hx)
  · intro g x
    simp only [mem_image, U, Prod.exists, _root_.Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_,k,hk,rfl⟩
      exact ⟨_,k*g,by simpa [mul_assoc] using hk,rfl⟩
    · rintro ⟨_,k,hk,rfl⟩
      exact ⟨_,k*g⁻¹,by simpa [mul_assoc] using hk,rfl⟩
  · exact fun x hx ↦ ⟨(x,1),show _ ∈ U by simpa [U] using hk' hx,rfl⟩

private lemma transfer {s : Set Nat.Primes} {U V : Set G}
    (u : IsOpen U) (us : Stable U) (v : IsClopen V) (vs : Stable V) (huv : U ⊆ V)
    (he : U =ᵐ[haarProb G] V)
    (h : ∀ᶠ p in cofinite, p ∈ s ↔ (ratPlace p).arithFrob ∈ U) :
    HasPrimeDensity s ((haarProb G).real V) := by
  let t (S : Set G) := {p | (ratPlace p).arithFrob ∈ S}
  let f (s : Set Nat.Primes) (n : ℕ) :=
    ((s ∩ {p | p.val ≤ n}).ncard : ℝ) / {p : Nat.Primes | p.val ≤ n}.ncard
  have mono {a b} (h : a ⊆ b) n : f a n ≤ f b n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Set.ncard_le_ncard (inter_subset_inter_left _ h)
      (((Set.finite_Iic n).preimage Subtype.val_injective.injOn).inter_of_right _)
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain hr'|hr' := lt_or_ge r 0
    · exact Eventually.of_forall fun _ ↦ hr'.trans_le (by positivity)
    rw [← measureReal_congr he] at hr
    obtain ⟨S,hs,hc,hg,hm⟩ := inner u us
      ((ENNReal.ofReal_lt_iff_lt_toReal hr' (measure_ne_top _ _)).mpr hr)
    have lo : Tendsto (f (s ∩ t S)) atTop (𝓝 ((haarProb G).real S)) := by
      refine hasPrimeDensity_of_clopen _ hc ?_
      filter_upwards [h] with p hp g
      exact (hg g _).trans ⟨fun hh ↦ ⟨hp.mpr (hs hh),hh⟩,And.right⟩
    exact (lo.eventually_const_lt
      ((ENNReal.ofReal_lt_iff_lt_toReal hr' (measure_ne_top _ _)).mp hm)).mono fun n hn ↦
      hn.trans_le (mono inter_subset_left n)
  · intro r hr
    have hi : Tendsto (f (s ∪ t V)) atTop (𝓝 ((haarProb G).real V)) := by
      refine hasPrimeDensity_of_clopen _ v ?_
      filter_upwards [h] with p hp g
      exact (vs g _).trans ⟨Or.inr,Or.rec (fun hh ↦ huv (hp.mp hh)) id⟩
    exact (hi.eventually_lt_const hr).mono fun n hn ↦
      lt_of_le_of_lt (mono subset_union_left n) hn

end

open Monitor

variable {n : Type} [Fintype n] [DecidableEq n] {M : Subgroup (GL n ℂ)}
  {ι : Type}

/-- Sectors not wholly covered by any of the closed tests. -/
def holes (E : ι → Set M) : Set (Components M) :=
  {c | ¬ ∃ i, ∀ x, sector x = c → x ∈ E i}

theorem avoidance [Finite ι] {d : GalAbs ℚ →* M} (h : Monitor d)
    (E : ι → Set M) (hc : ∀ i, ZClosed (Subtype.val '' E i)) (hs : ∀ i, Stable (E i))
    {s : Set Nat.Primes} (he : ∀ᶠ p in cofinite, p ∈ s ↔ ∀ i, d (ratPlace p).arithFrob ∉ E i) :
    HasPrimeDensity s ((holes E).ncard / (Nat.card (Components M) : ℝ)) := by
  borelize G
  rw [← h.measure]
  let U := {x : G | ∀ i, d x ∉ E i}
  have sub : U ⊆ visit d ⁻¹' holes E :=
    fun g hg ⟨i,hi⟩ ↦ hg i (hi _ rfl)
  refine transfer ?_ ?_ (h.clopen _) ?_ sub ?_ he
  · unfold U
    rw [_root_.Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hh := h.closed (hc i)
    simp_rw [Subtype.val_injective.mem_set_image] at hh
    exact hh.isOpen_compl
  · intro g x
    exact forall_congr' fun i ↦ not_congr (by rw [map_mul,map_mul,map_inv]; exact hs i _ _)
  · have key (g k : G) (i) (hk : ∀ x, sector x = visit d (g*k*g⁻¹) → x ∈ E i) (x)
        (hx : sector x = visit d k) : x ∈ E i := by
      apply (hs i (d g) x).mp
      apply hk
      simp only [map_mul,map_inv,hx]; rfl
    intro g k
    refine not_congr (exists_congr fun i ↦ ⟨key g k i, ?_⟩)
    exact fun hi ↦ key g⁻¹ _ i (by simpa [mul_assoc] using hi)
  · filter_upwards [ae_all_iff.mpr (fun i ↦ h.ae (hc i))] with g hg
    exact propext ⟨fun hh ↦ sub hh, fun hh i hi ↦ hh ⟨i, hg i hi⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density
