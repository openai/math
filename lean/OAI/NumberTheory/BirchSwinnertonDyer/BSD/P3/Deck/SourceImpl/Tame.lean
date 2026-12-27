module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameRoot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame

/-!
# Extracting the pro-m tower of inertia

`m` is prime to `p`. A tame generator of an open subgroup of inertia
gives cyclic quotients with all degrees `m^n` (using action on roots
of a uniformizer); the residual kernel has order prime to `m` in
every continuous finite quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Topological generation modulo `W`. -/
def Generates (τ : K) (W : Subgroup K) : Prop :=
  ∀ S : Subgroup K, IsClosed (S : Set K) → τ ∈ S → W ≤ S → S = ⊤

/-- Cyclic tower with prime-to-`m` kernel. -/
structure Tower (m : ℕ) (K : Type) [Group K] [TopologicalSpace K] where
  τ : K
  A : Subgroup K
  χ (n : ℕ) : K →ₜ* Multiplicative (ZMod (m ^ n))
  step (n : ℕ) : (χ n τ).toAdd = 1
  kern (x : K) : x ∈ A ↔ ∀ n, χ n x = 1
  gen : Generates τ A
  primeTo (V : OpenNormalSubgroup K) :
    Nat.Coprime m (Nat.card (A.map (QuotientGroup.mk' V.toSubgroup)))

variable {τ : K} {W : Subgroup K}

private lemma in_powers (gen : Generates τ W) {Q : Type} [Group Q]
    [TopologicalSpace Q] [DiscreteTopology Q] (f : K →* Q) (hc : Continuous f)
    (hw : W ≤ f.ker) (x : K) :
    f x ∈ Subgroup.zpowers (f τ) := by
  change x ∈ (Subgroup.zpowers (f τ)).comap f
  rw [gen ((Subgroup.zpowers (f τ)).comap f)]
  · trivial
  · exact (isClosed_discrete (Subgroup.zpowers (f τ) : Set Q)).preimage hc
  · exact Subgroup.mem_zpowers _
  · intro w h
    rw [Subgroup.mem_comap, show f w = 1 from hw h]
    exact Subgroup.one_mem _

-- To obtain the character, suffices to find a quotient big enough.
private lemma tick (gen : Generates τ W) (n : ℕ) (S : Subgroup K) [S.Normal]
    [DiscreteTopology (K ⧸ S)] (hw : W ≤ S) (hn : n ∣ Nat.card (K ⧸ S)) :
    ∃ χ : K →ₜ* Multiplicative (ZMod n), (χ τ).toAdd = 1 ∧ W ≤ χ.ker := by
  let f := QuotientGroup.mk' S
  have hg : ∀ x, x ∈ Subgroup.zpowers (f τ) :=
    (QuotientGroup.mk'_surjective S).forall.mpr
      (in_powers gen f QuotientGroup.continuous_mk (by simpa [f]))
  let g := ZMod.castHom hn (ZMod n)
  let h := (AddMonoidHom.toMultiplicative g.toAddMonoidHom).comp
    (zmodMulEquivOfGenerator hg rfl).symm.toMonoidHom
  have hc : Continuous (h ∘ f) := continuous_of_discreteTopology.comp QuotientGroup.continuous_mk
  refine ⟨⟨h.comp f, hc⟩, ?_, ?_⟩
  · change g ((zmodMulEquivOfGenerator hg rfl).symm (f τ)).toAdd = 1
    rw [zmodMulEquivOfGenerator_symm_apply_generator, toAdd_ofAdd, map_one]
  · intro w ww
    change h (f w) = 1
    rw [show f w = 1 from (QuotientGroup.eq_one_iff w).mpr (hw ww), map_one]

-- In a quotient killing W and of order dividing nr,
-- an element of the kernel of χ (mod n) has order dividing r.
private lemma kill {Q : Type} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (gen : Generates τ W) (f : K →* Q) (hc : Continuous f) (hw : W ≤ f.ker)
    {n r : ℕ} [NeZero n] (hn : Nat.card Q ∣ n * r)
    (χ : K →ₜ* Multiplicative (ZMod n)) (step : (χ τ).toAdd = 1) (hw' : W ≤ χ.ker)
    (x : K) (hx : χ x = 1) :
    (f x) ^ r = 1 := by
  have h := in_powers gen (f.prod χ.toMonoidHom) (hc.prodMk χ.continuous)
    (fun y hy => Prod.ext (hw hy) (hw' hy)) x
  obtain ⟨j, hj⟩ := (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr h
  have h₁ : f τ ^ j = f x := congrArg Prod.fst hj
  have h₂ : χ τ ^ j = 1 := (congrArg Prod.snd hj).trans hx
  have hnj : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp (by
    simpa [step] using congrArg Multiplicative.toAdd h₂)
  rw [← h₁, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_natCard _).trans (hn.trans (mul_dvd_mul_right hnj _))

open Filter Topology

-- Assembling the tower. For primeTo, if the image of A in Q
-- has an element y of order l, `kill` forces y into the image of W.
private lemma build [CompactSpace K] [IsTopologicalGroup K] (gen : Generates τ W) [hW : W.Normal]
    {p m : ℕ} [NeZero m] (hmp : m.Coprime p)
    (contract : ∀ w ∈ W, Tendsto (fun n : ℕ => w ^ (p ^ n)) atTop (𝓝 1))
    (chars : ∀ n : ℕ, ∃ χ : K →ₜ* Multiplicative (ZMod (m ^ n)),
      (χ τ).toAdd = 1 ∧ W ≤ χ.ker) :
    ∃ t : Tower m K, t.τ = τ := by
  choose χ step hw using chars
  refine ⟨⟨τ, ⨅ n, (χ n).ker, χ, step, fun _ => Subgroup.mem_iInf,
    fun S hs ht h => gen S hs ht ((le_iInf hw).trans h), fun V => ?_⟩, rfl⟩
  apply Nat.coprime_of_dvd
  intro l hl hlm hd
  have : Fact l.Prime := ⟨hl⟩
  let Q := K ⧸ V.toSubgroup
  let f : K →* Q := QuotientGroup.mk' _
  obtain ⟨⟨y, x, hx, rfl⟩, hy⟩ := exists_prime_orderOf_dvd_card' l hd
  have ho : orderOf (f x) = l := (Subgroup.orderOf_coe _).trans hy

  let B := W.map f
  have : B.Normal := hW.map f (QuotientGroup.mk'_surjective _)
  let d := Nat.card (Q ⧸ B)
  have d0 : d ≠ 0 := Nat.card_pos.ne'
  let k := d.factorization l
  let r := d / l ^ k
  have hd' : d ∣ m ^ k * r :=
    (Nat.ordProj_mul_ordCompl_eq_self d l).symm.dvd.trans
      (mul_dvd_mul_right (pow_dvd_pow_of_dvd hlm k) _)
  have hc : Continuous f := QuotientGroup.continuous_mk
  have hb : f x ^ r ∈ B := by
    have : DiscreteTopology (Q ⧸ B) := QuotientGroup.discreteTopology (isOpen_discrete _)
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact kill gen ((QuotientGroup.mk' B).comp f)
      (QuotientGroup.continuous_mk.comp hc)
      (fun w hw => (QuotientGroup.eq_one_iff _).mpr ⟨w, hw, rfl⟩)
      hd' (χ k) (step k) (hw k) x (Subgroup.mem_iInf.mp hx k)
  obtain ⟨w, hw, e⟩ := hb
  obtain ⟨n, hn⟩ := (contract w hw).eventually
    (show ∀ᶠ x in 𝓝 1, f x = 1 from
      ((isOpen_discrete {1}).preimage hc).mem_nhds (map_one f)) |>.exists
  have hl' : l ∣ r * p ^ n := by
    rw [← ho, orderOf_dvd_iff_pow_eq_one, pow_mul, ← e, ← map_pow]
    exact hn
  exact Nat.not_dvd_ordCompl hl d0
    (((hmp.of_dvd_left hlm).pow_right n).dvd_of_dvd_mul_right hl')

open Modular
variable {p : Nat.Primes} (L : Subgroup (GalAbs ℚ_[p]))

-- Stabilizer of a root of p.
private lemma uniformizer {t : Gq p} (ht : IsTameGen t)
    {r : ℕ} (hr : ¬ p.val ∣ r) :
    ∃ S : Subgroup (Gq p), IsOpen (S : Set (Gq p)) ∧ Wq p ≤ S ∧
      ∀ k : ℕ, t ^ k ∈ S → r ∣ k := by
  have r0 : r ≠ 0 := fun h => hr (by simp [h])
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq
    (p.val : AlgebraicClosure ℚ_[p]) (Nat.pos_of_ne_zero r0)
  have hp : (p.val : AlgebraicClosure ℚ_[p]) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hπ0 : π ≠ 0 := by rintro rfl; exact hp (hπ.symm.trans (zero_pow r0))
  let ζ := t π / π
  have hz : IsPrimitiveRoot ζ r := ht.root hr hπ
  have he (k : ℕ) : (t ^ k) π = ζ ^ k * π := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change t ((t ^ k) π) = _
      rw [ih, map_mul, map_pow, fixes_root ht.mem hr hz.pow_eq_one, pow_succ, mul_assoc]
      rw [show ζ * π = t π from div_mul_cancel₀ _ hπ0]
  refine ⟨MulAction.stabilizer (Gq p) π, stabilizer_isOpen_of_isIntegral _, ?_, ?_⟩
  · intro x hx
    exact wild_fixes_root hx hr (by rw [hπ, map_natCast])
  · intro k hk
    apply hz.dvd_of_pow_eq_one
    apply mul_right_cancel₀ hπ0
    rw [← he, one_mul]
    exact hk

private abbrev wild : Subgroup L :=
  (Wq p).subgroupOf L

private lemma chars (hi : L ≤ Iq p) {t : Gq p} (ht : IsTameGen t)
    (b : ℕ) (b0 : b ≠ 0) (hb : t ^ b ∈ L)
    (s : L) (gen : Generates s (wild L)) (n : ℕ) (hn : Nat.Coprime n p.val) :
    ∃ χ : L →ₜ* Multiplicative (ZMod n), (χ s).toAdd = 1 ∧ wild L ≤ χ.ker := by
  -- Deep enough that the quotient remains large on L.
  let e := b.factorization p
  let d := b / (p.val ^ e)
  obtain ⟨S, ho, hw, h⟩ := uniformizer ht (r := d * n)
    (p.property.coprime_iff_not_dvd.mp ((Nat.coprime_ordCompl p.property b0).mul_right hn.symm))
  let V := S.subgroupOf L
  have wv : wild L ≤ V := fun _ hx => hw hx
  have : V.Normal := by
    constructor
    intro x hx y
    rw [show y * x * y⁻¹ = x * ((y⁻¹ * x)⁻¹ * (x * y⁻¹)) by simp [mul_assoc]]
    exact V.mul_mem hx (wv (commute_mod_wild (hi (y⁻¹).property) (hi x.property)))
  have : DiscreteTopology (L ⧸ V) :=
    QuotientGroup.discreteTopology (ho.preimage continuous_subtype_val)
  apply tick gen n V wv
  apply (hn.pow_right e).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < d from Nat.ordCompl_pos _ b0)
  rw [← mul_assoc d (p.val ^ e), mul_comm d (p.val ^ e), show p.val ^ e * d = b
    from Nat.ordProj_mul_ordCompl_eq_self _ _]
  apply h
  rw [pow_mul]
  let x : L := ⟨t ^ b, hb⟩
  change x ^ Nat.card (L ⧸ V) ∈ V
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_card_eq_one'

lemma tower_at [CompactSpace L] (U : OpenSubgroup (GalAbs ℚ_[p]))
    (hj : L = localInertia _ ⊓ U.toSubgroup) {m : ℕ} [NeZero m] (hm : m.Coprime p)
    (s : GalAbs ℚ_[p]) (hs : s ∈ L)
    (hg : ∀ S : Subgroup (GalAbs ℚ_[p]), IsClosed (S : Set (GalAbs ℚ_[p])) →
      s ∈ S → L ⊓ localWild _ ≤ S → L ≤ S) :
    ∃ t : Tower m L, t.τ = ⟨s, hs⟩ := by
  have hi : L ≤ Iq p := by rw [hj]; exact inf_le_left
  have hc : IsClosed (L : Set (Gq p)) := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have gen : Generates ⟨s, hs⟩ (wild L) := by
    intro S hS hs' hw
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hg (S.map L.subtype)
      (hc.isClosedEmbedding_subtypeVal.isClosedMap _ hS)
      ⟨_, hs', rfl⟩ (fun w h => ⟨⟨w, h.1⟩, hw h.2, rfl⟩) x.property
    rw [← show y = x from Subtype.ext he]
    exact hy
  have : (wild L).Normal := (Wq_normal _).comap L.subtype
  apply build gen hm (fun w h => tendsto_subtype_rng.mpr (Wq_tendsto h))
  obtain ⟨t, ht⟩ := exists_isTameGen p
  obtain ⟨b, hb, -, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup)
    (Nat.card_pos (α := (Gq p) ⧸ U.toSubgroup)).ne' t
  have h : t ^ b ∈ L := by rw [hj]; exact ⟨(Iq p).pow_mem ht.mem _, he⟩
  exact fun n => chars L hi ht b hb.ne' h _ gen _ (hm.pow_left n)

lemma tower [CompactSpace L] (U : OpenSubgroup (GalAbs ℚ_[p]))
    (hj : L = localInertia _ ⊓ U.toSubgroup) {m : ℕ} [NeZero m] (hm : m.Coprime p) :
    Nonempty (Tower m L) := by
  have hi : L ≤ Iq p := by rw [hj]; exact inf_le_left
  have hc : IsClosed (L : Set (Gq p)) := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  obtain ⟨s, hs, hg⟩ := exists_tame_generator L hi hc
  obtain ⟨t, _⟩ := tower_at L U hj hm s hs hg
  exact ⟨t⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl
