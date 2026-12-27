module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Admitted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Thaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact

/-!
# Explicit fees: bridge

Global cocycles and volumes compare directly to the boat.
Locally, weight is taken on cohomology: here we compare via
exactness with coboundaries, which account for the extra fee columns.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
open P4 Common CRep ZWeight BSDSpec.Samples Function

set_option autoImplicit false
variable {V : Coeff} {p q : Nat.Primes} {ι κ : Type}

local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "Γ" => GalAbs ℚ

/-! ## Fee versus weight -/

section Generic
variable {H : Type} (S : Submodule ℚ_[p] (H → V.ι → ℚ_[p]))

abbrev grid := S.comap (V.rowCast p)
abbrev lead := (V.rowCast p).comp (grid S).subtype

lemma fee_iff [Finite ι] {P : (H → V.ι → K) → Prop}
    (hP : ∀ z, P z ↔ z ∈ S)
    (he : Submodule.span K (Set.range (lead S)) = S)
    {b : ι → H → V.ι → K} (hb : Based p (lead S) b) (m : ℤ) :
    Fee (profile V) p P b m ↔ m = weight p (lead S) b := by
  constructor
  · rintro ⟨_, _, L, hL, h⟩
    obtain rfl : L = grid S := Submodule.ext fun x => (hL x).trans (hP _)
    obtain ⟨r, x, i, hr, hx, hc, rfl⟩ := h
    rw [hb.weight_of_lifts hr (x := x) hx, alog_of_card p hc]
  · rintro rfl
    obtain ⟨r, hr, x, hx⟩ := hb.lifts
    have := hb.lift_finite hr hx
    exact ⟨hb.indep, fun z => by rw [hb.span.trans he]; exact (hP _).symm, grid S,
      fun _ => (hP _).symm,
      r, x, _, hr, hx, FGP.card_eq p _, hb.weight_of_lifts hr hx⟩
end Generic

/-! ## Counts and beta -/

section
variable (V p) (k : ℕ)

lemma mod_iff (z : Γ → (V.rep p).modPow k) :
    StrictMod atlas (profile V) p k z ↔ z ∈ V.trip p k := by
  rw [StrictMod, IsLocallyConstant.iff_continuous z, V.mem_trip]
  exact and_congr Iff.rfl (forall_congr' fun q =>
    exists_congr fun _ => and_congr (local_iff V p q _) eq_comm)

def dual : {f // DualMod (profile V) p k f} ≃ V.knot p k where
  toFun x := Hom.ofAdd x.val (fun g y => muRep.ext (x.prop g y)) continuous_of_discreteTopology
  invFun f := ⟨f.hom.toAddMonoidHom, fun g y => congrArg muRep.val (f.comm g y)⟩

end

lemma counts (f : V.Flow) {S : Finset Nat.Primes} (h : V.Small S p) (hf : V.Frost p) :
    ∃ b c, Counts atlas (profile V) p (Module.finrank K (V.tangent p)) b c ∧
      V.trim p = (b : ℤ) - c := by
  obtain ⟨b, c, e, hc⟩ := f.trim_spec h hf
  refine ⟨b, c, hc.mono fun k hk => ⟨?_, (Nat.card_congr (dual V p k)).trans hk.2⟩, e⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight (mod_iff V p k))).trans hk.1

/-- Identifying the global exponent in any full frame. -/
public lemma beta_iff [Finite ι] {Ω : Finset Nat.Primes}
    (f : V.Flow) (h : V.Small Ω p) (hf : V.Frost p)
    {z : ι → Γ → V.ι → K}
    (card : Nat.card ι = Module.finrank K (V.tangent p))
    (hz : ∀ i, z i ∈ V.pool p) (hi : LinearIndependent K z)
    (m : ℤ) :
    Beta atlas (profile V) p z m ↔
      m = V.trim p - weight p (V.boatInc p) z := by
  obtain ⟨b, c, e, ht⟩ := counts f h hf
  rw [← card] at e
  have fee : ∀ m, Fee (profile V) p (Strict atlas (profile V) p) z m ↔
      m = weight p (V.boatInc p) z :=
    fee_iff _ (strict_iff V p) (V.span_boatInc p) (f.based_boat h hf card hz hi)
  constructor
  · rintro ⟨b', c', _, e', hm, rfl⟩
    obtain ⟨k, ⟨x, y⟩, x', y'⟩ := (e.and e').exists
    have inj := Nat.pow_right_injective p.prop.one_lt
    obtain rfl := add_left_cancel (inj (x.symm.trans x'))
    obtain rfl := inj (y.symm.trans y')
    rw [(fee _).mp hm, ht]
    abel
  · rintro rfl
    exact ⟨b, c, _, e, (fee _).mpr rfl, by rw [ht]; abel⟩

/-! ## Integral exact sequence locally

`grid` at the sponge (local condition) is the integral
lattice of local cocycles satisfying it.
Its rational span is the full sponge by `full_lead`.
In the `inlat`–`proj` sequence T → L → raft, coboundaries
map the coefficient lattice T to that grid L;
raft tracks **classes in integral cohomology**
subject to the condition after rationalization
(thus sensitive to integral structure, even if
rationally all the classes must vanish). -/

section Integral
variable (V p q)

local notation "X" => V.atPrime q p
local notation "L" => grid (V.sponge p q)
local notation "W" => MatRep.V (V.atPrime q p)
local notation "T" => MatRep.toCRep (V.atPrime q p)
local notation "emb" => Submodule.subtype (cocycles W)

abbrev unpack : L →ₗ[R] (T).Z1 :=
  (L).subtype.codRestrict _ (fun x => V.reflect_sponge p q x.prop)

abbrev proj : L →ₗ[R] V.raft p q :=
  (H1.mk.comp (unpack V p q)).codRestrict _
    (fun x => (V.raft_iff_sponge p q _).mpr x.prop)

abbrev inlat : T →ₗ[R] L :=
  ((T).cocycles.subtype.comp (T).coboundary).codRestrict _
    (fun _ => (V.raft_iff_sponge p q _).mp (by
      erw [H1.mk_coboundary]
      exact Submodule.zero_mem _))

lemma proj_surj : Surjective (proj V p q) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := H1.mk_surjective y
  exact ⟨⟨x.val, (V.raft_iff_sponge p q x).mp hy⟩, rfl⟩

lemma proj_exact : Exact (inlat V p q) (proj V p q) := by
  intro x
  rw [Subtype.ext_iff]
  change H1.mk (unpack V p q x) = 0 ↔ _
  rw [H1.mk_eq_zero_iff]
  exact exists_congr fun a => by
    rw [Subtype.ext_iff]
    change (inlat V p q a).val = x.val ↔ inlat V p q a = x
    exact Subtype.ext_iff.symm

lemma cob_inj {A : Type} [CommRing A] {G : Type} [Group G] [TopologicalSpace G]
    (M : CRep A G) (h : Subsingleton M.invariants) :
    Injective M.coboundary :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    congrArg Subtype.val (h.elim ⟨x, (M.coboundary_eq_zero_iff x).mp hx⟩ 0)

lemma full_lead :
    Submodule.span K (Set.range (lead (V.sponge p q))) = V.sponge p q := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact x.prop
  · intro z hz
    obtain ⟨n, y, e⟩ := (X).zLattice.invertsP_Z1.surj ⟨z, V.sponge_le p q hz⟩
    have h : V.rowCast p y.val = p.val ^ n • z := congrArg Subtype.val e
    have hr : (↑(p.val ^ n) : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n p.prop.ne_zero)
    rw [← inv_smul_smul₀ hr z, Nat.cast_smul_eq_nsmul, ← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨y.val, Submodule.mem_comap.mpr (by
        rw [h]; exact (V.sponge p q).toAddSubmonoid.nsmul_mem hz _)⟩, rfl⟩)

lemma standard :
    let b : V.ι → (X).V := fun i => Pi.single i 1
    Based p (X).zInc.hom b ∧ weight p (X).zInc.hom b = 0 := by
  intro b
  let y : V.ι → (X).toCRep := Pi.basisFun ℤ_[p] V.ι
  have hb : Based p (X).zInc.hom b := by
    rw [show b = (Pi.basisFun ℚ_[p] V.ι : V.ι → (X).V) from
      funext fun i => (Pi.basisFun_apply ..).symm]
    exact based (X).zLattice.invertsP _
  have hy (i) : (X).zInc.hom (y i) = b i := by
    change _ = Pi.single i 1
    ext j
    change algebraMap ℤ_[p] ℚ_[p] (Pi.basisFun ℤ_[p] V.ι i j) = _
    simp [Pi.single_apply]
  refine ⟨hb, ?_⟩
  rw [hb.weight_of_lifts_one hy]
  have : Submodule.span ℤ_[p] (Set.range y) = ⊤ :=
    (Pi.basisFun ℤ_[p] V.ι).span_eq
  rw [this, alog_unique, Nat.cast_zero]

/-- Comparing based weights via the exact sequence. -/
lemma from_raft (f : V.Flow) [Finite κ] (x : κ → (W).Z1)
    (hx : Based p (V.raftInc p q) (H1.mk ∘ x)) :
    let y := Sum.elim (cobAt atlas (profile V) p q) (emb ∘ x)
    Based p (lead (V.sponge p q)) y ∧
    weight p (lead (V.sponge p q)) y = weight p (V.raftInc p q) (H1.mk ∘ x) := by
  let u := emb ∘ₗ (W).coboundary
  let b : V.ι → W := fun i => Pi.single i 1
  suffices
      Based p (lead (V.sponge p q)) (Sum.elim (u ∘ b) (emb ∘ x)) ∧
      weight p (lead (V.sponge p q)) (Sum.elim (u ∘ b) (emb ∘ x)) =
        weight p (V.raftInc p q) (H1.mk ∘ x)
    from this

  -- Extend the class map linearly to all functions for convenience.
  obtain ⟨v, hv⟩ := LinearMap.exists_extend (H1.mk (M := W))
  have he z : v (emb z) = H1.mk z := DFunLike.congr_fun hv z
  have vo : v ∘ emb ∘ x = H1.mk ∘ x := funext fun _ => he _

  obtain ⟨hb, b0⟩ := standard V p q
  have inj : Injective (inlat V p q) :=
    fun _ _ h => cob_inj T (f.lattice_h0 p q) (congrArg (unpack V p q) h)
  have ex := proj_exact V p q
  have sur := proj_surj V p q
  have := hx.fg
  have fg : Module.Finite R L := .of_exact ex sur

  have hy : Based p (lead (V.sponge p q)) (Sum.elim (u ∘ b) (emb ∘ x)) := by
    refine ⟨fg, ?_, independent_sum v ?_ ?_ (by rw [vo]; exact hx.indep), ?_⟩
    · rw [Nat.card_sum, hb.card, hx.card]
      exact finrank_add inj ex sur
    · exact hb.indep.map' u (LinearMap.ker_eq_bot.mpr
        (Subtype.val_injective.comp (cob_inj W (f.h0 p q))))
    · intro i
      exact (he _).trans (H1.mk_coboundary _)
    · rw [full_lead]
      rintro (i | i)
      · exact (V.mem_sponge p q _).mpr (by erw [H1.mk_coboundary]; exact Submodule.zero_mem _)
      · exact (V.mem_sponge p q _).mpr (by rw [← V.span_raftInc]; exact hx.spans i)

  refine ⟨hy, ?_⟩
  rw [← vo] at hx ⊢
  rw [weight_exact inj ex sur u v _ _ hb hy hx, b0, zero_add]
  · intro z
    exact congrArg emb ((X).zInc.Z1_coboundary z)
  · intro z
    exact ((X).zInc.H1_mk _).trans (he _).symm

end Integral

/-! ## Local fees and total -/

/-- Local fee with cocycles on a tangent basis. -/
public lemma fee_same [Finite κ] (f : V.Flow)
    (t : Module.Basis κ K (V.tangent p)) (x : κ → (V.localRep p).V.Z1)
    (hx : ∀ i, V.bub p (t i) = H1.mk (x i))
    (m : ℤ) :
    Fee (profile V) p (LocalCondition atlas (profile V) p p)
      (Sum.elim (cobAt atlas (profile V) p p) (fun i g => x i g)) m ↔
      m = weight p (V.raftInc p p) (V.bub p ∘ t) := by
  have e : V.bub p ∘ t = H1.mk ∘ x := funext hx
  have b := f.based_raft t
  rw [e] at b ⊢
  obtain ⟨h, w⟩ := from_raft V p p f x b
  rw [← w]
  exact fee_iff _ (local_iff V p p) (full_lead ..) h m

/-- Fee away from p. -/
public lemma fee_away (f : V.Flow) (hq : q ≠ p) (m : ℤ) :
    Fee (profile V) p (LocalCondition atlas (profile V) p q)
      (cobAt atlas (profile V) p q) m ↔ m = alog p (V.raft p q) := by
  let x : Empty → (V.atPrime q p).V.Z1 := Empty.elim
  have := f.finite_raft hq
  have hx : Based p (V.raftInc p q) (H1.mk ∘ x) :=
    ⟨inferInstance, (Nat.card_of_isEmpty).trans ((FGP.finite_iff p _).mp this).symm,
      linearIndependent_empty_type, fun i => i.elim⟩
  obtain ⟨h, w⟩ := from_raft V p q f x hx
  refine (fee_iff _ (local_iff V p q) (full_lead ..)
    (h.reindex (Equiv.sumEmpty _ _).symm) m).trans ?_
  rw [h.weight_reindex, w,
    hx.weight_of_lifts_one (x := Empty.elim) (fun i => i.elim),
    Set.range_eq_empty, Submodule.span_empty, alog_congr p
      (Submodule.quotEquivOfEqBot («R» := R) (M := V.raft p q) _ rfl).toEquiv]

/-- Explicit tally is the internal exponent. -/
public theorem tally_iff [Finite ι] [Finite κ] {Ω S : Finset Nat.Primes} {δ : ℚ}
    (f : V.Flow) (h : V.Small Ω p) (hf : V.Frost p)
    {z : ι → Γ → V.ι → K}
    (card : Nat.card ι = Module.finrank K (V.tangent p))
    (hz : ∀ i, z i ∈ V.pool p) (hi : LinearIndependent K z)
    (t : Module.Basis κ K (V.tangent p)) (x : κ → (V.localRep p).V.Z1)
    (hx : ∀ i, V.bub p (t i) = H1.mk (x i))
    (he : p ∉ S → V.crys p = δ) (m : ℤ) :
    Tally atlas (profile V) p S δ z (fun i g => x i g) m ↔
      m = V.thawIx S p z t := by
  have b := beta_iff f h hf card hz hi
  have a := fee_same f t x hx
  have o q (hq : q ∈ S.erase p) := fee_away f (Finset.mem_erase.mp hq).1
  rw [Coeff.thawIx, ite_congr (c := p ∈ S) (v := padicValRat p δ) rfl (fun _ => rfl)
    (fun hp => by rw [he hp, Padic.valuation_ratCast])]
  constructor
  · rintro ⟨_, _, _, hb, ha, ho, rfl⟩
    rw [(b _).mp hb, (a _).mp ha,
      Finset.sum_congr rfl (fun q hq => (o q hq _).mp (ho q hq))]
  · rintro rfl
    exact ⟨_, _, fun q => alog p (V.raft p q), (b _).mpr rfl, (a _).mpr rfl,
      fun q hq => (o q hq _).mpr rfl, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
