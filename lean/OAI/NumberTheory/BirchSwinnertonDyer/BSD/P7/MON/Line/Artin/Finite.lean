module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTSecond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Converse for finite characters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin

open CFT Common Filter Topology Function

variable {K : Type} [Field K] [NumberField K] [Places K]

open CRep

variable {n : ℕ} {S : Finset Nat.Primes}

lemma detector (Y : CRep ℤ (GalS K S)) [Finite Y] [DiscreteTopology Y] (cy : CyclicOf n Y) :
    (∃ p : Y.cartier Y →+ QModZ, Injective p) ∧
      ∀ g f, (Y.cartier Y).ρ g f = f := by
  have := cy.cyclic
  obtain ⟨x, hx⟩ := IsAddCyclic.exists_generator (α := Y)
  have ext (f g : Y.cartier Y) (he : f x = g x) : f = g := by
    apply cartier_ext
    intro y
    obtain ⟨k, rfl⟩ := hx y
    rw [map_zsmul, map_zsmul, he]
  refine ⟨⟨cy.embed.comp { toFun := fun f => f x, map_zero' := rfl, map_add' := by intros; rfl },
    fun f g h => ext f g (cy.injective_embed h)⟩, fun g f => ?_⟩
  obtain ⟨k, hk⟩ := hx (f x)
  have eq (y) : f y = k • y := by
    obtain ⟨m, rfl⟩ := hx y
    rw [map_zsmul, ← hk, smul_comm]
  apply ext
  rw [cartier_ρ, eq, map_zsmul, eq x]
  simp

/-- Inject trivial-action H¹ into characters at level (S,n). -/
lemma lower (D : CRep ℤ (GalS K S)) [DiscreteTopology D]
    (triv : ∀ g x, D.ρ g x = x) (kill : KilledBy n D) (p : D →+ QModZ) (hp : Injective p) :
    ∃ f : D.H 1 → Targets K S n, Injective f ∧ ∀ x, ∃ θ, ExactMatch θ (f x).val := by
  choose z hz using fun x => H1.mk_surjective (D.h1Equiv x)
  let θ (x : D.H 1) : GalAbs K →* QZ :=
    { toFun := fun σ => Multiplicative.ofAdd (p (z x (GalS.proj K S σ)))
      map_one' := by simp
      map_mul' := by intros; rw [map_mul, (z x).mul, triv, map_add]; rfl }
  have ok x : Small (θ x) := by
    let a := z x
    exact ((isOpen_discrete {y | p y = 0}).preimage a.continuous).preimage
      (GalS.proj K S).continuous
  have lift x : ∃ A : Targets K S n, ExactMatch (θ x) A.val := by
    obtain ⟨A, h⟩ := forward _ (ok x)
    refine ⟨⟨A, h.c, fun a => ?_, fun v hv => (h.linked.unram v).mp ?_⟩, h⟩
    · obtain ⟨σ, hσ⟩ := show A a ∈ (θ x).range by rw [h.range]; exact ⟨_, rfl⟩
      rw [← hσ]
      change n • p _ = 0
      rw [← map_nsmul, kill, map_zero]
    · intro σ hσ
      have e : GalS.proj K S σ = 1 := GalRam.inertia_proj v hv hσ
      change p (z x (GalS.proj K S σ)) = 0
      rw [e, (z x).one, map_zero]
  choose f hf using lift
  refine ⟨f, fun x y e => D.h1Equiv.injective ?_, fun x => ⟨_, hf x⟩⟩
  have eq : θ x = θ y := Weak.unique (hf x).toWeak (by rw [e]; exact (hf y).toWeak)
  rw [← hz, ← hz]
  apply congrArg
  ext g
  obtain ⟨σ, rfl⟩ := GalRam.proj_surjective K S g
  exact hp (DFunLike.congr_fun eq σ)

lemma backward_level (hn : SupportedOn S n) (h : PrincipalOut K S) (c : Clears (Splaces K S))
    (A : Targets K S n) : ∃ θ, ExactMatch θ A.val := by
  have := NeZero.mk hn.ne_zero
  let Y := muS K n hn
  let r : Ref K := Place.prolong
  have cy : CyclicOf n Y := ⟨hn.ne_zero, inferInstance, muS.card ..⟩
  obtain ⟨⟨p, hp⟩, ht⟩ := detector Y cy
  obtain ⟨f, hf, match_f⟩ := lower _ ht (Y.killed_cartier Y cy.killed) p hp
  obtain ⟨g, hg⟩ := upper hn r h c
  have := Y.finite_Hc r (cy.killed.admissible hn) 2
  have surj : Surjective (g ∘ f) :=
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨hg.comp hf, ((QModZ.card_dual _).trans (Y.card_Hc_two r hn cy.killed)).symm⟩).2
  obtain ⟨x, hx⟩ := surj (g A)
  rw [← hg hx]
  exact match_f x

lemma cover {P : Set (Place K)} (h : P.Finite) :
    ∀ᶠ S in atTop, ∀ v ∈ P, v ∈ Splaces K S := by
  apply (eventually_all_finite h).mpr
  rintro (v|v) -
  · filter_upwards [eventually_ge_atTop ({v.p} : Finset Nat.Primes)] with S hs
    exact hs (Finset.mem_singleton_self _)
  · exact .of_forall fun _ => trivial

lemma backward (A : Classes K →* QZ) (h : Small A) : ∃ θ, ExactMatch θ A := by
  have := finite_mod_open _ h
  have hn : A.ker.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨P, fp, hp⟩ := clears_exists (K := K)
  -- Restricted product basis as in CFT.Ray.tail.
  have t : q ⁻¹' (A.ker : Set (Classes K)) ∈ 𝓝 1 :=
    (h.preimage open_q.continuous).mem_nhds (by simp)
  obtain ⟨B, ⟨b, e⟩, s⟩ := (RP.basis U_open _).mem_iff.mp t
  obtain ⟨T, hs, cp, cb⟩ := ((eventually_supportedOn hn).and
    ((cover fp).and (cover (mem_cofinite.mp e)))).exists
  obtain ⟨S, ts, po⟩ := exists_principalOut K T
  have c : Clears (Splaces K S) := hp.mono fun v hv => Splaces_mono ts (cp v hv)
  refine backward_level (hs.mono ts) po c ⟨A, h, fun x => ?_, fun v hv x hx => ?_⟩
  · rw [← map_pow]
    exact A.ker.pow_index_mem x
  · have eq : B (.finite v) = U (.finite v) :=
      of_not_not fun h => hv (ts (cb (.finite v) h))
    refine s (show inject (.finite v) x ∈ _ from fun w => ?_)
    by_cases hw : w = .finite v
    · subst w; rw [inject_same, eq]; exact (U_finite v x).mpr hx
    · rw [inject_ne _ _ _ hw]
      exact mem_of_mem_nhds (b w)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin
