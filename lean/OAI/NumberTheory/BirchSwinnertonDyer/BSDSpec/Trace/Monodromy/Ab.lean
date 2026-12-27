module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Track

/-!
# Abelian parts and compatibility operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Filter Topology
open Abelian Function
open scoped RepNotation

section
variable {G : Type} [Group G] {V W : Rho G}

private abbrev fixPart (V : Rho G) := Representation.invariants (V.ρ.comp (commutator G).subtype)

private def ab_inc (V : Rho G) : (ab V).ρ →ᵣ V.ρ :=
  .ofLinearMap (fixPart V).subtype fun _ _ => rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

lemma ab_semilinear (σ : ℂ ≃+* ℂ) (e : V ≃ₛₗ[(σ : ℂ →+* ℂ)] W)
    (h : ∀ g x, e (V.ρ g x) = W.ρ g (e x)) :
    ∃ d : (ab V) ≃ₛₗ[(σ : ℂ →+* ℂ)] (ab W), ∀ g x, d ((ab V).ρ g x) = (ab W).ρ g (d x) := by
  have hf (x : V) : x ∈ fixPart V ↔ e x ∈ fixPart W :=
    forall_congr' fun n => by
      change V.ρ n x = x ↔ W.ρ n (e x) = e x
      rw [← h, e.injective.eq_iff]
  refine ⟨e.ofSubmodules (fixPart V) (fixPart W) ?_, fun g x => Subtype.ext (h g x.val)⟩
  refine SetLike.ext (fun y => ?_)
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hf x).mp hx
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact fun hy => ⟨x, (hf x).mpr hy, rfl⟩

lemma ab_iso (h : V.Iso W) : (ab V).Iso (ab W) := by
  obtain ⟨e⟩ := h
  obtain ⟨d, hd⟩ := ab_semilinear (V := V) (W := W) (.refl _) e.toLinearEquiv
    (fun _ _ => e.comm ..)
  exact ⟨.ofLinearEquiv d hd⟩

lemma ab_prod (V W : Rho G) : (ab (V.prod W)).Iso ((ab V).prod (ab W)) := by
  let e : fixPart (V.prod W) ≃ₗ[ℂ] fixPart V × fixPart W :=
    { toFun := fun x =>
        (⟨x.val.1, fun g => congrArg Prod.fst (x.property g)⟩,
          ⟨x.val.2, fun g => congrArg Prod.snd (x.property g)⟩)
      invFun := fun y =>
        ⟨(y.1.val, y.2.val), fun g => Prod.ext (y.1.property g) (y.2.property g)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨.ofLinearEquiv e (fun _ _ => rfl)⟩

lemma ab_twist (V : Rho G) (χ : G →* ℂ) : (ab (V.twist χ)).Iso ((ab V).twist χ) := by
  have hc (g : commutator G) : χ g = 1 :=
    congrArg Units.val (Abelianization.commutator_subset_ker χ.toHomUnits g.prop)
  have he : fixPart (V.twist χ) = fixPart V := by
    refine SetLike.ext (fun x => forall_congr' fun g => ?_)
    change (V.twist χ).ρ g x = x ↔ V.ρ g x = x
    rw [Rho.rho_twist, hc, one_smul]
  exact ⟨.ofLinearEquiv (LinearEquiv.ofEq _ _ he) (fun _ _ => rfl)⟩

lemma ab_line (χ : G →* ℂ) : (ab (Rho.line χ)).Iso (.line χ) := by
  let e : fixPart (Rho.triv G) ≃ₗ[ℂ] (Rho.triv G) :=
    { toLinearMap := (fixPart _).subtype
      invFun := fun x => ⟨x, fun _ => rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : (ab (Rho.triv G)).Iso (Rho.triv G) := ⟨.ofLinearEquiv e (fun _ _ => rfl)⟩
  exact (ab_twist _ χ).trans (he.twist χ)

private lemma scalar_of_comm (h : V.Irred) (hc : commutator G ≤ V.ρ.ker) :
    ∃ χ : G →* ℂ, ∀ g, V.ρ g = χ g • (1 : Module.End ℂ V) := by
  have hh (g g' : G) : V.ρ (g * g') = V.ρ (g' * g) := by
    apply Rho.rho_eq
    rw [mul_inv_rev, ← mul_assoc]
    exact hc (Subgroup.commutator_mem_commutator trivial trivial)
  let r : G →* (V.ρ →ᵣ V.ρ) :=
    { toFun := fun g => .mk (V.ρ g) (fun u => by
        change V.ρ g * V.ρ u = V.ρ u * V.ρ g
        rw [← map_mul, ← map_mul, hh])
      map_one' := by ext x; exact DFunLike.congr_fun (map_one V.ρ) x
      map_mul' := by intro g u; ext x; exact DFunLike.congr_fun (map_mul V.ρ g u) x }
  let e := RingEquiv.ofBijective (algebraMap ℂ (V.ρ →ᵣ V.ρ))
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
  refine ⟨e.symm.toRingHom.toMonoidHom.comp r, fun g => ?_⟩
  exact congrArg (fun f => f.toLinearMap) (e.apply_symm_apply (r g)).symm

lemma line_of_ab_ne (hs : V.Semisimple) (hd : (ab V).dim ≠ 0) :
    ∃ χ, (Rho.line χ).homDim V ≠ 0 := by
  have hi : Injective (ab_inc V) := Subtype.val_injective
  have hs' := hs.of_injective (ab_inc V) hi
  obtain ⟨S, hS, hn⟩ := exists_factor hs' hd
  obtain ⟨_, e⟩ := hs'.split_irred hS hn
  obtain ⟨j, hj⟩ := (prod_injections e).1
  have hc : commutator G ≤ (ab V).ρ.ker := by
    intro g hg
    exact LinearMap.ext fun x => Subtype.ext (x.property ⟨g, hg⟩)
  obtain ⟨χ, hχ⟩ := scalar_of_comm hS (hc.trans (le_ker_inj j hj))
  have : Nontrivial S := Module.finrank_pos_iff.mp hS.pos_dim
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  let f : (Rho.line χ).ρ →ᵣ S.ρ :=
    .ofLinearMap (LinearMap.toSpanSingleton ℂ S x) (fun g y => by
      rw [hχ]
      exact mul_smul _ _ _)
  refine ⟨χ, (Module.finrank_pos_iff.mpr ?_).ne'⟩
  refine ⟨(ab_inc V).comp (j.comp f), 0, fun hz => ?_⟩
  have h1 : f (1 : ℂ) = x := one_smul ℂ x
  apply hx
  apply hj
  apply hi
  rw [map_zero, map_zero, ← h1]
  exact DFunLike.congr_fun hz _

end

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {E : IntermediateField ℚ ℂ} {V W : Rho (Galois K)}
variable {ℓ ℓ' : Nat.Primes}

lemma Link.match_top : Link ℓ ℓ' V W ↔ Match (standard K) ℓ ℓ' ⊤ V W := by
  constructor
  · intro h v a b
    exact ⟨(h v a b).1, fun hu => ⟨(h v a b).2 hu, fun _ => trivial⟩⟩
  · intro h v a b
    exact ⟨(h v a b).1, fun hu => ((h v a b).2 hu).1⟩

lemma Link.zero (h : V.dim = 0) (k : W.dim = 0) : Link ℓ ℓ' V W := by
  have empty (X : Rho (Galois K)) (h : X.dim = 0) :
      X.ρ.ker = ⊤ ∧ ∀ g, X.roots g = 0 := by
    have : Subsingleton X := Module.finrank_zero_iff.mp h
    exact ⟨top_unique fun _ _ => LinearMap.ext fun _ => Subsingleton.elim ..,
      fun g => Multiset.card_eq_zero.mp ((X.card_roots g).trans h)⟩
  intro v _ _
  obtain ⟨a, b⟩ := empty V h
  obtain ⟨c, d⟩ := empty W k
  rw [a, b, c, d]; simp

namespace Match
variable {A B A' B' : Rho (Galois K)}

lemma iso (h : Match (standard K) ℓ ℓ' E A B) (e : V.Iso A) (e' : W.Iso B) :
    Match (standard K) ℓ ℓ' E V W := by
  intro v a b
  rw [e.ker_eq, e'.ker_eq, e.roots_eq, e'.roots_eq]
  exact h v a b

lemma prod (h : Match (standard K) ℓ ℓ' E A A') (k : Match (standard K) ℓ ℓ' E B B') :
    Match (standard K) ℓ ℓ' E (A.prod B) (A'.prod B') := by
  intro v a b
  rw [Rho.ker_prod, Rho.ker_prod, le_inf_iff, le_inf_iff, Rho.roots_prod, Rho.roots_prod]
  obtain ⟨e, r⟩ := h v a b
  obtain ⟨e', r'⟩ := k v a b
  exact ⟨and_congr e e', fun ⟨hx, hy⟩ => ⟨congrArg₂ (· + ·) (r hx).1 (r' hy).1,
    (r hx).2.add (r' hy).2⟩⟩

lemma ab_sum (h : Match (standard K) ℓ ℓ' E (ab A) (ab A'))
    (k : Match (standard K) ℓ ℓ' E (ab B) (ab B')) (e : V.Iso (A.prod B)) (e' : W.Iso (A'.prod B')) :
    Match (standard K) ℓ ℓ' E (ab V) (ab W) :=
  (h.prod k).iso ((ab_iso e).trans (ab_prod _ _)) ((ab_iso e').trans (ab_prod _ _))

variable [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ]

private lemma unram_twist (m : ℕ) (v : FPlace K) (a : v.p ≠ ℓ) :
    v.inertia ≤ (V.twist (cyclo K ℓ ^ m)).ρ.ker ↔ v.inertia ≤ V.ρ.ker :=
  forall_congr' fun g => forall_congr' fun hg => by
    rw [MonoidHom.mem_ker, Rho.rho_twist, MonoidHom.pow_apply,
      cyclo_inertia v a hg, one_pow, one_smul]
    rfl

lemma untwist {m : ℕ} (h : Match (standard K) ℓ ℓ' E (V.twist (cyclo K ℓ ^ m)) (W.twist (cyclo K ℓ' ^ m))) :
    Match (standard K) ℓ ℓ' E V W := by
  intro v a b
  change FPlace K at v
  have h' := h v a b
  rw [unram_twist _ _ a, unram_twist _ _ b, Rho.roots_twist, Rho.roots_twist,
    MonoidHom.pow_apply, MonoidHom.pow_apply, cyclo_frob v a, cyclo_frob v b] at h'
  refine ⟨h'.1, fun hu => ?_⟩
  obtain ⟨eq, ra⟩ := h'.2 hu
  have inv (Λ : Multiset ℂ) :
      ((Λ.map ((v.q : ℂ)^m * ·)).map (((v.q : ℂ)^m)⁻¹ * ·)) = Λ := by
    have hn : (v.q : ℂ)^m ≠ 0 := pow_ne_zero _ (by exact_mod_cast v.q_pos.ne')
    simp [hn]
  rw [← inv (V.roots v.arithFrob), ← inv (W.roots v.arithFrob)]
  exact ⟨by rw [eq], ra.scale (inv_mem (pow_mem (natCast_mem _ _) _))⟩

lemma ab_untwist {m : ℕ}
    (h : Match (standard K) ℓ ℓ' E
      (ab (V.twist (cyclo K ℓ ^ m))) (ab (W.twist (cyclo K ℓ' ^ m)))) :
    Match (standard K) ℓ ℓ' E (ab V) (ab W) :=
  (h.iso (ab_twist _ _).symm (ab_twist _ _).symm).untwist

end Match

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
