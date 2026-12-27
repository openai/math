module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Tone

/-!
# Unit volumes by character rows
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]
variable [Algebra K L] [Fintype G]
open scoped Classical

variable (σ : G ≃* Gal(L/K)) (w : InfinitePlace L)

section
variable {A : Type} [CommGroup A] {ι : Type} [Fintype ι]

private lemma gen_basic [Module.Free ℤ (Additive A)] [Module.Finite ℤ (Additive A)]
    (h : Module.finrank ℤ (Additive A) ≤ Fintype.card ι)
    (H : Subgroup A) :
    ∃ u : ι → A, Subgroup.closure (Set.range u) = H := by
  let P := AddSubgroup.toIntSubmodule H.toAddSubgroup
  let b := Module.finBasis ℤ P
  obtain ⟨e⟩ : Nonempty (Fin (Module.finrank ℤ P) ↪ ι) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact P.finrank_le.trans h)
  let c : ι → P := extend e b (fun _ => 0)
  have top : Submodule.span ℤ (Set.range c) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨e i, e.injective.extend_apply _ _ _⟩
  refine ⟨fun i => Additive.toMul (c i).val,
    Subgroup.toAddSubgroup.injective (AddSubgroup.toIntSubmodule.injective ?_)⟩
  rw [Subgroup.toAddSubgroup_closure, AddSubgroup.toIntSubmodule_closure]
  change Submodule.span ℤ (Set.range (P.subtype ∘ c)) = P
  rw [Set.range_comp, ← Submodule.map_span, top, Submodule.map_subtype_top]

end

variable [NumberField L] [IsGalois K L] [Subsingleton (InfinitePlace K)]

include σ in
private lemma gen (hw : w.IsUnramified K) (H : Subgroup (𝓞 L)ˣ) (ht : Units.torsion L ≤ H) :
    ∃ u : Away G → (𝓞 L)ˣ,
      Subgroup.closure (Set.range u) ⊔ Units.torsion L = H := by
  have hc : Units.rank L = Fintype.card (Away G) := by
    rw [Units.rank, ← Fintype.card_congr (places σ w hw)]
    simp [Away, Fintype.card_subtype_compl]
  obtain ⟨v, hv⟩ := gen_basic ((Units.finrank_modTorsion L).trans hc).le
    (H.map (QuotientGroup.mk' (Units.torsion L)))
  choose u hu using fun i => QuotientGroup.mk'_surjective _ (v i)
  refine ⟨u, ?_⟩
  have m : (Subgroup.closure (Set.range u)).map (QuotientGroup.mk' (Units.torsion L)) =
      H.map (QuotientGroup.mk' (Units.torsion L)) := by
    rw [MonoidHom.map_closure, ← Set.range_comp, show _ ∘ u = v from funext hu, hv]
  have e := congrArg (Subgroup.comap (QuotientGroup.mk' (Units.torsion L))) m
  rwa [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_eq_left.mpr ht] at e

variable (p : Nat.Primes) (H : Subgroup Lˣ)

section
omit [NumberField L] [IsGalois K L] [Subsingleton (InfinitePlace K)]

private lemma lift (hin : H ≤ (Rill.rise L).range)
    (u : Away G → (𝓞 L)ˣ)
    (hu : Subgroup.closure (Set.range u) ⊔ Units.torsion L = H.comap (Rill.rise L))
    {x} (hx : x ∈ H) :
    ∃ c : Away G → ℤ, ∀ i,
      ∑ j, pitch σ w u i j * c j = tone σ w (offset i) x := by
  let E : Subgroup Lˣ := {
    carrier := {z | ∃ c : Away G → ℤ, ∀ i,
      ∑ j, pitch σ w u i j * c j = tone σ w (offset i) z}
    one_mem' := ⟨0, by simp [tone_one]⟩
    mul_mem' := by
      rintro a b ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c + d, fun i => by simp [mul_add, Finset.sum_add_distrib, hc, hd, tone_mul]⟩
    inv_mem' := by
      rintro a ⟨c, hc⟩
      exact ⟨-c, fun i => by simp [hc, tone_inv]⟩ }
  obtain ⟨x, rfl⟩ := hin hx
  suffices H.comap (Rill.rise L) ≤ E.comap (Rill.rise L) from @this x hx
  rw [← hu, sup_le_iff, Subgroup.closure_le]
  constructor
  · rintro _ ⟨j, rfl⟩
    exact ⟨fun k => if k = j then 1 else 0, fun i => by simp; rfl⟩
  · exact fun t ht => ⟨0, fun i => by simp [tone_torsion σ w _ ht]⟩

/-- Size of log row on H. -/
def loud (ξ : Ch G) : ℝ :=
  ⨆ x : H, tint p (tone σ w ξ x)

/-- Row cost. -/
@[expose] def volume (ξ : Ch G) : ℝ := (loud σ w p H ξ)⁻¹

/-- Sizes with their attainers. -/
structure Score : Prop where
  le (ξ : Ch G) (hξ : ξ ≠ 1) : ∀ {x}, x ∈ H → tint p (tone σ w ξ x) ≤ loud σ w p H ξ
  get (ξ : Ch G) (hξ : ξ ≠ 1) : ∃ x ∈ H, tint p (tone σ w ξ x) = loud σ w p H ξ

lemma Score.nonneg (s : Score σ w p H) (ξ : Ch G) (hξ : ξ ≠ 1) :
    0 ≤ loud σ w p H ξ :=
  ((tint p).nonneg _).trans (s.le ξ hξ H.one_mem)

section Pack
variable (u : Away G → (𝓞 L)ˣ)
variable (hin : H ≤ (Rill.rise L).range)
variable (hu : Subgroup.closure (Set.range u) ⊔ Units.torsion L = H.comap (Rill.rise L))

omit [Fintype G] in
include hu in
private lemma pack_mem (j : Away G) : Rill.rise L (u j) ∈ H := by
  rw [← Subgroup.mem_comap, ← hu]
  exact (mul_one (u j)) ▸ Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨j, rfl⟩) (one_mem _)

include hu hin

private lemma pack_max (ξ : Ch G) (hξ : ξ ≠ 1) :
    (∀ x ∈ H, tint p (tone σ w ξ x) ≤ loud σ w p H ξ) ∧
      ∃ x ∈ H, tint p (tone σ w ξ x) = loud σ w p H ξ := by
  obtain ⟨i, hi⟩ := offset.surjective (⟨ξ, hξ⟩ : Away (Ch G))
  rw [show ξ = (offset i).val from congrArg Subtype.val hi.symm]
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => tint p (pitch σ w u i j)) ⟨i, Finset.mem_univ i⟩
  have le (x : H) : tint p (tone σ w (offset i) x) ≤ tint p (pitch σ w u i j) := by
    obtain ⟨c, hc⟩ := lift σ w H hin u hu x.property
    rw [← hc]
    refine tint_sum p ((tint p).nonneg _) (fun k => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right ((tint p).nonneg _) (tint_int p _)).trans
      (hj _ (Finset.mem_univ k))
  have e : loud σ w p H (offset i) = tint p (pitch σ w u i j) := by
    apply le_antisymm (ciSup_le le)
    exact le_ciSup ⟨_, Set.forall_mem_range.mpr le⟩ ⟨_, pack_mem H u hu j⟩
  rw [e]
  exact ⟨fun x hx => le ⟨x, hx⟩, _, pack_mem H u hu j, rfl⟩

private lemma pack_score : Score σ w p H :=
  ⟨fun ξ hξ x => (pack_max σ w p H u hin hu ξ hξ).1 x,
    fun ξ hξ => (pack_max σ w p H u hin hu ξ hξ).2⟩

variable (hs : ∀ g, ∀ x ∈ H, un (σ g).toRingHom x ∈ H)
include hs

private lemma pack_solo (k : Away G) {x} (hx : x ∈ H) :
    ∃ c : Away G → ℂ, (∀ j, tint p (c j) ≤ 1) ∧
      ∀ i, ∑ j, pitch σ w u i j * c j =
        if i = k then Fintype.card G * tone σ w (offset k) x else 0 := by
  choose d hd using fun g => lift σ w H hin u hu (hs g x hx)
  refine ⟨fun j => ∑ g : G, d g j * ((offset k).val g : ℂ), fun j => ?_, fun i => ?_⟩
  · refine tint_sum p zero_le_one (fun g => ?_)
    rw [map_mul, tint_char, mul_one]
    exact tint_int _ _
  · simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hd, tone_un]
    calc
      _ = (∑ g : G, ((offset k).val g : ℂ) * ((offset i).val g : ℂ)⁻¹) *
          tone σ w (offset i) x := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [chord]
        by_cases e : i = k
        · subst k; simp
        · simp [Subtype.val_inj, e, Ne.symm e]

private lemma pack_rows (hp : p.val.Coprime (Nat.card G)) :
    tint p (pitch σ w u).det =
      ∏ ξ : Away (Ch G), loud σ w p H ξ := by
  have h := pack_score σ w p H u hin hu
  rw [← Equiv.prod_comp offset]
  apply le_antisymm
  · exact tint_det p _ _ (fun i => h.nonneg _ _ _ _ _ (offset i).property)
      (fun i j => h.le _ (offset i).property (pack_mem H u hu j))
  choose x hx he using fun i => h.get _ (offset i).property
  choose c hc hc' using fun k => pack_solo σ w p H u hin hu hs k (hx k)
  let C : Matrix (Away G) (Away G) ℂ := .of (fun j k => c k j)
  have e : pitch σ w u * C =
      Matrix.diagonal (fun i => Fintype.card G * tone σ w (offset i) (x i)) := by
    ext i k
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    change ∑ j, pitch σ w u i j * c k j = _
    rw [hc']
    split
    · subst i; rfl
    · rfl
  have lo : tint p (pitch σ w u * C).det ≤ tint p (pitch σ w u).det := by
    rw [Matrix.det_mul, map_mul]
    exact mul_le_of_le_one_right ((tint p).nonneg _)
      (tint_det_one p _ (fun j k => hc k j))
  rw [e, Matrix.det_diagonal, map_prod] at lo
  simpa only [map_mul, ← Nat.card_eq_fintype_card, tint_nat p hp, he, one_mul] using lo

end Pack

end

structure Roll extends Score σ w p H where
  ne (ξ : Ch G) : ξ ≠ 1 → volume σ w p H ξ ≠ 0
  total : ∏ ξ : Away (Ch G), volume σ w p H ξ =
    cost p ((H.comap (Rill.rise L)).index * Units.regulator L)

/-- Volume of a finite-index unit subgroup. -/
theorem roll (hp : p.val.Coprime (Nat.card G)) (hw : w.IsUnramified K)
    (hin : H ≤ (Rill.rise L).range)
    (hs : ∀ g, ∀ x ∈ H, un (σ g).toRingHom x ∈ H)
    (ht : Units.torsion L ≤ H.comap (Rill.rise L))
    (hi : (H.comap (Rill.rise L)).index ≠ 0) :
    Roll σ w p H := by
  obtain ⟨u, hu⟩ := gen σ w hw _ ht
  have e := pitch_det σ w hp hw u
  rw [hu, pack_rows σ w p H u hin hu hs hp, ← Finset.prod_inv_distrib] at e
  refine ⟨pack_score σ w p H u hin hu, fun ξ hξ => ?_, e.symm⟩
  have hn := mul_ne_zero (Nat.cast_ne_zero.mpr hi) (Units.regulator_ne_zero L)
  rw [← map_ne_zero (cost p), e, Finset.prod_ne_zero_iff] at hn
  exact hn ⟨ξ, hξ⟩ (Finset.mem_univ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
