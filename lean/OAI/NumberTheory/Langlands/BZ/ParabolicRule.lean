module

public import OAI.NumberTheory.Langlands.BZ.IndRule.IndRuleProduct
public import OAI.NumberTheory.Langlands.BZ.Lower
public import OAI.NumberTheory.Langlands.BinaryLower
import OAI.NumberTheory.Langlands.BZ.LowerBasic
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.JacquetBasic

/-!
# Upper and lower parabolic induction rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Topology.Langlands

open MGL Filter _root_.Topology

/-- Induction rule on a subgroup with Levi projection and weight. -/
def IndRule.ofSubgroup {G M : Type} [Group G] [Group M] {H : Subgroup G}
    (p : H →* M) (χ : M →* ℂˣ) : IndRule G M where
  rel g m a := ∃ h, (h : H).val = g ∧ p h = m ∧ χ (p h) = a
  one := ⟨1, rfl, map_one _, by simp⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨h, rfl, rfl, rfl⟩ ⟨k, rfl, rfl, rfl⟩
    exact ⟨h * k, rfl, map_mul .., by simp⟩
  inv := by
    rintro _ _ _ ⟨h, rfl, rfl, rfl⟩
    exact ⟨h⁻¹, rfl, map_inv .., by simp⟩

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {a b n : ℕ}
variable (h : a + b = n)

local notation "M" => MGL a K × MGL b K
local notation "S" => Blocks.bin a b h

def upperRule : IndRule (MGL n K) (M) :=
  .ofSubgroup (proj₂ a b h) deltaHalf.toMonoidHom

def lowerRule : IndRule (MGL n K) (M) :=
  .ofSubgroup (lowerProj₂ a b h) deltaHalf.toMonoidHom⁻¹

lemma upperRule_rel (p : (S).parabolic K) :
    (upperRule h).rel p.val (proj₂ a b h p) (deltaHalf (proj₂ a b h p)) :=
  ⟨p, rfl, rfl, rfl⟩

lemma lowerRule_rel (p : (S).lower K) :
    (lowerRule h).rel p.val (lowerProj₂ a b h p) (deltaHalf (lowerProj₂ a b h p))⁻¹ :=
  ⟨p, rfl, rfl, rfl⟩

lemma upperRule_block (m : M) :
    (upperRule h).rel (block₂ a b h m) m (deltaHalf m) := by
  simpa only [proj₂_block₂] using upperRule_rel h ⟨_, block₂_mem_parabolic h m⟩

lemma lowerRule_block (m : M) :
    (lowerRule h).rel (block₂ a b h m) m (deltaHalf m)⁻¹ := by
  simpa only [lowerProj₂_block₂] using lowerRule_rel h ⟨_, block₂_mem_lower h m⟩

lemma lowerRule_unipotent {u : MGL n K} (hu : u ∈ (S).lowerUnipotent K) :
    (lowerRule h).rel u 1 1 := by
  let p : (S).lower K := ⟨u, (S).lowerUnipotent_le_lower hu⟩
  have h0 := (mem_bin_lowerUnipotent_iff_lowerProj₂ h p).mp hu
  simpa only [h0, map_one, inv_one] using lowerRule_rel h p

lemma upperRule_unipotent {u : MGL n K} (hu : u ∈ (S).unipotent K) :
    (upperRule h).rel u 1 1 := by
  let p : (S).parabolic K := ⟨u, (S).unipotent_le_parabolic hu⟩
  have h0 := (mem_bin_unipotent_iff_proj₂ h p).mp hu
  simpa only [h0, map_one] using upperRule_rel h p

lemma upperRule_iff (g : MGL n K) (m : M) (w : ℂˣ) :
    (upperRule h).rel g m w ↔
    g * (block₂ a b h m)⁻¹ ∈ (S).unipotent K ∧ deltaHalf m = w := by
  constructor
  · rintro ⟨p, rfl, rfl, rfl⟩
    let b₀ : (S).parabolic K := ⟨_, block₂_mem_parabolic h (proj₂ a b h p)⟩
    refine ⟨(mem_bin_unipotent_iff_proj₂ h (p * b₀⁻¹)).mpr ?_, rfl⟩
    simp [b₀]
  · rintro ⟨hu, rfl⟩
    simpa only [inv_mul_cancel_right, one_mul] using
      (upperRule h).mul (upperRule_unipotent h hu) (upperRule_block h m)

lemma lowerRule_iff (g : MGL n K) (m : M) (w : ℂˣ) :
    (lowerRule h).rel g m w ↔
    (∃ X, transpose (rad₂ a b h X) * block₂ a b h m = g) ∧ (deltaHalf m)⁻¹ = w := by
  constructor
  · rintro ⟨p, rfl, rfl, rfl⟩
    obtain ⟨X, hX⟩ := (mem_bin_lowerUnipotent_iff h _).mp
      (mul_block₂_inv_lowerProj₂_mem h p)
    exact ⟨⟨X, by rw [← hX, inv_mul_cancel_right]⟩, rfl⟩
  · rintro ⟨⟨X, rfl⟩, rfl⟩
    simpa only [one_mul] using (lowerRule h).mul
      (lowerRule_unipotent h (transpose_rad₂_mem_lowerUnipotent h X))
      (lowerRule_block h m)

lemma cocompact_upperRule : (upperRule (K := K) h).Cocompact := by
  refine ⟨maxK n K, isCompact_maxK .., fun x => ?_⟩
  obtain ⟨p, k, rfl⟩ := (S).iwasawa x
  exact ⟨k.val, k.property, _, _, _, upperRule_rel h p, rfl⟩

lemma cocompact_lowerRule : (lowerRule (K := K) h).Cocompact := by
  refine ⟨maxK n K, isCompact_maxK .., fun x => ?_⟩
  obtain ⟨p, k, rfl⟩ := (S).iwasawa_lower x
  exact ⟨k.val, k.property, _, _, _, lowerRule_rel h p, rfl⟩

variable [IsUltrametricDist K]

lemma lifts_lowerRule : (lowerRule (K := K) h).Lifts where
  lift m := ⟨_, _, lowerRule_block h m⟩
  near hp := by
    have ht : Tendsto (block₂ (R := K) a b h) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_block₂ (R := K) h).tendsto 1
    filter_upwards [ht.eventually hp, eventually_eq_one_char (deltaHalf : (M) →ₜ* ℂˣ)]
      with m hm hm'
    exact ⟨_, by simpa only [hm', inv_one] using lowerRule_block h m, hm⟩

lemma induces_ind (σ : SmRep (M)) :
    (upperRule h).Induces (ind a b h σ) σ (indEval h σ) where
  left := by
    rintro _ _ _ ⟨p, rfl, rfl, rfl⟩
    exact indEval_mul h σ p
  right := indEval_ρ h σ
  ext := ind_ext h σ
  full f hf hsm := ⟨mkInd h σ f (fun p => hf (upperRule_rel h p)) hsm, fun _ => rfl⟩

variable (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

lemma induces_prodAt :
    (upperRule h).Induces (prodAt h π τ) (π.outer τ) (prodEval h π τ) :=
  induces_ind h (π.outer τ)

lemma induces_lowerProdAt :
    (lowerRule h).Induces (lowerProdAt h π τ) (π.outer τ) (lowerEval h π τ) where
  left := by
    rintro _ _ _ ⟨p, rfl, rfl, rfl⟩ x v
    rw [lowerEval_mul, ← Units.val_inv_eq_inv_val]
    rfl
  right := lowerEval_ρ h π τ
  ext := lowerProdAt_ext h π τ
  full f hf hsm := by
    have hu (u) (hu : u ∈ (S).lowerUnipotent K) (x) : f (u * x) = f x := by
      simpa using hf (lowerRule_unipotent h hu) x
    exact ⟨mkLower h π τ f hu (fun m x => by
        rw [← Units.val_inv_eq_inv_val]
        exact hf (lowerRule_block h m) x) hsm,
      fun _ => lowerEval_mkLower ..⟩

end

/-! ## Transport along block-preserving isomorphisms -/

section

variable {G H M N : Type} [Group G] [Group H] [Group M] [Group N]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]

lemma IndRule.Induces.pull {r : IndRule G M} {s : IndRule H N}
    {π : SmRep H} {σ : SmRep N} {E : H → π →ₗ[ℂ] σ}
    (hs : s.Induces π σ E)
    (e : G ≃ₜ* H) (p : M →ₜ* N) (hp : Function.Surjective p)
    (hr : ∀ g m w, s.rel (e g) (p m) w ↔ r.rel g m w) :
    r.Induces (π.pull e) (σ.pull p) (fun g => E (e g)) where
  left {g m w} h x v := by
    rw [map_mul]
    exact hs.left ((hr ..).mpr h) _ _
  right x k v := by rw [map_mul]; exact hs.right _ _ _
  ext h := hs.ext (e.surjective.forall.mpr h)
  full f hf hsm := by
    refine Exists.imp ?_ (hs.full (fun y => f (e.symm y)) ?_ ?_)
    · intro v hv x
      rw [hv, e.symm_apply_apply]
    · intro h n w hh y
      obtain ⟨g, rfl⟩ := e.surjective h
      obtain ⟨m, rfl⟩ := hp n
      rw [map_mul, e.symm_apply_apply]
      exact hf ((hr ..).mp hh) _
    · have ht : Tendsto e.symm (𝓝 1) (𝓝 1) := by simpa using! e.symm.continuous.tendsto 1
      exact (ht.eventually hsm).mono fun _ hk _ => by rw [map_mul, hk]

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {L : Type} [NontriviallyNormedField L] [LocalFld L]
variable {a b c d n : ℕ} {h : a + b = n} {h' : c + d = n}
variable {e : MGL n K ≃ₜ* MGL n L} {p : (MGL a K × MGL b K) →ₜ* (MGL c L × MGL d L)}

/-- An isomorphism of the ambient groups preserving the parabolic data. -/
structure BlockCompat (h : a + b = n) (h' : c + d = n)
    (e : MGL n K ≃ₜ* MGL n L) (p : (MGL a K × MGL b K) →ₜ* (MGL c L × MGL d L)) : Prop where
  surj : Function.Surjective p
  block (m) : e (block₂ a b h m) = block₂ c d h' (p m)
  unip (u) : e u ∈ (Blocks.bin c d h').unipotent L ↔ u ∈ (Blocks.bin a b h).unipotent K
  delta (m) : deltaHalf (p m) = deltaHalf m

variable [IsUltrametricDist K] [IsUltrametricDist L]

lemma BlockCompat.exists_pull_ind (hc : BlockCompat h h' e p)
    {σ : SmRep (MGL c L × MGL d L)} {τ : SmRep (MGL a K × MGL b K)}
    (i : (σ.pull p).Iso τ) :
    ∃ f : ((ind _ _ h' σ).pull e).Iso (ind _ _ h τ),
      ∀ g v, indEval h τ g (f v) = i (indEval h' σ (e g) v) := by
  have ht (g m w) : (upperRule h').rel (e g) (p m) w ↔ (upperRule h).rel g m w := by
    rw [upperRule_iff, upperRule_iff, hc.delta, ← hc.block, ← map_inv, ← map_mul, hc.unip]
  have hi := (induces_ind h' σ).pull e p hc.surj ht
  have hi' := hi.congr_target (t := upperRule h) (τ := τ)
    id Function.surjective_id (fun _ _ _ => Iff.rfl) i.toLinearEquiv i.comm
  exact hi'.unique (induces_ind h τ)

lemma BlockCompat.pull_ind (hc : BlockCompat h h' e p) (σ : SmRep (MGL c L × MGL d L)) :
    ((ind _ _ h' σ).pull e).IsIso (ind _ _ h (σ.pull p)) := by
  obtain ⟨f, _⟩ := hc.exists_pull_ind (.refl (σ.pull p))
  exact ⟨f⟩

lemma BlockCompat.jacquet_pull (hc : BlockCompat h h' e p) (π : SmRep (MGL n L)) :
    (jacquet _ _ h (π.pull e)).IsIso ((jacquet _ _ h' π).pull p) := by
  apply jacquet_isIso_of_isCoinv a b h (jacquetProj c d h' π)
  · intro m x
    change jacquetProj _ _ _ _ (π.ρ (e _) x) = _
    rw [hc.block, jacquetProj_block, hc.delta]
    rfl
  · have hj := isCoinv_jacquetProj c d h' π
    refine ⟨hj.surjective, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact hj.apply_ρ ⟨_, (hc.unip u).mpr hu⟩
    · intro W _ _ q hq
      apply hj.factor
      rintro ⟨u', hu'⟩
      obtain ⟨u, rfl⟩ := e.surjective u'
      exact hq ⟨_, (hc.unip u).mp hu'⟩

end OAI.NumberTheory.Langlands.BZ
