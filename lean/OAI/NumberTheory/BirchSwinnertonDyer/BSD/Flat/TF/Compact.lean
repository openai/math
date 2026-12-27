module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Geometry

/-! Compactness of tensor functionals. A tail bound for each pair distance
and each scalar along an ultrafilter suffices for convergence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

open Filter Topology
variable [Field K]

namespace TF

section

variable {α : Type*} {l : Filter α} [l.NeBot]

private def valLimit (f : α → LogVal K) (v : K → WithBot ℝ)
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (v x))) : LogVal K where
  toFun := v
  map_zero := tendsto_nhds_unique (h 0) (by simp)
  map_one := tendsto_nhds_unique (h 1) (by simp)
  map_mul x y := tendsto_nhds_unique (h (x*y)) (by simpa using (h x).add (h y))
  map_add_le_max x y := le_of_tendsto_of_tendsto' (h (x+y)) ((h x).max (h y))
    (fun i => (f i).map_add_le_max ..)

/-- Every pointwise limit is a tensor functional. -/
theorem exists_of_tendsto (f : α → TF P K) (r : Ten P K → WithBot ℝ)
    (h : ∀ t, Tendsto (fun i => f i t) l (𝓝 (r t))) :
    ∃ F : TF P K, F.toFun = r := by
  have vh (x) : Tendsto (fun i => (f i).logVal x) l (𝓝 (r (Ten.scalar x))) := by
    simpa using h (Ten.scalar x)
  let v := valLimit (fun i => (f i).logVal) _ vh
  have hn (t : Ten P K) (ht : t.NZ) : r t ≠ ⊥ := by
    obtain ⟨j,hj⟩ := t.nz_iff.mp ht
    exact ne_bot_of_le_ne_bot (mt (v.eq_bot_iff _).mp hj)
      (le_of_tendsto_of_tendsto' (vh _) (h t) (fun i => (f i).entry_le t j))
  refine ⟨⟨r,v,?_,fun _ => rfl,?_,?_,?_⟩, rfl⟩
  · intro t
    refine ⟨fun he => by_contra fun ht => he (tendsto_nhds_unique (h t) ?_), hn t⟩
    simp_rw [fun F => (eq_bot_iff F t).mpr ht]
    exact tendsto_const_nhds
  · intro t u
    exact tendsto_nhds_unique (h (t*u)) (by simpa using (h t).add (h u))
  · intro b c k hk u
    let a := full (b.I × c.I)
    let w (v : LogVal K) := a.sup (fun z => v (k.val z.1 z.2))
    have hw : Tendsto (fun i => w (f i).logVal) l (𝓝 (w v)) :=
      Tendsto.finset_sup_nhds_apply (fun z _ => vh (k.val z.1 z.2))
    have h0 : w v ≤ 0 := Finset.sup_le (fun z _ => hk z.1 z.2)
    refine (le_of_tendsto_of_tendsto' (h _) ((h _).add hw) ?_).trans (add_le_of_nonpos_right h0)
    intro i
    exact (f i).act_bound _ _ (fun j m => Finset.le_sup
      (f := fun z => (f i).logVal (k.val z.1 z.2)) (mem_full (j,m)))
  · intro s
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (hn _ (Ten.diag_nz s Bool))
    refine ⟨c,fun b hb x y => ?_⟩
    rw [hc]
    refine le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) (fun i => ?_)
    rw [diag]
    simpa [Nat.card_eq_fintype_card] using (f i).add_le hb x y

end

theorem isClosedEmbedding :
    IsClosedEmbedding (toFun : TF P K → Ten P K → WithBot ℝ) := by
  refine ⟨isEmbedding,isClosed_iff_frequently.mpr (fun r h => ?_)⟩
  have : (comap toFun (𝓝 r)).NeBot := comap_neBot (fun s hs => by
    obtain ⟨_,⟨F,rfl⟩,hf⟩ := (h.and_eventually (eventually_mem_set.mpr hs)).exists
    exact ⟨F,hf⟩)
  have ht : Tendsto toFun (comap toFun (𝓝 r)) (𝓝 r) := map_comap_le
  exact exists_of_tendsto id r (tendsto_pi_nhds.mp ht)

section

variable {α : Type*} (u : Ultrafilter α) (f : α → TF P K)

theorem ultralimit_of_bdd
    (hb : ∀ t, ∃ x, ∀ᶠ i in (u : Filter α), f i t ≤ x) :
    ∃ F, Tendsto f ↑u (𝓝 F) := by
  have each (t) : ∃ x, Tendsto (fun i => f i t) ↑u (𝓝 x) := by
    obtain ⟨b,hb⟩ := hb t
    obtain ⟨x,_,hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp
      (isCompact_Icc (a := ⊥) (b := b)) (u.map fun i => f i t)
      (le_principal_iff.mpr (hb.mono (fun _ hi => ⟨bot_le,hi⟩)))
    exact ⟨x,hx⟩
  choose r hr using each
  obtain ⟨F,rfl⟩ := exists_of_tendsto f r hr
  exact ⟨F,tendsto_iff.mpr hr⟩

theorem ultralimit
    (hv : ∀ x, ∃ y, ∀ᶠ i in (u : Filter α), (f i).logVal x ≤ y)
    (hd : ∀ p q, ∃ y, ∀ᶠ i in (u : Filter α), (f i).dist p q ≤ y) :
    ∃ F, Tendsto f ↑u (𝓝 F) := by
  have hw (s : Finset P) : ∃ y, ∀ᶠ i in (u : Filter α), (f i).width s ≤ y := by
    rcases s.eq_empty_or_nonempty with rfl|⟨p,_⟩
    · exact ⟨0,by simp⟩
    choose b hb using hd p
    refine ⟨∑ q ∈ s, b q, ?_⟩
    filter_upwards [eventually_all.mpr (fun q : s => hb q)] with i hi
    exact ((f i).width_le_sum s p).trans (Finset.sum_le_sum (fun q hq => hi ⟨q,hq⟩))
  apply ultralimit_of_bdd
  intro t
  obtain ⟨w,hw⟩ := hw t.support
  choose b hb using fun j => hv (t.val j)
  refine ⟨(full t.I).sup b + ↑(w * Real.log (Nat.card t.I)), ?_⟩
  filter_upwards [hw, eventually_all.mpr hb] with i hi hi'
  exact ((f i).entry_bound t t.on_support (fun j => (hi' j).trans (Finset.le_sup (mem_full _)))).trans <|
    add_le_add le_rfl (WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right hi (log_card_nonneg _)))

end

theorem isCompact_of_bdd {s : Set (TF P K)} (hs : IsClosed s)
    (hv : ∀ x, ∃ y, ∀ F ∈ s, logVal F x ≤ y)
    (hd : ∀ p q, ∃ y, ∀ F ∈ s, dist F p q ≤ y) :
    IsCompact s := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  have he := eventually_mem_set.mpr (le_principal_iff.mp hu)
  obtain ⟨F,hF⟩ := ultralimit u id
    (fun x => (hv x).imp (fun _ => he.mono))
    (fun p q => (hd p q).imp (fun _ => he.mono))
  exact ⟨F, hs.mem_of_tendsto hF he, tendsto_id'.mp hF⟩

theorem isClosed_triv : IsClosed {F : TF P K | F.Triv} :=
  isClosed_eq continuous_logVal continuous_const

theorem isCompact_fiber (v : LogVal K) (d : P → P → ℝ) :
    IsCompact {F : TF P K | F.logVal = v ∧ F.dist = d} :=
  isCompact_of_bdd
    ((isClosed_eq continuous_logVal continuous_const).inter
      (isClosed_eq (continuous_pi (fun p => continuous_pi (continuous_dist p))) continuous_const))
    (fun x => ⟨v x,fun _ h => by rw [h.1]⟩)
    (fun p q => ⟨d p q,fun _ h => by rw [h.2]⟩)

theorem isCompact_normalized [Finite P] : IsCompact {F : TF P K | F.Normalized} :=
  isCompact_of_bdd
    (isClosed_triv.inter (isClosed_eq (continuous_width _) continuous_const))
    (fun x => ⟨LogVal.trivial K x,fun _ h => by rw [h.1]⟩)
    (fun p q => ⟨1,fun F h => (F.dist_le_full p q).trans_eq h.2⟩)

instance [Finite P] : CompactSpace {F : TF P K // F.Normalized} :=
  isCompact_iff_compactSpace.mp isCompact_normalized

section
variable [Finite P] (F : TF P K)

/-- Normalize to unit width. -/
def normalize (h : 0 < F.width (full P)) : TF P K :=
  F.scale _ (inv_pos.mpr h)

@[simp] theorem normalize_apply (h) (t) :
    F.normalize h t = wbScale (F.width (full P))⁻¹ (F t) := rfl

@[simp] theorem normalize_real (h) (t) :
    (F.normalize h).real t = (F.width (full P))⁻¹ * F.real t := scale_real ..

@[simp] theorem normalize_width (h) :
    (F.normalize h).width (full P) = 1 := by simp [normalize,h.ne']

theorem normalized_normalize (hF : F.Triv) (h) : (F.normalize h).Normalized :=
  ⟨hF.scale _ _,normalize_width ..⟩

theorem scale_normalize (h) :
    (F.normalize h).scale _ h = F := by
  ext; simp [← wbScale_mul,h.ne']

end

theorem pull_scale (F : TF P K) (f : Q → P) (r) (hr : 0 < r) :
    (F.scale r hr).pull f = (F.pull f).scale r hr := by ext; rfl

end TF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
