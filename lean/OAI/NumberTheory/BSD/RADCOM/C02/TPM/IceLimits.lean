module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Limits

/-!
# Cold limits
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K S X : Type} [Field K] [Finite X]

namespace OAI.NumberTheory.RankCircuits.QPrice

variable {v : AbsoluteValue K ℝ} {na : Bool} {k k' : ℝ}

def reset (p : QPrice S v na k) (h : k = k') : QPrice S v na k' where
  val := p.val
  val_eq_bot := p.val_eq_bot
  val_tmul := p.val_tmul
  val_smul := h ▸ p.val_smul
  mono_kernel := p.mono_kernel
  binary := p.binary

end OAI.NumberTheory.RankCircuits.QPrice

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {ι : Type*}

lemma ultrafilter_directed (P : Set ι → Prop) (hne : ∃ s, P s)
    (hd : ∀ s t, P s → P t → ∃ u, P u ∧ u ⊆ s ∩ t)
    (hn : ∀ s, P s → s.Nonempty) :
    ∃ f : Ultrafilter ι, ∀ s, P s → s ∈ f := by
  let b : FilterBasis ι := {
    sets := {s | P s}
    nonempty := hne
    inter_sets := hd _ _ }
  have : b.filter.NeBot := b.hasBasis.neBot_iff.mpr (hn _)
  exact ⟨Ultrafilter.of b.filter, fun s hs => Ultrafilter.of_le _ ⟨s,hs,le_rfl⟩⟩

namespace Ice

variable (p : Ice S K)

def rescale {r : ℝ} (h : 0 ≤ r) : Ice S K := (p.scale h).reset (mul_zero _)

lemma rescale_real {r : ℝ} (h : 0 ≤ r) (L : Layout S X) (T) :
    (p.rescale h).real L T = r * p.real L T := p.scale_real h L T

lemma rescale_width {r : ℝ} (h : 0 ≤ r) (s : Finset S) :
    (p.rescale h).width s = r * p.width s := p.scale_width h s

lemma rescale_dist {r : ℝ} (h : 0 ≤ r) (x y : S) :
    (p.rescale h).dist x y = r * p.dist x y := p.scale_dist h x y

lemma limit (u : Ultrafilter ι) (q : ι → Ice S K) (o : S)
    (h : ∀ x, ∃ C, ∀ᶠ i in u.toFilter, (q i).dist x o ≤ C) :
    ∃ p, QPrice.Converges u q p := by
  choose C hC using h
  refine QPrice.limit_of_pointwise fun L T => ?_
  refine ⟨_, lim_abs u (C := ∑ x ∈ L.finite_supp.toFinset,
    C x * Real.log (Nat.card (L.Leg x))) ?_⟩
  filter_upwards [(eventually_all_finset L.finite_supp.toFinset).mpr (fun x _ => hC x)] with i hi
  have a := (q i).radius L T id o
  rw [Layout.map_id] at a
  rw [abs_of_nonneg ((q i).nonneg ..)]
  exact a.trans (Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_right (hi x hx) (QPrice.nn_log_card _))

variable [MetricSpace S] [Zero S] [SMul ℝ S]

lemma homogenize (h : Charts S) (hd : ∀ x y, p.dist x y = dist x y) :
    ∃ F : Frost S K, ∀ {X : Type} [Finite X] (L : Layout S X) (T),
      Tendsto (fun r : ℝ => p.real (L.map (r • ·)) T / r)
        (𝓝[>] 0) (𝓝 (F.ice.real L T)) := by
  let q (r : ℝ) : Ice S K := (p.rescale (abs_nonneg r⁻¹)).pull (r • ·)
  have e {X : Type} [Finite X] (L : Layout S X) (T) :
      (fun r => (q r).real L T) =ᶠ[𝓝[>] 0] fun r => p.real (L.map (r • ·)) T / r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [q, QPrice.pull_real, rescale_real, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
  have lim : ∃ p', QPrice.Converges (𝓝[>] 0) q p' := by
    refine QPrice.limit_of_pointwise fun L T =>
      ⟨_, ((p.radial_mono hd h L T).tendsto_nhdsGT ?_).congr' (e L T).symm⟩
    exact ⟨0, by rintro _ ⟨r,(hr : 0 < r),rfl⟩; exact div_nonneg (p.nonneg ..) hr.le⟩
  obtain ⟨p', hp⟩ := lim
  refine ⟨⟨p', ?_, ?_⟩, fun L T => (hp L T).congr' (e L T)⟩
  · intro x y
    refine tendsto_nhds_unique_of_eventuallyEq (hp.dist x y) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [q, QPrice.pull_dist, rescale_dist, hd, h.dist hr.le,
      abs_of_pos (inv_pos.mpr hr), inv_mul_cancel_left₀ hr.ne']
  · intro X _ L T s hs
    have g : Tendsto (fun r => r * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [zero_mul, id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
          ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const s))
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hs
    refine tendsto_nhds_unique_of_eventuallyEq ((hp ..).congr' (e ..))
      ((((hp L T).congr' (e L T)).comp g).const_mul s) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have eq : ((r • ·) : S → S) ∘ (s • ·) = ((r * s) • ·) :=
      funext fun _ => (h.mul hr.le hs.le _).symm
    simp only [← Layout.map_comp, eq, Function.comp_apply]
    field_simp

end Ice

variable [MetricSpace S]

def Quote.ice {t : ℕ+} (q : Quote S (.cold : Flavor K) t) : Ice S ℂ :=
  q.price.reset (zero_div _)

lemma Quote.ice_real {t : ℕ+} (q : Quote S (.cold : Flavor K) t) (L : Layout S X) (T) :
    q.ice.real L T = q.price.real L T := rfl

def Frost.quote [SMul ℝ S] (F : Frost S ℂ) (t : ℕ+) : Quote S (.cold : Flavor K) t where
  price := F.ice.reset (zero_div _).symm
  move L T x y := by
    have h := F.ice.move_leg_left L T x y
    rw [abs_sub_le_iff, F.exact_dist] at h
    exact sub_le_iff_le_add'.mp h.2
  burst := by
    intro X Y I _ _ _ _ L M f hf inj T U hU eq
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [ite_eq_left rfl, zero_mul, add_zero]
    change F.ice.real M U ≤ F.ice.real L T
    rw [← WithBot.coe_le_coe, ← F.ice.val_eq_real _ hU, ← eq i]
    exact (F.ice.val_pull_le T (hf i) (fun x y g =>
      Prod.mk.inj (inj (a₁ := (i,x)) (a₂ := (i,y)) g) |>.2)).trans (F.ice.val_le_real ..)

lemma Frost.quote_real [SMul ℝ S] (F : Frost S ℂ) (t : ℕ+) (L : Layout S X) (T) :
    (F.quote (K := K) t).price.real L T = F.ice.real L T := rfl

end OAI.NumberTheory.BSD.RADCOM.TPM
