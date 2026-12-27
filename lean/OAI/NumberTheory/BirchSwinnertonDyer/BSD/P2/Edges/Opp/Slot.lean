module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Stage: slots and triangles

The section/transpose rules also for phase profiles, which come with no lsc hypothesis.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory

namespace BSD.P2.Edges.Opp

open SharedCat

variable {p q : Profile}

private theorem sup_add_inf_eq_add (p q : Profile) :
    p ⊔ q + p ⊓ q = p + q := by
  ext
  simp only [Profile.sup_apply, Profile.inf_apply, Profile.add_apply]
  grind

theorem mu_mod (p q : Profile) :
    (p ⊔ q).mu + (p ⊓ q).mu = p.mu + q.mu := by
  rw [← Profile.mu_add, sup_add_inf_eq_add, Profile.mu_add]

theorem nu_mod (p q : Profile) :
    (p ⊔ q).nu + (p ⊓ q).nu = p.nu + q.nu := by
  rw [← Profile.nu_add, sup_add_inf_eq_add, Profile.nu_add]

namespace Stage
variable {O : H.Arith} (S : Stage O) [S.Laws]

@[simp] theorem slot_zero (a : ℝ) : S.slot a 0 = ⊥ := by
  apply cod_eq_dim.mp
  rw [S.cod_slot _ le_rfl]
  simp

theorem size_slot (a : ℝ) (hp : 0 ≤ p) : size (S.slot a p) = min a⁺ p.mu := by
  have h := size_add_cod (S.slot a p)
  rw [S.cod_slot _ hp, S.dim_T] at h
  have := Profile.mu_nonneg hp
  simp only [posPart_def] at *
  grind

theorem size_slot_of_le {a : ℝ} (hp : 0 ≤ p) (ha : p.mu ≤ a) :
    size (S.slot a p) = p.mu := by
  rw [S.size_slot _ hp, min_eq_right (ha.trans (le_posPart _))]

theorem slot_top {a : ℝ} (hp : 0 ≤ p) : S.slot a p = ⊤ ↔ a ≤ p.mu := by
  rw [← cod_eq_zero, S.cod_slot _ hp, posPart_eq_zero, sub_nonpos]

theorem slot_mono (a : ℝ) (hp : 0 ≤ p) (h : p ≤ q) :
    S.slot a p ≤ S.slot a q := by
  rw [← sup_eq_right, ← S.slot_sup _ hp (hp.trans h), sup_eq_right.mpr h]

theorem dist_slot (a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    dist (S.slot a p) (S.slot a q) ≤ |p - q|.mu := by
  have h : |p-q| = p ⊔ q - p ⊓ q := by
    ext
    simp
    grind
  rw [h, Profile.mu_sub, dist_eq_dirDist_add, dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, sup_comm (S.slot a q),
    ← S.slot_sup _ hp hq, S.size_slot _ (hp.trans le_sup_left), S.size_slot _ hp, S.size_slot _ hq]
  have h1 := Profile.mu_mono (le_sup_left (a := p) (b := q))
  have h2 := Profile.mu_mono (le_sup_right (a := p) (b := q))
  have := mu_mod p q
  grind

theorem slot_congr (a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p =ᵐ[volume] q) :
    S.slot a p = S.slot a q := by
  rw [← dist_le_zero]
  apply (S.dist_slot _ hp hq).trans
  apply le_of_eq
  rw [← Profile.mu_zero]
  apply mu_congr
  filter_upwards [h] with z hz
  simp [hz]

theorem tendsto_slot {ι : Type*} {l : Filter ι} {f : ι → Profile}
    (a : ℝ) (hp : 0 ≤ p) (hf : ∀ᶠ i in l, 0 ≤ f i)
    (h : Tendsto (fun i => |f i - p|.mu) l (𝓝 0)) :
    Tendsto (fun i => S.slot a (f i)) l (𝓝 (S.slot a p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hf.mono fun _ hi => S.dist_slot a hi hp) h

theorem slot_inf {a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : (p ⊔ q).mu ≤ a) :
    S.slot a (p ⊓ q) = S.slot a p ⊓ S.slot a q := by
  have hm := le_inf hp hq
  refine eq_of_le_of_size_le (le_inf (S.slot_mono _ hm inf_le_left) (S.slot_mono _ hm inf_le_right)) ?_
  have h := size_mod (S.slot a p) (S.slot a q)
  rw [← S.slot_sup _ hp hq, S.size_slot_of_le (hp.trans le_sup_left) ha, S.size_slot _ hp,
    S.size_slot _ hq] at h
  rw [S.size_slot_of_le hm ((Profile.mu_mono (inf_le_left.trans le_sup_left)).trans ha)]
  have := mu_mod p q
  grind

theorem tri_mono (a b : ℝ) (hp : 0 ≤ p) (h : p ≤ q) :
    S.tri a b p ≤ S.tri a b q := by
  rw [← sup_eq_right, ← S.tri_sup _ _ hp (hp.trans h), sup_eq_right.mpr h]

theorem tri_congr_slot (a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : S.slot b p = S.slot b q) : S.tri a b p = S.tri a b q := by
  have hs : S.slot b (p ⊔ q) = S.slot b q := by rw [S.slot_sup _ hp hq, h, sup_idem]
  apply Eq.trans (cod_eq_of_le (S.tri_mono _ _ hp (le_sup_left (b := q))) ?_)
    (cod_eq_of_le (S.tri_mono _ _ hq le_sup_right) ?_).symm
  · rw [S.cod_tri _ _ hp, S.cod_tri _ _ (hp.trans le_sup_left), hs, h]
  · rw [S.cod_tri _ _ hq, S.cod_tri _ _ (hp.trans le_sup_left), hs]

theorem tri_congr (a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p =ᵐ[volume] q) :
    S.tri a b p = S.tri a b q :=
  S.tri_congr_slot a b hp hq (S.slot_congr _ hp hq h)

theorem swap_tri (a b : ℝ) (hp : p.Phase S.F) :
    swap (S.tri a b p) = S.tri b a p.transpose := by
  obtain ⟨q, hq, -, -, h⟩ := hp.exists_lower
  rw [← S.tri_congr _ _ hq.nonneg hp.nonneg h, S.swap_tri_lsc a b hq]
  exact S.tri_congr _ _ ((Profile.transpose_nonneg _).mpr hq.nonneg)
    hp.transpose.nonneg (transpose_congr h)

theorem delete (a b : ℝ) (hp : p.Phase S.F) {f g : Profile} (hf : f.Basic) (hg : g.Basic) :
    cod (S.tri a b p ⊔ S.slot a f ⊞ₑ S.slot b g)
      = cod (S.tri (a - f.mu) (b - g.mu) p) := by
  obtain ⟨q, hq, -, -, h⟩ := hp.exists_lower
  rw [← S.tri_congr _ _ hq.nonneg hp.nonneg h, S.delete_lsc _ _ hq hf hg,
    S.tri_congr _ _ hq.nonneg hp.nonneg h]

theorem tri_top_of_mu (a : ℝ) {b : ℝ} (hp : 0 ≤ p) (hb : b ≤ p.mu) :
    S.tri a b p = ⊤ := by
  rw [← cod_eq_zero, S.cod_tri _ _ hp, (S.slot_top hp).mpr hb]
  apply le_antisymm
  · rw [put_le_iff rat_top le_top]
    rintro z _ hz _
    rw [top_le_iff.mp hz]; simp
  · have := (put_le_iff (x := (⊤ : Cut (S.T b))) (s := a) rat_top le_top).mp
      le_rfl _ rat_top le_rfl le_rfl
    simpa using this


theorem cod_tri_transpose (a b : ℝ) (hp : p.Phase S.F) :
    cod (S.tri b a p.transpose) = cod (S.tri a b p) := by
  rw [← S.swap_tri a b hp]
  exact cod_pre ..

theorem tri_top_of_nu {a : ℝ} (b : ℝ) (hp : p.Phase S.F) (ha : a ≤ p.nu) :
    S.tri a b p = ⊤ := by
  rw [← cod_eq_zero, ← S.cod_tri_transpose _ _ hp, cod_eq_zero]
  exact S.tri_top_of_mu _ hp.transpose.nonneg (by rwa [Profile.mu_transpose])

theorem put_slot_nu (b : ℝ) (hp : p.Phase S.F) : put (S.slot b p) ⊤ p.nu = 0 := by
  rw [← S.cod_tri _ _ hp.nonneg, S.tri_top_of_nu _ hp le_rfl, cod_top]

@[simp] theorem tri_zero (a b : ℝ) : S.tri a b 0 = ⊥ := by
  rw [← cod_eq_dim]
  refine le_antisymm (cod_le _) ?_
  rw [dim_pair, S.dim_T, S.dim_T]
  rcases lt_or_ge 0 a with ha | ha
  · rw [posPart_of_nonneg ha.le, S.cod_tri _ _ le_rfl, S.slot_zero]
    simpa using (put_le_iff (x := (⊥ : Cut (S.T b))) (s := a) rat_top le_top).mp
      le_rfl _ rat_bot le_rfl le_top
  · rw [posPart_eq_zero.mpr ha, zero_mul]
    exact cod_nonneg _

section Radix

variable {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b)

theorem pre_rect (hp : 0 ≤ p) (hq : 0 ≤ q) :
    pre (S.rad ha ⧓ₑ S.rad hb) (S.slot a' p ⊠ S.slot b' q) =
      S.slot a p ⊠ S.slot b q ⊔ pre (S.rad ha ⧓ₑ S.rad hb) ⊥ := by
  rw [pre_pair_bot, rect_sup_plus, ← S.pre_slot ha hp, ← S.pre_slot hb hq,
    ← pre_pair_plus, ← pre_pair_plus, ← pre_inf]
  rfl

private theorem pre_tri_lsc (hp : p.Lsc) (hpF : p.AtLevel S.F) :
    pre (S.rad ha ⧓ₑ S.rad hb) (S.tri a' b' p) =
      S.tri a b p ⊔ pre (S.rad ha ⧓ₑ S.rad hb) ⊥ := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := pre_full (S.rad ha ⧓ₑ S.rad hb)
      (le_sup_right (a := S.tri a b p))
    rw [hz, pre_le_pre]
    refine S.tri_gen hp hpF ?_
    intro f g _ _ hf hg h
    rw [← pre_le_pre (S.rad ha ⧓ₑ S.rad hb), ← hz,
      S.pre_rect ha hb hf.basic.nonneg hg.basic.nonneg]
    exact sup_le_sup_right (S.rect_le_tri _ _ hp hf.basic hg.basic h.testPair) _
  · refine sup_le (S.tri_gen hp hpF ?_) (pre_mono _ bot_le)
    intro f g _ _ hf hg h
    refine le_trans ?_ (pre_mono _ (S.rect_le_tri _ _ hp hf.basic hg.basic h.testPair))
    rw [S.pre_rect ha hb hf.basic.nonneg hg.basic.nonneg]
    exact le_sup_left

theorem pre_tri (hp : p.Phase S.F) :
    pre (S.rad ha ⧓ₑ S.rad hb) (S.tri a' b' p) =
      S.tri a b p ⊔ pre (S.rad ha ⧓ₑ S.rad hb) ⊥ := by
  obtain ⟨q, hq, hqF, -, h⟩ := hp.exists_lower
  rw [← S.tri_congr _ _ hq.nonneg hp.nonneg h, S.pre_tri_lsc ha hb hq hqF,
    S.tri_congr _ _ hq.nonneg hp.nonneg h]

/-- Deletion with radix kernels in addition to slots. -/
theorem delete_rad (hp : p.Phase S.F) {f g : Profile} (hf : f.Basic) (hg : g.Basic) :
    cod (S.tri a b p ⊔ (pre (S.rad ha) (S.slot a' f) ⊞ₑ pre (S.rad hb) (S.slot b' g))) =
      cod (S.tri (a' - f.mu) (b' - g.mu) p) := by
  rw [← pre_pair_plus, ← S.delete _ _ hp hf hg, ← cod_pre (S.rad ha ⧓ₑ S.rad hb)
    (S.tri a' b' p ⊔ _), pre_sup, S.pre_tri _ _ hp, sup_assoc,
    sup_eq_right.mpr (pre_mono (S.rad ha ⧓ₑ S.rad hb) bot_le)]

end Radix

end Stage
end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
