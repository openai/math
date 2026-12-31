module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Bonuses
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Recovering right translations

We prove the thin echo lemma. Start with a lower semicontinuous late profile f.
Fix a translation z. For each ε choose an early strip pack B, under the translated
profile with mass error ≤ ε, such that for **each** of its strips there's a
late strip under f matching it (inclusion early to late) for all windows thin enough
at z. This follows by Darboux approximation. Since early slots specialize exactly,
we get a specialized inclusion from the entire early B to late f; hence specialized
distance between late f and early translate is O(scale × ε). Extend by density.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet Filter TimeGroup _root_.MeasureTheory
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} (T : Stage G ℝ S)

private def sl (p : Pack) (i : ℝ) (f : Profile G) :=
  T.slot p (.single i f)

section Slot

variable (p : Pack) (i : ℝ)

private theorem sl_rk (f) : p.size * rk (sl T p i f) = min p.size f.mass := by
  simpa [sl, RankPP.rk_eq] using T.mds.len p (.single i f)

private theorem sl_sup (f g) : sl T p i (f ⊔ g) = sl T p i f ⊔ sl T p i g := by
  rw [sl, sl, sl, ← T.mds.sup]
  congr 1
  ext1 j
  by_cases h : j = i <;> simp [h]

private theorem sl_bot : sl T p i ⊥ = ⊥ := by
  have : p.size * rk (sl T p i 0) = 0 := by simp [sl_rk, p.size_pos.le]
  by_contra he
  have := (mul_eq_zero.mp this).resolve_left p.size_pos.ne'
  apply (rk_strictMono (lt_of_le_of_ne bot_le (Ne.symm he))).ne
  rw [RankPP.rk_bot]
  exact this.symm

private theorem sl_mono : Monotone (sl T p i) := by
  intro f g h
  rw [← sup_eq_right, ← sl_sup, sup_eq_right.mpr h]

private theorem sl_dist (f g) : dist (sl T p i f) (sl T p i g) ≤ dist f g := by
  have hh : (1 : ℝ) ≤ p.size := by
    unfold Pack.size
    exact_mod_cast p.width_pos
  refine (le_mul_of_one_le_left dist_nonneg hh).trans ?_
  rw [dist_eq_rdist, rdist_eq, ← sl_sup]
  have h : sl T p i (f ⊓ g) ≤ sl T p i f ⊓ sl T p i g :=
    le_inf (sl_mono T p i inf_le_left) (sl_mono T p i inf_le_right)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (rk_mono h) _) p.size_pos.le).trans ?_
  rw [mul_sub, sl_rk, sl_rk, sub_le_iff_le_add, add_min]
  refine le_min ((min_le_left ..).trans (le_add_of_nonneg_left dist_nonneg)) ?_
  rw [Profile.dist_eq_mass_sup_sub_inf, sub_add_cancel]
  exact min_le_right ..

end Slot

variable [T2Space G] {i j : ℝ}

/-- Near each point we can use a small early cell and match it to a
larger cell in the late epoch. -/
private theorem match_near (h : i < j) (p : Pack) (z : TimeGroup G)
    (f : Profile G) (hf : LowerSemicontinuous f)
    (x : TimeGroup G) (d : ℝ) (hd : 0 < d) (hlt : d < f.right z x) :
    ∀ᶠ c in Cell.near x, (∀ x' ∈ c.set, d ≤ f.right z x') ∧
      ∀ᶠ s in thin z,
        (win T j i s).sp (sl T p i (c.strip d)) ≤ (win T j i s).sp (sl T p j f) := by
  let y := x * z⁻¹
  change d < f y at hlt
  obtain ⟨a,ha,hf'⟩ := exists_between hlt
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (mul_pos (scale_pos y) (sub_pos.mpr ha))
  have hy : {y' | a < f y' ∧ δ < scale y' * (a-d)} ∈ 𝓝 y :=
    (lowerSemicontinuousAt_iff.mp (hf y) a hf').and
      ((continuous_scale.mul continuous_const).continuousAt.eventually
        (lt_mem_nhds hδ'))
  obtain ⟨c',hc',gc',hc⟩ := ((Cell.frequently_mem y).and_eventually
    (((T.fine p a).eventually y).and (Cell.eventually_closure_subset hy))).exists
  have : {w : TimeGroup G × TimeGroup G | w.1 * w.2⁻¹ ∈ c'.set} ∈ 𝓝 (x,z) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
      (c'.isOpen.mem_nhds hc')
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp this
  filter_upwards [(T.fine p a).eventually x, Cell.eventually_closure_subset hU] with c gc hU'
  constructor
  · intro x' hx'
    have : x' * z⁻¹ ∈ c'.set :=
      @hUV (x',z) ⟨hU' (subset_closure hx'), mem_of_mem_nhds hV⟩
    exact (ha.trans (hc (subset_closure this)).1).le
  let t : Strip G := ⟨c',a,hd.trans ha⟩
  have ht : t.profile ≤ f := by
    intro y'
    rw [Strip.profile_apply]
    exact Set.indicator_apply_le' (fun h' => (hc (subset_closure h')).1.le)
      (fun _ => f.nonneg y')
  filter_upwards [(tendsto_cell_thin z).eventually (Cell.eventually_closure_subset hV),
    ((tendsto_age_thin z).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)]
    with s hc'' hs
  refine le_trans ?_ ((win T j i s).mono (sl_mono T p j ht))
  exact T.early h p ⟨c,d,hd⟩ t ha.le le_rfl gc gc' _ s.pos
    ⟨fun z' hz' x' hx' => @hUV (x',z') ⟨hU' hx', hc'' hz'⟩,
     fun y' hy' => hs.trans (hc hy').2⟩

variable [SecondCountableTopology G]

private theorem approach_lsc (h : i < j) (p : Pack) (z : TimeGroup G)
    (f : Profile G) (hf : LowerSemicontinuous f) :
    Approach (thin z) (win T j i) (sl T p j f) (sl T p i (f.right z)) := by
  intro ε hε
  let W := win T j i
  let P (c : Cell G) (d : ℝ) :=
    (∀ x ∈ c.set, d ≤ f.right z x) ∧
    ∀ᶠ s in thin z, (W s).sp (sl T p i (c.strip d)) ≤ (W s).sp (sl T p j f)
  obtain ⟨B,hB,hm⟩ := StripPack.exists_lower_sum (f.right z) P
    (Eventually.of_forall (match_near T h p z f hf)) (half_pos hε)
  have hle : B.profile ≤ f.right z := B.profile_le (fun k => (hB k).1)
  have hB' : dist B.profile (f.right z) ≤ ε/2 := by
    rw [Profile.dist_of_le hle]
    linarith
  filter_upwards [eventually_all.mpr (fun k => (hB k).2)] with s hs
  let b (g) := (W s).sp (sl T p i g)
  let a := (W s).sp (sl T p j f)
  have h₁ : b B.profile ≤ b (f.right z) := (W s).mono (sl_mono T p i hle)
  have h₂ : b B.profile ≤ a := by
    rw [B.profile_eq_sup]
    apply Finset.sup_induction (p := fun g => b g ≤ a)
    · simp [b, sl_bot]
    · intro u hu v hv
      unfold b W
      rw [sl_sup, sl, sl, fresh_sup T h s]
      exact sup_le hu hv
    · exact fun k _ => hs k
  have he : rk a = rk (b (f.right z)) := by
    apply mul_left_cancel₀ p.size_pos.ne'
    rw [Obs.rk_sp, Obs.rk_sp, mul_left_comm p.size, mul_left_comm p.size,
        sl_rk, sl_rk, Profile.mass_right]
  have he' : dist a (b B.profile) = dist (b B.profile) (b (f.right z)) := by
    rw [dist_comm, dist_eq_rdist, dist_eq_rdist, rdist_of_le h₁, rdist_of_le h₂, he]
  have hd : dist (b B.profile) (b (f.right z)) ≤ (W s).scale * (ε/2) :=
    ((W s).dist_sp_le ..).trans (mul_le_mul_of_nonneg_left
      ((sl_dist T p i ..).trans hB') (W s).nonneg)
  refine (dist_triangle a (b B.profile) (b (f.right z))).trans ?_
  rw [he']
  exact (add_le_add hd hd).trans (by rw [← mul_add, add_halves])

public theorem echo : Echo T := by
  intro i j h p f z ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨B,_,hB⟩ := StripPack.exists_sample f (T.fine p 1) hδ
  filter_upwards [approach_lsc T h p z B.profile B.lowerSemicontinuous_profile _ hδ]
    with s hs
  let w := win T j i s
  have hd (k) (u v) (h : dist u v ≤ ε/3) :
      dist (w.sp (sl T p k u)) (w.sp (sl T p k v)) ≤ w.scale * (ε/3) :=
    (w.dist_sp_le ..).trans (mul_le_mul_of_nonneg_left ((sl_dist T p k ..).trans h) w.nonneg)
  calc
    _ ≤ _ := dist_triangle4 _ (w.sp (sl T p j B.profile))
      (w.sp (sl T p i (B.profile.right z))) _
    _ ≤ _ := add_le_add (add_le_add (hd j f B.profile (by rw [dist_comm]; exact hB.le)) hs)
      (hd i _ (f.right z) (by rw [Profile.dist_right]; exact hB.le))
    _ = _ := by dsimp [w]; ring

public theorem reads_indisc (h : Reads T) (ha : Active T 0) : T.Indisc :=
  indisc T h (translates T (echo T) (fresh_exact T) (active_exact T ha))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
