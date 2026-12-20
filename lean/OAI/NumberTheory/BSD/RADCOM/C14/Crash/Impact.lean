module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Defs
public import OAI.NumberTheory.ShaFiniteness.Thermal.Interface
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Probe

/-!
# Impact: from packed collision to one-site collision

Split a simultaneous motion by conjugating with a partial swap
between two independent batches. Closeness to the canonical response
makes this cheap. Then return to an actual good play before descending
to a single site.
-/

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Edge
open scoped unitInterval
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
universe u

variable {ι : Type} {L : Type u} [RankLat L] {T : Arena ι L}
variable {π : Equiv.Perm ℕ} {e : RIso L L} {A B : Set ℕ}
variable {c d : Load} {x y : F L} {p : Param} {η : ℝ}
variable {i j : ι} {s t : Finset ℕ}

/-- Distance between the two hits; equivalently displacement by their ratio. -/
noncomputable def gap (T : Arena ι L) (i j : ι) (s : Finset ℕ) (x : F L) : ℝ :=
  dist (run (T.hit s i) x) (run (T.hit s j) x)

lemma gap_nn : 0 ≤ T.gap i j s x := dist_nonneg

lemma gap_change (T : Arena ι L) (i j s x y) :
    T.gap i j s x ≤ T.gap i j s y + 2 * dist x y := by
  refine (dist_triangle4 _ (run (T.hit s i) y) (run (T.hit s j) y) _).trans_eq ?_
  rw [dist_run, dist_run, dist_comm y, gap]
  ring

lemma Switch.gap (h : T.Switch π e) (i j s x) :
    T.gap i j (s.map π.toEmbedding) (run e x) = T.gap i j s x := by
  unfold Arena.gap
  rw [← h.hit,← h.hit,dist_run]

lemma Sound.empty (hs : T.Sound) (i j x) : T.gap i j ∅ x = 0 := by
  rw [gap,hs.hit_empty,hs.hit_empty,dist_self]

lemma Sound.square (hs : T.Sound) (hd : Disjoint A B)
    (hx : T.blk.On (zone A) x) (hy : T.blk.On (zone B) y)
    (ha : ↑s ⊆ A) (hb : ↑t ⊆ B) (i j) :
    T.gap i j (s ∪ t) (cadd x y) ^ 2 = T.gap i j s x ^ 2 + T.gap i j t y ^ 2 := by
  rw [gap,hs.hit_cadd hd ha hb hx hy,hs.hit_cadd hd ha hb hx hy]
  have u (k : ι) := (hs.hit_on (k := k) (zone_mono ha)).mpr hx
  have v (k : ι) := (hs.hit_on (k := k) (zone_mono hb)).mpr hy
  exact T.blk.dist_sq_add (zone_disj hd) (u i) (v i) (u j) (v j) (by simp)

namespace Context.Batch

variable [Fintype ι] [Nonempty ι] {g : T.Context p η}

lemma swap_cost (hx : g.Batch A c x) (hv : c.v ≤ 2)
    (hp : Swap π) (h : T.Switch π e) (hc : c.perm π = c) :
    dist x (run e x) ≤ 8 * dust p := by
  have hd := hx.near (R := 2) (by norm_num) (hv.trans (by norm_num))
  refine (dist_triangle x (g.K c) _).trans ?_
  rw [dist_comm _ (run e x)]
  have hd' : dist (run e x) (g.K c) = dist x (g.K c) :=
    (congrArg (dist (run e x)) (g.fix_K hp h hc).symm).trans (dist_run ..)
  rw [hd']
  linear_combination 2 * hd

lemma split (hx : g.Batch A c x) (hv : c.v = 1) (hs : s ⊆ c.s) (i j) :
    T.gap i j s x ≤ T.gap i j c.s x + 16 * dust p := by
  -- Copy and combine
  obtain ⟨π,hp,hpa⟩ := swap_image hx.finite hx.finite.infinite_compl
  obtain ⟨e,he⟩ := g.sound.switch hp
  let y := run e x
  have hy : g.Batch (π '' A) (c.perm π) y := hx.perm hp he
  have h := disjoint_compl_right.mono_right hpa
  have hd := hx.disj hy h
  have hb := hx.add hy h
  -- Partial swap almost fixes combined batch
  obtain ⟨ρ,hr,hc,hu⟩ := hp.restrict hd (Finset.union_sdiff_of_subset hs).symm
    Finset.disjoint_sdiff
  obtain ⟨f,hf⟩ := g.sound.switch hr
  have near := hb.swap_cost (by rw [Load.v_add hd,Load.v_perm,hv]; norm_num) hr hf hc
  have same : T.gap i j c.s (cadd x y) = T.gap i j c.s x := by
    apply (sq_eq_sq₀ gap_nn gap_nn).mp
    simpa [g.sound.empty] using g.sound.square h hx.on hy.on hx.sub
      (t := ∅) (by simp) i j
  calc
    T.gap i j s x
      ≤ T.gap i j (c.s.map ρ.toEmbedding) (cadd x y) := by
      rw [hu]
      apply le_of_sq_le_sq _ gap_nn
      rw [g.sound.square h hx.on hy.on ((Finset.coe_subset.mpr hs).trans hx.sub)
        ((Finset.coe_subset.mpr (Finset.map_subset_map.mpr Finset.sdiff_subset)).trans hy.sub)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := by
      refine (T.gap_change _ _ _ _ (run f (cadd x y))).trans ?_
      rw [hf.gap,same]
      linear_combination 2 * near

end Context.Batch

noncomputable def ratio (T : Arena ι L) (i j : ι) (s : Finset ℕ) : RIso L L :=
  (T.hit s i)⁻¹ * T.hit s j

lemma dist_ratio (T : Arena ι L) (i j s x) :
    dist x (run (T.ratio i j s) x) = T.gap i j s x := by
  rw [← dist_run (T.hit s i),ratio,run_mul,run_inv_cancel,gap]

namespace Sound
variable (hs : T.Sound)
include hs

lemma ok_ratio {n} (hn : n ∉ s) (hx : T.ok n x) (i j) :
    T.ok n (run (T.ratio i j s) x) := by
  rw [← hs.ok_hit (k := i) hn,ratio,run_mul,run_inv_cancel]
  exact (hs.ok_hit hn).mpr hx

lemma ratio_union (h : Disjoint s t) (i j) :
    T.ratio i j (s ∪ t) = T.ratio i j s * T.ratio i j t := by
  have hi := hs.hit_union (k := i) h.symm
  rw [Finset.union_comm] at hi
  unfold ratio
  rw [hi, mul_inv_rev, hs.hit_union h, mul_assoc, (hs.hit_comm h.symm).inv_left.left_comm,
    mul_assoc]

/-- If no small one-site collision, some subset motion pays a quarter
of the sum of squared one-site lower bounds. The induction works
relative to any fixed reference z. -/
lemma descent (z : F L) {R : ℝ} (hr : 0 < R)
    (hn : ∀ n y, T.ok n y → R < T.gap i j {n} y)
    (hc : s ⊆ c.s) (hx : ∀ n ∈ s, T.ok n (dil (c.w n)⁻¹ x)) :
    ∃ t ⊆ s, R^2 * ∑ n ∈ s, c.w n ^ 2 ≤ 4 * dist z (run (T.ratio i j t) x) ^ 2 := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨∅,by rfl,?_⟩
    rw [Finset.sum_empty,mul_zero]
    positivity
  | @insert n s hs' ih =>
    let e := T.ratio i j {n}
    have mem := Finset.mem_insert_self n s
    have cost : R^2 * c.w n ^ 2 ≤ dist x (run e x) ^ 2 := by
      have h := hn n _ (hx n mem)
      have hp := c.pos (hc mem)
      rw [← dist_ratio,run_dil,dist_dil (inv_nonneg.mpr hp.le),
        ← div_eq_inv_mul,lt_div_iff₀ hp] at h
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_pos hr hp).le h.le _
    obtain ⟨t,ht,h⟩ := ih (x := chord x (run e x) halfTime)
      ((Finset.subset_insert ..).trans hc) (by
        intro m hm
        have ok := hx m (Finset.mem_insert_of_mem hm)
        have ne : m ∉ ({n} : Finset ℕ) := by simpa using ne_of_mem_of_not_mem hm hs'
        rw [dil_chord,← run_dil]
        exact hs.ok_chord ok (hs.ok_ratio ne ok i j) _)
    let f := T.ratio i j t
    have mid := half_cn (run f x) (run f (run e x)) z
    rw [dist_run] at mid
    change _ ≤ 4 * dist z (run f _) ^ 2 at h
    rw [run_chord, ← halfChord_eq] at h
    rw [Finset.sum_insert hs']
    have sub := ht.trans (Finset.subset_insert n s)
    rcases le_total (dist z (run f (run e x)) ^ 2) (dist z (run f x) ^ 2) with l|l
    · exact ⟨t,sub, by linear_combination cost + h + 4*mid + 2*l⟩
    refine ⟨t ∪ {n},Finset.union_subset sub (Finset.singleton_subset_iff.mpr mem),?_⟩
    rw [hs.ratio_union (Finset.disjoint_singleton_right.mpr (fun hn => hs' (ht hn))),run_mul]
    linear_combination cost + h + 4*mid + 2*l

end Sound

public theorem impact [Thermal.Packing.{u}] : Impact.{u} where
  close {ι} _ _ {L} _ {T p η} card pos hs seed := by
    let g : T.Context p η := ⟨card,pos,hs,seed⟩
    obtain ⟨A,c,x,i,j,hv,hx,hij,h⟩ := g.collision
    change T.gap i j c.s x ≤ _ at h
    obtain ⟨y,hy,hd⟩ := hx.approx_unit hv
    by_contra! hn
    have hr : 0 < 1 / p.P^4 := by money
    obtain ⟨t,ht,hcost⟩ := hs.descent y hr (i := i) (j := j) (fun n z => hn i j n z hij)
      (by rfl) hy.ok
    rw [← Load.v,hv,mul_one,dist_ratio] at hcost
    have lb : 1 / p.P^4 ≤ 2 * T.gap i j t y :=
      le_of_sq_le_sq (hcost.trans_eq (by ring)) (mul_nonneg (by norm_num) gap_nn)
    have hsml : 44 * dust p + 4 / p.P^6 < 1 / p.P^4 := by money
    have ch := T.gap_change i j t y x
    rw [dist_comm] at ch
    apply hsml.not_ge
    linear_combination lb + 2*ch + 4*hd + 2*(hx.split hv ht i j) + 2*h

end OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
