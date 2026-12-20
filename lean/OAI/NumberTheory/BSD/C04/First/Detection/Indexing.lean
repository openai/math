module
public import OAI.NumberTheory.BSD.C04.First.Indexed
public import OAI.NumberTheory.BSD.C04.First.Geometry.Gateway
import OAI.NumberTheory.BSD.C04.First.Detection.Projection
import OAI.NumberTheory.BSD.C04.First.ChartExists
import OAI.NumberTheory.BSD.C04.D.Rank
import OAI.NumberTheory.BSD.C04.Ambient.Match
import OAI.NumberTheory.BSD.C04.Herm.SplitInv
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.Det

/-!
# Detecting the index lattice in the first diagram

We put the kernels of *all* routes through the stencil construction.
The key condition is the step entry of `Stencil.Rules`. We prove it
using an avoidance grid of type "fresh wall"; it lets us detect the
right fraction even though the stencil is conservative in what it
includes in the wall cuts.

This gives the precise index structure and in particular shows that
all routes for a given index have the same kernel. At this point we
can use any guarded cut, proving the detection of wall patches and
the triangle witness in these same indices.

The construction plugs into `Indexed` directly.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04.First
open C02 Label GeoInj

variable {E : Geo} {b : GRW} {pr : Set Nat.Primes}
variable {I : Type} {u : Ultrafilter I} {K : I → NF} {n : I → ℕ} {C : ℝ}
variable {H : ∀ i, Hub C (b.scale (K i)) (K i)} {M : Initial u H b.W}

/-- Stencil formed using all routes. -/
def stencil (E : Geo) (pr : Set Nat.Primes) (n : I → ℕ) (M : Initial u H b.W) :
    Stencil (Fin b.g) pr M.a.L where
  pureCut := purePrime M
  Ker ξ x := ∃ c R, ∃ r : Route E n M ξ c R, x = r.proj.ker

variable {σ : SpecSet M.a.L} {ξ : b.Index pr}
  {c : Chart (Fin b.g)} {R : Residual u H c (b.state ξ).2}

theorem Route.candidate (r : Route E n M ξ c R) :
    (stencil E pr n M).Ker ξ r.proj.ker :=
  ⟨_, _, r, rfl⟩

theorem valid (hξ : 0 ≤ ξ) (h : 0 < (b.state ξ).rank) : b.Valid ξ := by
  rw [State.rank, mul_pos_iff] at h
  obtain ⟨h₁, h₂⟩ := h.resolve_right (fun h => (le_max_right ..).not_gt h.2)
  exact ⟨hξ, Herm.delta_pos_iff.mp (Rat.cast_pos.mp h₁),
    (lt_max_iff.mp h₂).resolve_right (lt_irrefl _)⟩

theorem state_rank_pure (b : GRW) (f : pr →₀ ℝ) :
    (b.state (0, f)).rank = (b.R : ℝ)^b.g * max (b.W - f.degree) 0 := by
  have e : (b.state (0, f)).1 = b.base.1 := by simp [GRW.state, TIndex.deg_fst]
  rw [State.rank, e, b.base_ok.1.delta]
  have d : (b.base.1.det : ℝ) = (b.R : ℝ)^b.g := by
    simp [GRW.base, Herm.det_smul, Herm.det_one]
  rw [d]
  rfl

theorem Route.rank_wall (r : Route E n M ξ c R) (j : Fin b.g) (k : ℤ) (t : ℚ) :
    (b.state ξ).rank - (b.state (ξ + TIndex.wall ((c.v j).wall k) t)).rank =
      (b.state ξ).rank * fraction c.spans {j} (min (c.spans j) t) := by
  rw [GRW.state_add, TIndex.deg_wall, r.valid.2.rank_wall, State.span, ← r.agree, c.span,
    fraction_singleton, ← min_div_div_right (c.spans_pos j).le, div_self (c.spans_pos j).ne']

theorem Route.rank_prime (r : Route E n M ξ c R) (p : pr) (t : ℝ) (ht : 0 ≤ t) :
    (b.state ξ).rank - (b.state (ξ + TIndex.prime p t)).rank = len (R.prim p t) := by
  have hw := r.valid.2.2.le
  rw [GRW.state_add, TIndex.deg_prime, State.rank, State.rank,
    Prod.fst_sub, sub_zero, Prod.snd_sub, ← r.agree, c.pd.delta,
    prim_len R (fun i => c.mass_mul_vol (K i)), ← mul_sub, max_eq_left hw,
    max_eq_left (le_min ht hw), sub_sup, sub_sub_cancel, sub_zero]

theorem for_triangle (E : Geo) (hξ : b.Valid ξ) {v d w}
    (h : TapeTriangle (b.state ξ).1 v d w) {t : ℚ} (ht : t ≤ 1.03) :
    ∃ c : Chart (Fin b.g), ∃ (S : Finset (Fin b.g)) (G : ℕ → Fin b.g → Finset Pt),
      c.A = (b.state ξ).1 ∧ (∀ j, Patched E S j (G j)) ∧ S.card ≤ 2 ∧
      (∀ i ∈ S, (t : ℝ) ≤ c.spans i) ∧ fraction c.spans S t = (t : ℝ)^2 / 32 ∧
      ∀ j, ∀ x ∈ lifts c (G j), Hit j v x ∧ Hit j d x ∧ Hit j w x := by
  obtain ⟨y, z, k, hne, hy, hz, rfl, h⟩ := h
  let S : Finset (Fin b.g) := {y, z}
  have hs (i) (hi : i ∈ S) : (b.state ξ).1.SplitFour i := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hy
    · exact hz
  have hp := hξ.2.1
  have hs' i hi := (hs i hi).inv hp.det_ne_zero
  obtain ⟨c, hc, he⟩ := Chart.exists_block hp S (fun _ _ i hi => (hs' i hi).off)
  have hy' : y ∈ S := by simp [S]
  have hz' : z ∈ S := by simp [S]
  choose G hg hit using fun j => exists_triangle_array E c j hne k
    (he _ hy').1 (he _ hz').1
  have ha (i) (hi : i ∈ S) : c.spans i = 4 := by
    rw [Chart.spans, (he i hi).2, (hs' i hi).diag]
    simp
  refine ⟨c, S, G, hc, hg, (Finset.card_pair hne).le, fun i hi => ?_, ?_, fun j x hx => ?_⟩
  · rw [ha i hi]
    exact_mod_cast ht.trans (show (1.03:ℚ) ≤ 4 by norm_num)
  · rw [fraction_pair _ hne, ha y hy', ha z hz']
    norm_num
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hit j x hx
    · exact ⟨(hit j x hx).1, (hit j x hx).2.2, (hit j x hx).2.1⟩

variable [UFree u]
variable [GeometryAPI] [TapeProjAPI] [Hub.RepAPI] [Hub.CellAPI] [Hub.VDownAPI] [Hub.ProbeAPI]

namespace Ready

variable (h : Ready E pr n M σ)
include h

theorem rules :
    (stencil E pr n M).Rules σ.cut (fun ξ => (b.state ξ).rank) where
  sup_sp := σ.cut_sup
  nonneg _ := State.rank_nonneg _
  pure_sup := purePrime_sup M
  pure_zero := purePrime_zero M
  pure_sp {f} _ := purePrime_specified M σ h.crit h.primes (fun i => b.mass_mul_vol (K i)) f
  pure_rank {f} hf := (Itinerary.pure_corank M (fun w => (h.initial w).some)
    (fun i => b.mass_mul_vol (K i)) hf).trans (state_rank_pure b f).symm
  ker := by
    rintro ξ _ _ ⟨c, R, r, rfl⟩
    refine ⟨iSup_le fun p => r.proj.push_le.mp ((r.prim p (ξ.2 p)).trans ?_), ?_⟩
    · rw [sub_self, prim_zero]
    · rw [r.proj.len_ker, sub_sub_cancel, total_residual_state _ r.agree]
  enough {ξ} hξ hr := by
    obtain ⟨c, hc⟩ := Chart.exists_chart (valid hξ hr).2.1
    obtain ⟨r⟩ := h.route (valid hξ hr) hc (h.residual c _).some
    exact ⟨_, r.candidate⟩
  step {ξ} hξ hr w fresh t ht := by
    have hv := valid hξ hr
    let j : Fin b.g := ⟨0, b.g_pos⟩
    obtain ⟨c, hc, he⟩ := Chart.exists_v hv.2.1 j w.col
    obtain ⟨k, rfl⟩ : ∃ k, w = (c.v j).wall k :=
      ⟨w.label, by rw [he, Wall.wall_col]⟩
    obtain ⟨r⟩ := h.route hv hc (h.residual c _).some
    obtain ⟨G, hg, hd, hb⟩ := exists_wall_array_fresh E c j k ξ fresh
    have hT : 0 < min (c.spans j) (t : ℝ) := lt_min (c.spans_pos _) (Rat.cast_pos.mpr ht)
    obtain ⟨x, hx, guard, gain⟩ := r.detect_fraction h hT hg (by simp)
      (by simp)
    refine ⟨_, x, r.candidate, hx, ?_, ?_⟩
    · rw [r.rank_wall, sup_comm, ← gap_eq_sup, ← r.proj.len_push]
      exact gain
    · rintro ζ hζ hz _ ⟨_, _, r', rfl⟩
      apply guard r'
      filter_upwards [hb] with i hb y hy
      rw [hb y hy, add_zero]
      exact (min_le_right ..).trans ((Rat.cast_le.mpr hz).trans
        (le_bill_of_hit hζ (hit_of_lift (hd i) hy)))

theorem height (hξ : 0 ≤ ξ) :
    M.a.ht ((stencil E pr n M).cut ξ) = 0 := by
  rcases le_or_gt (b.state ξ).rank 0 with hr | hr
  · rw [h.rules.eq_top hξ hr, M.a.ht_top]
  obtain ⟨_, _, _, r, rfl⟩ := h.rules.enough hξ hr
  rw [h.rules.eq_ker hξ r.candidate, r.proj.ht_ker]

theorem kernel (r : Route E n M ξ c R) :
    r.proj.ker = (stencil E pr n M).cut ξ :=
  (h.rules.eq_ker r.valid.1 r.candidate).symm

theorem prime (r : Route E n M ξ c R) (p : pr) (t : ℝ) (ht : 0 ≤ t) :
    r.proj.push ((stencil E pr n M).cut (ξ + TIndex.prime p t)) = R.prim p t := by
  apply eq_of_len_eq
  · rw [h.rules.cut_add_prime r.valid.1 p ht, r.proj.push_sup, ← h.kernel r, r.proj.push_ker,
      bot_sup_eq]
    simp only [stencil, purePrime_single]
    exact (r.prim p (ξ.2 p + t)).trans_eq (by rw [add_sub_cancel_left])
  · have le : ξ ≤ ξ + TIndex.prime p t :=
      le_add_of_nonneg_right ((TIndex.prime_nonneg ..).mpr ht)
    rw [← r.rank_prime p t ht, r.proj.len_push, h.kernel r,
      gap_of_ge (h.rules.monotone le)]
    refine Eq.trans ?_ (congrArg₂ (· - ·) (h.rules.detect r.valid.1).2
      (h.rules.detect (r.valid.1.trans le)).2)
    rw [sub_sub_sub_cancel_left]

section

variable (hξ : 0 ≤ ξ) {G : ℕ → Fin b.g → Finset Pt} {t : ℚ} {x : M.a.L}
  (guard : Route.Guarded E n M ξ c G t x)
include hξ guard

theorem le_increment {d : b.Index pr} (hd : 0 ≤ d)
    (hbill : ∀ j, ∀ y ∈ lifts c (G j), bill d j y = t) :
    (stencil E pr n M).cut ξ ⊔ x ≤ (stencil E pr n M).cut (ξ + d) := by
  refine sup_le (h.rules.monotone (le_add_of_nonneg_right hd))
    (h.rules.contains (add_nonneg hξ hd) ?_)
  rintro _ ⟨_, _, r, rfl⟩
  exact guard r (.of_forall fun j y hy => by rw [bill_add, hbill j y hy, add_comm])

theorem le_wall {w : Wall (Fin b.g)} (ht : 0 ≤ t)
    (hw : ∀ j, ∀ y ∈ lifts c (G j), Hit j w y) :
    (stencil E pr n M).cut ξ ⊔ x ≤ (stencil E pr n M).cut (ξ + TIndex.wall w t) :=
  h.le_increment hξ guard ((TIndex.wall_nonneg ..).mpr ht)
    (fun j y hy => bill_wall (hw j y hy) _)

end

theorem wall (r : Route E n M ξ c R)
    (j : Fin b.g) (k : ℤ) (t : ℚ) (ht : 0 < t) (ha : t ≤ c.a j)
    (B : Box) (hu : B.m ≤ (b.state ξ).2) (z : Tint) :
    wallPatch E R n B z j k t ≤ r.proj.push
      ((stencil E pr n M).cut (ξ + TIndex.wall ((c.v j).wall k) t)) := by
  choose G hg hd using fun i => exists_wall_array E c i j k
  have ha' : ∀ i ∈ ({j} : Finset (Fin b.g)), (t : ℝ) ≤ c.spans i := by
    simpa [Chart.spans] using ha
  obtain ⟨x, _, guard, gain⟩ := r.detect h (Rat.cast_pos.mpr ht) hg (by simp) ha' hu z
  refine le_trans ?_ (gain.trans (r.proj.push_mono
    (le_sup_right.trans (h.le_wall r.valid.1 guard ht.le (fun i _ => hit_of_lift (hd i))))))
  refine R.r₁.lim_mono ?_
  filter_upwards [h.high.exhausts.nf z.F, eventually_allIn h.high (fun i => (hg i).alg)]
    with i hz hg
  exact Finset.sup_le fun q hq =>
    le_patch_singleton (H i) _ hu hz hg (by rw [hd]; exact hq) (n i) t

theorem triangle (hξ : b.Valid ξ) {v d w} (ht : TapeTriangle (b.state ξ).1 v d w)
    (T : ℚ) (hp : 0 < T) (hT : T ≤ 1.03) :
    let q := (stencil E pr n M).cut
    ∃ x, q ξ ≤ x ∧ σ.cut x ∧
      (b.state ξ).rank * (T : ℝ)^2 / 32 ≤ len x - len (q ξ) ∧
      x ≤ q (ξ + TIndex.wall w T) ∧
      ∀ t : ℚ, 0 ≤ t → t ≤ T →
        x ≤ q (ξ + TIndex.wall v t) ⊔ q (ξ + TIndex.wall d (T - t)) := by
  obtain ⟨c, S, G, hc, hg, hS, ha, he, hit⟩ := for_triangle E hξ ht hT
  obtain ⟨r⟩ := h.route hξ hc (h.residual c _).some
  obtain ⟨x, hx, guard, gain⟩ := r.detect_fraction h (Rat.cast_pos.mpr hp) hg hS ha
  dsimp only
  refine ⟨_ ⊔ x, le_sup_left, σ.cut_sup (h.rules.detect hξ.1).1 hx, ?_,
    h.le_wall hξ.1 guard hp.le (fun j y hy => (hit j y hy).2.2), ?_⟩
  · rw [he, ← mul_div_assoc, r.proj.len_push, h.kernel r, gap_eq_sup, sup_comm] at gain
    exact gain
  · intro t ht₀ ht'
    rw [← h.rules.cut_add_walls ξ ht.ne_uv ht₀ (sub_nonneg.mpr ht'), add_assoc]
    refine h.le_increment hξ.1 guard (add_nonneg ((TIndex.wall_nonneg ..).mpr ht₀)
      ((TIndex.wall_nonneg ..).mpr (sub_nonneg.mpr ht'))) ?_
    intro j y hy
    rw [bill_add, bill_wall (hit j y hy).1, bill_wall (hit j y hy).2.1,
      Rat.cast_sub, add_sub_cancel]

theorem finish : Nonempty (Indexed E pr n M σ) := by
  let res (c : Chart (Fin b.g)) (w) := (h.residual c w).some
  let route {ξ : b.Index pr} (hξ : b.Valid ξ) (c : Chart (Fin b.g)) (hc) :=
    (h.route hξ hc (res c (b.state ξ).2)).some
  refine ⟨{
    res := res
    cut := (stencil E pr n M).cut
    zero := h.rules.cut_zero
    sup := fun _ _ => h.rules.cut_sup ..
    height := h.height
    rank := fun hξ => (h.rules.detect hξ).2
    specified := fun hξ => (h.rules.detect hξ).1
    proj := fun hξ c hc => (route hξ c hc).proj
    ker := fun hξ c hc => h.kernel (route hξ c hc)
    prime := fun hξ c hc => h.prime (route hξ c hc)
    wall := fun hξ c hc => h.wall (route hξ c hc)
    triangle := h.triangle
    profile := ?_
  }⟩
  intro ξ hξ c hc B hu z β hb he S p hp
  obtain ⟨f, hf, hs, he, hl⟩ := (route hξ c hc).profile h hu hb he S hp z
  exact ⟨f, hf, hs, he, fun hξ' c' hc' => hl (route hξ' c' hc')⟩

end Ready

public theorem fill_indexed : IndexedGap where
  obtain_indexed := by
    intro E pr hp C I v _ K n hh b H M S crit
    exact Ready.finish ⟨hp, hh, crit⟩

end OAI.NumberTheory.BSD.C04.First
