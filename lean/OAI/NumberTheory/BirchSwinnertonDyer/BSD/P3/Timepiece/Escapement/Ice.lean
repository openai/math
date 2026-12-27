module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Urn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sync
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Manual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Capacity

/-!
# Freezing

Quantitative convergence to actual ideals for tightened profiles, with
inheritance of split-price certificates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory Filter SharedCat
open scoped Topology

variable {p : Nat.Primes}
variable {C : Type*} [Category* C] [Abelian C] [Length C]

variable {m m' : ℕ → Prof p} {w w' : ℝ}

/-- Limit subobject, used where the limit exists by capacity. -/
def frost {X : C} (I : Prof p → Subobject X) (m : ℕ → Prof p) : Subobject X :=
  limUnder atTop fun n => I (m n)

lemma frost_const {X : C} (I : Prof p → Subobject X) (f : Prof p) :
    frost I (fun _ => f) = I f :=
  tendsto_const_nhds.limUnder_eq

lemma frost_congr {X : C} (I : Prof p → Subobject X) (h : m =ᶠ[atTop] m') :
    frost I m = frost I m' :=
  congrArg lim (map_congr (h.fun_comp I))

namespace Ramp.WSys

def rime (W : WSys C) (I : Prof p → W.Ink) (m : ℕ → Prof p) : W.Ink :=
  fun Q => frost (fun f => I f Q) m

namespace License

variable [Length.Complete C] {W : WSys C} {I : Prof p → W.Ink} {d : ℝ}
variable (L : W.License d (urn p) I)
include L

private lemma dist_pair (hm : Tight m w) :
    ∀ᶠ n in atTop, ∀ k ≥ n, ∀ Q : Quad,
      dist (I (m k) Q) (I (m n) Q) ≤ d * (2 * Q.x.w ^ 2 / (n+1)) := by
  filter_upwards [hm.tail, eventually_forall_ge_atTop.mpr hm.eventually_nonneg] with n hn h
  intro k hk Q
  have e := L.capacity (Nat.cast_nonneg n) (h k hk) hn.1 Q
  simpa [hn.2.2 k hk, hn.2.2 n le_rfl] using e

omit L in
lemma error_tends (d x : ℝ) :
    Tendsto (fun n : ℕ => d * (2 * x ^ 2 / (n+1))) atTop (𝓝 0) := by
  simpa [Function.comp_def] using ((tendsto_const_div_atTop_nhds_zero_nat
    (2 * x ^ 2)).comp (tendsto_add_atTop_nat 1)).const_mul d

lemma tendsto_rime (hm : Tight m w) (Q : Quad) :
    Tendsto (fun n => I (m n) Q) atTop (𝓝 (W.rime I m Q)) := by
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨n, hn, e⟩ := ((L.dist_pair hm).and
    ((error_tends d Q.x.w).eventually (gt_mem_nhds hε))).exists
  exact ⟨n, fun k hk => (hn k hk Q).trans_lt e⟩

/-- Capacity between two frozen branches. At every cutoff `r`, `f` exists
by stabilization of averages (`Tight.freezes`). -/
lemma capacity_rime (hm : Tight m w) (hm' : Tight m' w')
    {r : ℝ} (hr : 0 ≤ r) {f : Prof p} (h : ∀ᶠ k in atTop, avg r (m k - m' k) = f)
    (Q : Quad) :
    dist (W.rime I m Q) (W.rime I m' Q) ≤
      d * (Q.x.w * wd |f| + 2 * Q.x.w ^ 2 / (r+1)) := by
  apply le_of_tendsto ((L.tendsto_rime hm Q).dist (L.tendsto_rime hm' Q))
  filter_upwards [hm.eventually_nonneg, hm'.eventually_nonneg, h] with k hk hk' e
  exact e ▸ L.capacity hr hk hk' Q

/-- Quantitative convergence bound, usable at once for all licensed windows:
the hypothesis on `n` comes entirely from the profile sequence. -/
lemma dist_rime (hm : Tight m w) {n : ℕ} (h : ∀ k ≥ n, avg n (m k) = m n) (Q : Quad) :
    dist (I (m n) Q) (W.rime I m Q) ≤ d * (2 * Q.x.w ^ 2 / (n+1)) := by
  apply le_of_tendsto (tendsto_const_nhds.dist (L.tendsto_rime hm Q))
  filter_upwards [eventually_ge_atTop n, hm.eventually_nonneg] with k hk hk'
  have hn : 0 ≤ m n := h k hk ▸ avg_nonneg n hk'
  simpa [h k hk, h n le_rfl] using L.capacity (Nat.cast_nonneg n) hn hk' Q

lemma strong_rime (hm : Tight m w) : W.Strong d (W.rime I m) w := by
  refine Strong.of_tendsto (i := fun n => I (m n)) ?_ (L.tendsto_rime hm)
  filter_upwards [hm.tail] with n hn
  rw [← hn.2.1]
  exact L.strong hn.1

lemma rime_antitone (hm : Tight m w) (hm' : Tight m' w')
    (h : ∀ᶠ n in atTop, m n ≤ m' n) : W.rime I m' ≤ W.rime I m := by
  intro Q
  apply le_of_tendsto_of_tendsto (L.tendsto_rime hm' Q) (L.tendsto_rime hm Q)
  filter_upwards [h, hm.eventually_nonneg] with n e hn
  exact L.over (.«enough» hn e) Q le_rfl

lemma splice_rime (hm : Tight m w) (hm' : Tight m' w')
    {M E : ℝ} (hM : 1 ≤ M) (h : Spare m m' M E) :
    W.Splice d (W.rime I m) (W.rime I m') (W.rime I (m + m')) w w' M E := by
  refine Splice.of_tendsto (i := fun n => I (m n)) (j := fun n => I (m' n))
    (k := fun n => I ((m + m') n)) ?_ (L.tendsto_rime hm) (L.tendsto_rime hm')
    (L.tendsto_rime (hm.add hm')) tendsto_const_nhds
  filter_upwards [hm.tail, hm'.tail, h.tail] with n hn hn' s
  rw [← hn.2.1, ← hn'.2.1]
  exact L.splice hn.1 hn'.1 hM s

end License
end Ramp.WSys
end BSD.P3.Timepiece.Escapement

/-!
## Concentrated seams on the finite boxes

Use the licenses on boards to pass from densities to any tight profiles.
At a given finite box this produces a single ideal, independent of the
enclosing board; hence the triple-axis limit echoes the triangle for densities.
-/


namespace BSD.P3.Timepiece.Escapement.Drama

open _root_.CategoryTheory CategoryTheory Filter Ramp SharedCat P2
open scoped Topology

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
variable {I : Type} [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable {i j k : I} {s : State p I}
variable {m m' : ℕ → Prof p} {w w' a b : ℝ}

/-- Concentrated ideal at a finite state. Used on live `i,j` on a licensed board,
where `Tight` guarantees convergence. -/
def ice (i j : I) (X Y : Fob p) (m : ℕ → Prof p) (s : State p I) : Subobject (A.obj B s) :=
  frost (fun f => A.sync B i j X Y f s) m

theorem ice_const (i j : I) (X Y : Fob p) (f : Prof p) (s : State p I) :
    A.ice B i j X Y (fun _ => f) s = A.sync B i j X Y f s :=
  frost_const (fun g => A.sync B i j X Y g s) f

theorem ice_congr (i j : I) (X Y : Fob p) (h : m =ᶠ[atTop] m') (s : State p I) :
    A.ice B i j X Y m s = A.ice B i j X Y m' s :=
  frost_congr (fun f => A.sync B i j X Y f s) h

section

variable (F G : Fob p) {t : Quad → State p I}
variable (h : Board t i j F.rate G.rate) (hl : ∀ Q, (t Q).AllLive)
include h hl

theorem ice_strong (hm : Tight m w) :
    (A.windows B t h.antitone).Strong (h.factor R c n)
      (fun Q => A.ice B i j F G m (t Q)) w :=
  (A.sync_license B F G h hl).strong_rime hm

theorem ice_splice (hm : Tight m w) (hm' : Tight m' w')
    {M E : ℝ} (hM : 1 ≤ M) (pays : Spare m m' M E) :
    (A.windows B t h.antitone).Splice (h.factor R c n)
      (fun Q => A.ice B i j F G m (t Q))
      (fun Q => A.ice B i j F G m' (t Q))
      (fun Q => A.ice B i j F G (m + m') (t Q)) w w' M E :=
  (A.sync_license B F G h hl).splice_rime hm hm' hM pays

theorem dist_ice (hm : Tight m w) {N : ℕ} (hN : ∀ k ≥ N, avg N (m k) = m N) (Q : Quad) :
    dist (A.sync B i j F G (m N) (t Q)) (A.ice B i j F G m (t Q)) ≤
      h.factor R c n * (2 * Q.x.w ^ 2 / (N+1)) :=
  (A.sync_license B F G h hl).dist_rime hm hN Q

end

theorem tendsto_ice (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    (dx : (s.rim i).depth = a • X.rate) (dy : (s.rim j).depth = b • Y.rate)
    (hm : Tight m w) :
    Tendsto (fun l => A.sync B i j X Y (m l) s) atTop (𝓝 (A.ice B i j X Y m s)) := by
  obtain ⟨t, Q, h, rfl⟩ := Board.through hij X.rate_nonneg Y.rate_nonneg (hl i) (hl j) dx dy
  exact (A.sync_license B X Y h (fun _ => h.allLive _ _ hl)).tendsto_rime hm Q

theorem ice_antitone (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    (dx : (s.rim i).depth = a • X.rate) (dy : (s.rim j).depth = b • Y.rate)
    (hm : Tight m w) (hm' : Tight m' w') (hle : ∀ᶠ l in atTop, m l ≤ m' l) :
    A.ice B i j X Y m' s ≤ A.ice B i j X Y m s := by
  obtain ⟨t, Q, h, rfl⟩ := Board.through hij X.rate_nonneg Y.rate_nonneg (hl i) (hl j) dx dy
  exact (A.sync_license B X Y h (fun _ => h.allLive _ _ hl)).rime_antitone hm hm' hle Q

theorem ice_reverse (i j : I) (X Y : Fob p) (s : State p I)
    (h : ∀ᶠ l in atTop, ∀ σ, m' l σ⁻¹ = m l σ) :
    A.ice B i j X Y m s = A.ice B j i Y X m' s := by
  unfold ice frost limUnder
  exact congrArg lim (map_congr (h.mono fun _ hl => A.sync_reverse B i j X Y s hl))

theorem ice_triangle (X Y Z : Fob p)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hl : s.AllLive)
    (dx : (s.rim i).depth = a • X.rate) (dy : (s.rim j).depth = b • Y.rate)
    {d : ℝ} (dz : (s.rim k).depth = d • Z.rate)
    {m'' : ℕ → Prof p} {w'' : ℝ}
    (hm : Tight m w) (hm' : Tight m' w') (hm'' : Tight m'' w'')
    (h : ∀ᶠ l in atTop, ∀ σ τ, 0 < m l σ → 0 < m' l τ → m l σ + m' l τ ≤ m'' l (σ * τ)) :
    A.ice B i k X Z m'' s ≤ A.ice B i j X Y m s ⊔ A.ice B j k Y Z m' s := by
  apply le_of_tendsto_of_tendsto (A.tendsto_ice B X Z hik hl dx dz hm'')
    ((A.tendsto_ice B X Y hij hl dx dy hm).sup_nhds (A.tendsto_ice B Y Z hjk hl dy dz hm'))
  filter_upwards [hm.eventually_nonneg, hm'.eventually_nonneg, hm''.eventually_nonneg, h]
    with l hf hg he ht
  exact A.sync_triangle B X Y Z hij hik hjk hl hf hg he ht

end BSD.P3.Timepiece.Escapement.Drama

end OAI.NumberTheory.BirchSwinnertonDyer
