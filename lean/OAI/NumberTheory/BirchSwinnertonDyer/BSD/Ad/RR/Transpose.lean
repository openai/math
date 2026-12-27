module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Echo

/-! # Band transposition by multiplication -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}

variable {N L M k : ℕ}


def expo : Band L M → ℤ := Sum.elim negExp posExp

lemma expo_inj : Function.Injective (expo (L:=L) (M:=M)) :=
  negExp_inj.sumElim posExp_inj fun i j => (minus_neg i).trans_le (Int.natCast_nonneg j) |>.ne

lemma expo_span {i : ℤ} (hl : -(L:ℤ) ≤ i) (hm : i < M) :
    ∃ j : Band L M, expo j = i := by
  rcases lt_or_ge i 0 with hi | hi
  · obtain ⟨j,h⟩ := negExp_span hl hi; exact ⟨.inl j,h⟩
  · obtain ⟨j,h⟩ := posExp_span hi hm; exact ⟨.inr j,h⟩

lemma expo_lt (j : Band L M) : expo j < M := by
  cases j with
  | inl i => exact (minus_neg i).trans_le (Int.natCast_nonneg _)
  | inr i => exact Int.ofNat_lt.mpr i.isLt

namespace Rig
variable (g : Rig p H)

def center (i : ι) := (g.v i).c 0

def Start (f : X → ℂ) (N : ℕ) : Prop :=
  ∀ i, Starts (-(N:ℤ)) ((g.v i).read f)

def band (f : X → ℂ) (L M : ℕ) (i : ι) (k : Band L M) :=
  (g.v i).tap 0 (expo k) f

lemma band_coeff (f : X → ℂ) (L M : ℕ) (i : ι) (k : Band L M) :
    g.band f L M i k = coeff (expo k) ((g.v i).read f) := by
  rw [band,Vessel.tap_coeff,Vessel.look_zero]

lemma col_other {i j : ι} (h : i ≠ j) (m : ℕ) : Starts 0 ((g.v i).look 0 (g.col j m)) :=
  ((g.v i).look_regular g.zero).mpr (g.col_away (g.center_injective.ne h) _)

lemma col_start (j : ι) (m : Fin N) : g.Start (g.col j m) N := by
  intro i
  rw [← Vessel.look_zero]
  by_cases h : i=j
  · subst i
    exact ((g.v j).mode_starts g.zero (minus_neg m).le).weaken (by unfold minus; omega)
  · exact (g.col_other h m).weaken (by omega)

lemma col_band (j : ι) (m : Fin N) :
    modeColumn g.graph j m = g.band (g.col j m) N (2*N) := by
  funext i k
  cases k with
  | inr n => rfl
  | inl k =>
    change (if i = j ∧ k = m then (1:ℂ) else 0) = (g.v i).tap 0 (minus k) (g.col j m)
    by_cases h : i=j
    · subst i; simpa [Fin.val_inj,col] using ((g.v j).mode_tap g.zero k m).symm
    rw [Vessel.tap_coeff,(g.col_other h m).coeff_eq_zero (minus_neg k)]
    simp [h]

lemma reads [Fintype ι] [CompactSpace X] (hf : g.Start f (2*N))
    (hout : ∀ x, (∀ j, x ≠ g.center j) → Depth x (p.d x) f)
    (y : Fin k → X) :
    Reads g.pane y (g.band f (2*N) N) (fun t => fill f (y t)) := by
  have hs j := hf j
  simp only [← Vessel.look_zero] at hs
  have h : fill f = ∑ j, ∑ m : Fin (2*N),
      g.band f (2*N) N j (.inl m) • g.col j m := by
    rw [← p.stamp_sum g.center_injective hout]
    exact Finset.sum_congr rfl fun j _ => (g.v j).stamp_neg g.zero (hs j)
  refine ⟨fun i n => ?_,fun t => ?_⟩
  · unfold band
    conv_lhs => rw [← (g.v i).tap_fill g.zero (((g.v i).look_depth g.zero).mp (hs i)).mer,h]
    simp [band,graph,mul_comm]
    rfl
  · rw [h]
    simp [pane,mul_comm]

structure Gate (P : X → ℂ) (N : ℕ) (B : ℝ) : Prop where
  start : ∀ i, Depth (g.center i) (-(N:ℤ)) P
  hol : ∀ x, (∀ i, x ≠ g.center i) → HolAt P x
  bound : ∀ x ∈ H.outside, ‖P x‖ ≤ B

def mix (P : X → ℂ) (N : ℕ) : Mixer ι N :=
  fun i k l => coeff (expo k - expo l) (P ∘ (g.v i).c)

namespace Gate
variable {g} {P : X → ℂ} {B : ℝ} (h : g.Gate P N B)
include h

lemma mix_bound (i : ι) : Sotto B (g.mix P N i) := by
  intro k l
  have hz (z : ℂ) (hn : z ≠ 0) (hz : ‖z‖ ≤ 1) :
      AnalyticAt ℂ (P ∘ (g.v i).c) z := by
    have hr := hz.trans g.gt.le
    refine (holAt_chart (g.v i).c ((g.v i).src hr)).mp
      (h.hol _ (fun j e => ?_))
    by_cases he : i=j
    · subst j; exact hn ((g.v i).inj hr g.zero e)
    exact Set.disjoint_left.mp (g.sep he) ((g.v i).mem hr)
      (e.symm ▸ (show g.center j ∈ (g.v j).disk from (g.v j).mem g.zero))
  have hb z (hz : ‖z‖ = 1) : ‖(P ∘ (g.v i).c) z‖ ≤ B :=
    h.bound _ (H.edge_subset i ⟨z,by simpa,rfl⟩)
  simpa [mix] using norm_coeff_le (expo k - expo l) one_pos hz hb

lemma starts (i : ι) : Starts (-(N:ℤ)) (P ∘ (g.v i).c) :=
  (depth_chart (g.v i).c ((g.v i).src g.zero)).mp (h.start i)

omit h in
private lemma read_mul (P f : X → ℂ) (i : ι) :
    (g.v i).read (P*f) = (P ∘ (g.v i).c) * (g.v i).read f :=
  funext fun _ => mul_div_assoc ..

lemma product (hf : g.Start f N) : g.Start (P*f) (2*N) := by
  intro i
  rw [read_mul,show -((2*N:ℕ):ℤ) = -(N:ℤ)+ -N by omega]
  exact (h.starts i).mul (hf i)

lemma apply (hf : g.Start f N) :
    runs (g.mix P N) (g.band f N (2*N)) = g.band (P*f) (2*N) N := by
  funext i k
  simp only [runs,band_coeff,read_mul]
  symm
  refine (h.starts i).convolve expo_inj (hf i) _ (fun _ hlo hhi => expo_span hlo ?_)
  have := expo_lt k
  omega

lemma eval_zero (hx : x ∈ coast H) (h0 : P x = 0) (hf : Depth x (p.d x) f) :
    fill (P*f) x = 0 := by
  have hp := h.hol x (g.far hx)
  rw [g.free x hx] at hf
  rw [fill_mul hp.depth hf,hp.fill_eq,h0,zero_mul]

variable [Fintype ι] [CompactSpace X]

lemma transposes (hB : 1 ≤ B)
    (r : Fin k → ℂ) (m : ℂ → X) (y : Fin k → X) (e : Fin k → ι → ℕ → ℂ)
    (hy : ∀ u, y u ∈ coast H) (hin : Function.Injective y)
    (hm : ∀ u, m (r u) = y u) (hhol : ∀ u, HolAt m (r u))
    (he : ∀ u i n, e u i n = (g.v i).tap 0 n (p.beacon m (r u)))
    (h0 : ∀ u, P (y u) = 0) (hd : ∀ u, ‖deriv (P ∘ m) (r u)‖ = 1) :
    Transposes g.pane N y e B := by
  refine ⟨_,h.mix_bound, fun j b => ?_,fun u => ?_⟩
  · rw [g.col_band,h.apply (g.col_start j b)]
    have eq : (0 : Fin k → ℂ) = fun t => fill (P * g.col j b) (y t) := funext fun t =>
      (h.eval_zero (hy t) (h0 t) (g.col_away (g.far (hy t) j) b)).symm
    rw [eq]
    exact g.reads (h.product (g.col_start j b))
      (fun x hx => (h.hol x hx).depth.reg_mul (g.col_away (hx j) b)) y
  let f := p.beacon m (r u)
  have hf x (hx : x ≠ y u) : Depth x (p.d x) f := p.beacon_away (by rwa [hm])
  have reg i : Starts 0 ((g.v i).look 0 f) :=
    ((g.v i).look_regular g.zero).mpr (hf _ (g.far (hy u) i).symm)
  have start : g.Start f N := fun i => by rw [← Vessel.look_zero]; exact (reg i).weaken (by omega)
  have echo : echoColumn e u = g.band f N (2*N) := by
    funext i l
    cases l with
    | inl l => exact ((reg i).coeff_eq_zero (minus_neg l)).symm
    | inr l => exact he u i l
  rw [echo,h.apply start]
  have hp : HolAt P (m (r u)) := by rw [hm]; exact h.hol _ (g.far (hy u))
  have hét : ÉtAt P (m (r u)) :=
    ét_intermediate (hhol u) hp (étAt_complex.mpr
      ⟨holAt_complex.mp (hp.comp (hhol u)), norm_pos_iff.mp (by rw [hd]; exact one_pos)⟩)
  obtain ⟨hreg,heval⟩ := p.beacon_product (by rw [hm]; exact g.free _ (hy u))
    (hhol u) hét (by rw [hm,h0])
  rw [hm] at hreg heval
  refine ⟨deriv (P ∘ m) (r u), by rwa [hd], by rwa [hd,mul_one], ?_⟩
  have eq : (fun t => if t=u then deriv (P ∘ m) (r u) else 0) =
      fun t => fill (P*f) (y t) := by
    funext t
    split
    · next ht => subst t; exact heval.symm
    · next ht => exact (h.eval_zero (hy t) (h0 t) (hf _ (hin.ne ht))).symm
  rw [eq]
  refine g.reads (h.product start) (fun x hx => ?_) y
  by_cases hxu : x = y u
  · rw [hxu,g.free _ (hy u)]; exact hreg
  exact (h.hol x hx).depth.reg_mul (hf x hxu)

end Gate
end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
