module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Motion
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# First transfer: from a padded test to a tiny test

Based on Synthetic II. Use shifted nested windows. The transfers at
consecutive points of a fine half-line mesh agree by comparing to a
second (smaller) family.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

variable {R : Type} [Ring R]

namespace Win
open Real MeasureTheory

/-- Soft cutoff with explicit cost; also used later in amplification. -/
theorem soften (w : Win) {U : ℝ} (hp : 0 ≤ U) (r : ∀ t, 0 < w t → |t| ≤ U)
    {c : ℝ} (cp : 0 < c) :
    ∃ v : Win, v ≤ w ∧ (∀ t, 0 < v t → v t + c ≤ w t) ∧
      w.mass ≤ v.mass + 4 * U * c := by
  let f t := smoothTransition ((w t - c) / c) * (w t - c)
  have zero t (h : w t ≤ c) : f t = 0 := by
    have q := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) cp.le
    simp [f,smoothTransition.zero_of_nonpos q]
  have non t : 0 ≤ f t := by
    rcases le_total (w t) c with h|h
    · exact (zero t h).ge
    exact mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr h)
  have gap t (p : 0 < f t) : f t + c ≤ w t := by
    have h : c ≤ w t := le_of_not_gt (fun h ↦ p.ne' (zero t h.le))
    exact le_sub_iff_add_le.mp (mul_le_of_le_one_left (sub_nonneg.mpr h)
      (smoothTransition.le_one _))

  have le t : f t ≤ w t := by
    rcases le_or_gt (f t) 0 with n|p
    · exact n.trans (w.nonneg _)
    linarith [gap t p]
  let v : Win := ⟨f, non,
    (smoothTransition.contDiff.comp
      ((w.smooth.sub contDiff_const).div_const c)).mul (w.smooth.sub contDiff_const),
    HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-U) U) isCompact_Icc (fun t h ↦
        abs_le.mp (r t ((lt_of_le_of_ne (non t) (Ne.symm h)).trans_le (le t))))⟩
  refine ⟨v,le,gap,?_⟩
  calc
    _ = ∫ t in Set.Icc (-U) U, w t :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦
        le_antisymm (le_of_not_gt (fun p ↦ ht (abs_le.mp (r t p)))) (w.nonneg _))).symm
    _ ≤ ∫ t in Set.Icc (-U) U, v t + 2*c := by
      refine setIntegral_mono_on w.integrable.integrableOn
        (v.integrable.integrableOn.add continuous_const.integrableOn_Icc) measurableSet_Icc ?_
      intro t _
      rcases le_total (w t) (2*c) with h|h
      · linarith [v.nonneg t]
      have e : v t = w t - c := by
        exact (congrArg (· * (w t - c)) (smoothTransition.one_of_one_le
          (show 1 ≤ (w t-c)/c from (le_div_iff₀ cp).mpr (by linarith)))).trans (one_mul _)
      linarith
    _ ≤ _ := by
      rw [integral_add v.integrable.integrableOn continuous_const.integrableOn_Icc]
      refine add_le_add (setIntegral_le_integral v.integrable
        (Filter.Eventually.of_forall v.nonneg)) (le_of_eq ?_)
      simp [Measure.real,hp]
      ring

end Win

namespace Join

open Filter

theorem step {b : ℝ} {w : Win} (m : b < w.mass) :
    ∃ v : Win, b < v.mass ∧ v ≤ w ∧ ∃ δ > 0, Inside v w δ := by
  obtain ⟨U,hp,r⟩ := ((eventually_gt_atTop (0:ℝ)).and w.eventually_bounds).exists
  obtain ⟨c,cp,q⟩ := exists_between (div_pos (sub_pos.mpr m)
    (show 0 < 4 * U by positivity))
  obtain ⟨v,le,g,k⟩ := w.soften hp.le r.range cp
  refine ⟨v,by linarith [(lt_div_iff₀ (show 0 < 4*U by positivity)).mp q],le,?_⟩
  obtain ⟨d,p,t⟩ := Metric.uniformContinuous_iff.mp
    (w.compact.uniformContinuous_of_continuous w.smooth.continuous)
    (c/2) (by positivity)
  refine ⟨min (d/2) (c/2),by positivity,fun x y h l ↦ ?_⟩
  have a : dist x y < d := by
    rw [Real.dist_eq]
    exact (l.trans (min_le_left ..)).trans_lt (by linarith)
  have z := t a
  rw [Real.dist_eq, abs_lt] at z
  linarith [g x h, min_le_right (d/2) (c/2)]

open scoped Topology

private theorem stairs {b : ℝ} {w : Win} (m : b < w.mass) (N : ℕ) :
    ∃ u : ℕ → Win, (∀ k, b < (u k).mass ∧ u k ≤ w) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : ℕ, i < j → j ≤ N → Inside (u j) (u i) δ := by
  let T := {v : Win // b < v.mass}
  have s (v : T) : ∃ a : T, a.val ≤ v.val ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), Inside a.val v.val δ := by
    obtain ⟨a,h,l,d,p,g⟩ := step v.property
    exact ⟨⟨a,h⟩,l,(eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds p)).mono (fun _ t ↦ g.smaller t)⟩
  choose f hf using s
  let v (k) := f^[k] ⟨w,m⟩
  have plus k : v (k+1) = f (v k) := iterate_succ_apply' ..
  have anti : Antitone (fun k ↦ (v k).val) :=
    antitone_nat_of_succ_le (fun k ↦ by simpa only [plus] using (hf (v k)).1)
  refine ⟨fun k ↦ (v k).val,fun k ↦ ⟨(v k).property,anti (Nat.zero_le k)⟩,?_⟩
  have all := eventually_all.mpr (fun i : Fin N ↦ (hf (v i)).2)
  filter_upwards [all] with δ h i j ij jn
  have le : (v j).val ≤ (f (v i)).val := by
    rw [← plus]; exact anti ij
  exact (h ⟨i,ij.trans_le jn⟩).of_le le

variable {I K : Finset ℕ} {b : ℕ → ℝ} {h U δ : ℝ} {P : Plan I} {pad : ℕ → Win}

/-- `G` has very small lags (offsets between times) on its masks. -/
def Petite (G : FanPlan K) (δ : ℝ) : Prop :=
  ∀ σ l x, x ∈ (G.fan σ l).mask →
    ∀ i ∈ σ, ∀ j ∈ σ, |x.lag i j| ≤ δ

structure Spring (P : Plan I) (b : ℕ → ℝ) (h U : ℝ) where
  pad : ℕ → Win
  firm : Firm P b h pad
  bound : ∀ i ∈ I, (pad i).Bounds U U

structure Nest (S : Spring P b h U) (K : Finset ℕ) where
  δ : ℝ
  pos : 0 < δ
  w : ℕ → ℕ → Win
  mass (k i : ℕ) (hi : i ∈ I) : b i < (w k i).mass
  le (k i : ℕ) (hi : i ∈ I) : w k i ≤ S.pad i
  step {k j : ℕ} (lt : k < j) (small : j ≤ K.card+1)
    (i : ℕ) (hi : i ∈ I) : Inside (w j i) (w k i) δ

theorem spring (f : Firm P b h pad) :
    ∃ U, 0 < U ∧ Nonempty (Spring P b h U) := by
  have t : ∀ᶠ U in atTop, ∀ i ∈ I, (pad i).Bounds U U :=
    (eventually_all_finset ..).mpr fun i _ ↦ (pad i).eventually_bounds
  obtain ⟨U,pos,r⟩ := ((eventually_gt_atTop _).and t).exists
  exact ⟨U,pos,⟨pad,f,r⟩⟩

theorem Spring.nest (S : Spring P b h U) (K : Finset ℕ) :
    Nonempty (Nest S K) := by
  choose v hv using fun i hi ↦ stairs (S.firm.mass i hi) (K.card+1)
  let w k i := if hi : i ∈ I then v i hi k else (0 : Win)
  have t := eventually_all.mpr (fun i : I ↦ (hv i i.property).2)
  obtain ⟨δ,g,pos⟩ := (t.and self_mem_nhdsWithin).exists
  exact ⟨⟨δ,pos,w,
    fun k i hi ↦ by simpa [w,hi] using ((hv i hi).1 k).1,
    fun k i hi ↦ by simpa [w,hi] using ((hv i hi).1 k).2,
    fun {k j} lt sm i hi ↦ by
      simpa [w,hi] using g ⟨i,hi⟩ k j lt sm⟩⟩

/-- A mesh of transfers from the pad to a petite test. -/
structure Trip (S : Spring P b h U) (G : FanPlan K) extends Nest S K where
  disj : Disjoint I K
  petite : Petite G δ
  H : ℝ
  high (τ : Finset ℕ) (many : 1 < τ.card) (l) (x : Box)
    (hx : x ∈ (G.fan τ l).mask) : ∀ i ∈ τ, x.a i ≤ H
  d : ℕ → ℝ
  tends : Tendsto d atTop atTop
  fine (n : ℕ) : |d n - d (n+1)| ≤ δ
  fits (n : ℕ) : Fee U δ δ H (d n)
  echo : ∀ i ∈ I, ∀ j ∈ K, ((w 1 i).slide (d 0)).Echo h (b j)

variable {S : Spring P b h U} {G : FanPlan K}

theorem eventually_play {α : Type*} {l : Filter α} {p : ∀ σ, Play I σ → α → Prop}
    (ev : ∀ σ a, ∀ᶠ x in l, p σ a x) :
    ∀ᶠ x in l, ∀ σ a, p σ a x := by
  have v : ∀ᶠ x in l, ∀ σ ∈ I.powerset, ∀ a, p σ a x :=
    (eventually_all_finset ..).mpr fun σ _ ↦ eventually_all.mpr (ev σ)
  filter_upwards [v] with x g σ a
  exact g σ (mem_powerset.mpr a.sub) a

theorem board_bound (G : FanPlan K) :
    ∃ R : ℝ, 0 < R ∧ ∀ σ l, (G.fan σ l).Bounds R R :=
  ((eventually_gt_atTop _).and
    (eventually_play fun σ l ↦ (G.fan σ l).eventually_bounds)).exists

theorem Nest.short (n : Nest S K) (k i) (hi : i ∈ I) :
    (n.w k i).Short h :=
  Win.Short.of_le (n.le k i hi) (S.firm.small i hi)

theorem Nest.trip (n : Nest S K) (width : ∀ i, 0 < b i) (disj : Disjoint I K)
    (pet : Petite G n.δ) : Nonempty (Trip S G) := by
  obtain ⟨L,p,r⟩ := board_bound G
  let H := Real.exp L * L
  have ec : ∀ᶠ d in atTop, ∀ i ∈ I, ∀ j ∈ K, ((n.w 1 i).slide d).Echo h (b j) :=
    (eventually_all_finset ..).mpr fun i hi ↦ (eventually_all_finset ..).mpr
      fun j _ ↦ Win.echo_slide (n.short 1 i hi) ((width i).trans (n.mass 1 i hi)) _
  obtain ⟨M,m⟩ := eventually_atTop.mp ((fee U n.pos n.δ H).and ec)
  let d (i : ℕ) := M + i*n.δ
  have le i : M ≤ d i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) n.pos.le)
  refine ⟨⟨n,disj,pet,H,?_,d,?_,?_,fun i ↦ (m _ (le i)).1,(m _ (le 0)).2⟩⟩
  · intro τ many l x hx i hi
    exact ((r τ l).box p.le (by rwa [G.face l]) hx).high i ((G.face l).ge hi)
  · exact tendsto_atTop_add_const_left _ M
      (tendsto_natCast_atTop_atTop.atTop_mul_const n.pos)
  · intro i
    unfold d
    push_cast
    rw [abs_le]
    constructor <;> linarith [n.pos]

namespace Trip

variable (T : Trip S G) (n : ℕ) (j : Fin 2) {σ τ s : Finset ℕ}

/-- Attaching fans at time n; j=1 uses a smaller family for comparison. -/
def rack (l : Play K σ) : Rack σ :=
  (bed G l).add (T.w (σ.card+j)) (T.d n)

include T in
theorem away (l : Play K σ) : Disjoint σ I := T.disj.symm.mono_left l.sub

theorem arm (l : Play K σ) (i) (hi : i ∈ I) :
    (T.rack n j l).win i = (T.w (σ.card+j) i).slide (T.d n) :=
  Bed.outside _ _ _ (disjoint_right.mp (T.away l) hi)

theorem nested (l : Play K σ) (m : Play K τ) (lt : σ ⊂ τ) (hs : s ⊆ I) :
    (T.rack n j m).fan s ≤ (T.rack n j l).fan s := by
  have disj := (T.away m).mono_right hs
  have many := card_lt_card lt
  refine ⟨union_subset_union lt.1 Subset.rfl, fun x hx ↦ ?_⟩
  have g : x ∈ (G.fan τ m).mask := (Bed.mask _ _ _ disj x).mp hx |>.1
  have r := lt.1 (bed G l).root
  have lag := T.petite τ m x g _ (bed G m).root _ r
  refine reroot _ _ x disj lt.1 ?_ ?_ (T.fits n) lag
    (T.high τ (by have := l.1.card_pos; omega) m x g _ r) ?_
    ((G.anti l m lt.1).2 g) hx
  · intro i hi
    exact T.step (by omega) (by have := card_le_card m.sub; omega) i (hs hi)
  · exact fun i hi t p ↦
      (S.bound i (hs hi)).range t (p.trans_le (T.le _ i (hs hi) _))
  · simpa using lag

def bridge : Bridge P G.plan where
  disj := T.disj
  row _ l := (T.rack n j l).cube I
  nest l m lt _ hs := Fan.area_mono (T.nested n j l m lt hs)
  land l _ p := Bed.land _ _ _ S.firm (T.away l) (T.le _) p
  base _ _ := Bed.corner _ _ _
  bound _ _ _ _ := Fan.area_le_full.mpr Subset.rfl

theorem short_arm (l : Play K σ) (i) (hi : i ∈ I) :
    ((T.rack n j l).win i).Short h := by
  rw [T.arm n j l i hi]
  exact (T.short _ i hi).slide _

theorem mass_arm (l : Play K σ) (i) (hi : i ∈ I) :
    b i < ((T.rack n j l).win i).mass := by
  rw [T.arm n j l i hi,Win.mass_slide]
  exact T.mass _ i hi

variable {X : Sys R Area}

theorem active (p : X.Palm b h) : (T.bridge n j).Active X :=
  fun _ l ↦ p.rack _ (T.away l) (fun i hi ↦
    ⟨_,le_rfl,T.short_arm n j l i hi,T.mass_arm n j l i hi⟩)


theorem spies (p : X.Palm b h) (ne : K.Nonempty) :
    (T.bridge 0 0).Spies X := by
  intro i hi
  obtain ⟨k,hk⟩ := ne
  have l := play_one hk
  have e : ((T.rack 0 0 l).win i).Echo h (b k) := by
    rw [T.arm 0 0 l i hi]
    simpa using T.echo i hi k hk
  have n : i ≠ k := by rintro rfl; exact disjoint_left.mp T.disj hi hk
  exact ⟨k,hk,(T.bridge 0 0).land l _ (play_one hi),
    injective_echo p _ n e le_rfl (S.firm.one i (play_one hi)) _⟩

theorem thinner (m : ℕ) (g : |T.d n - T.d m| ≤ T.δ) (l : Play K σ) (hs : s ⊆ I) :
    (T.rack n 1 l).fan s ≤ (T.rack m 0 l).fan s := by
  apply Fan.mk_le Subset.rfl
  intro i hi
  rcases mem_union.mp (mem_of_mem_erase hi) with h|h
  · unfold rack
    rw [Bed.inside _ _ _ h,Bed.inside _ _ _ h]
  · rw [T.arm n 1 l i (hs h), T.arm m 0 l i (hs h)]
    exact (T.step (by simp) (by simpa using card_le_card l.sub) i (hs h)).slide g

variable {e : ℤ}

def send (p : X.Palm b h) (lo : e < I.card) :=
  (T.bridge n j).transfer (T.active n j p) lo

theorem same (p : X.Palm b h) (lo : e < I.card) :
    T.send 0 0 p lo = T.send n 0 p lo := by
  have step (m k : ℕ) (g : |T.d m - T.d k| ≤ T.δ) :
      T.send k 0 p lo = T.send m 1 p lo :=
    Bridge.agree _ _ (fun _ l _ hs ↦ Fan.area_mono (T.thinner _ _ g l hs)) _ _ _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih,step n n (by simpa using T.pos.le),step n _ (T.fine n)]

end Trip
end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
