module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge.Persist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Flat

/-!
Gauge on the actual localization of a tower, iso on the image of
a stagewise injection, and depth filtration from stagewise complete
depth filtrations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Gauge Filter

variable {R : Type} [Ring R] {p : ℕ}

namespace Gauge

variable {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {A : Gauge R p X} {B : Gauge R p Y}

lemma IsoBall.shut_range {f : X →ₗ[R] Y} (h : A.IsoBall B f)
    (ha : A.Complete) (sb : B.Sep) : B.Shut (LinearMap.range f) := by
  intro y hy
  have hh (n : ℕ) : ∃ x, f x - y ∈ B.ball n := by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := hy n
    exact ⟨x,by rw [← neg_sub]; exact Submodule.neg_mem _ hx⟩
  choose u hu using hh
  exact h.mem_range_of_to ha sb u y fun k => (eventually_ge_atTop k.toNat).mono fun n hn =>
    B.ball_mono (by omega) (hu n)

/-- For completeness it's enough to use sequences in the lattice. -/
lemma complete_of_unit
    (h : ∀ (u : ℕ → X), (∀ n, u n ∈ A.unit) → A.Cauchy u → ∃ x, A.To u x) :
    A.Complete := by
  intro u hu
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hu 0)
  let v m := u (max n m) - u n
  have vin m : v m ∈ A.unit := by
    rw [← ball_zero]
    exact chain_ball hn _ (le_max_left _ _)
  have vc : A.Cauchy v := fun k => ((eventually_ge_atTop n).and (hu k)).mono
    fun m ⟨mn,hm⟩ => by
      unfold v
      rwa [max_eq_right mn, max_eq_right (show n ≤ m+1 by omega), sub_sub_sub_cancel_right]
  obtain ⟨x,hx⟩ := h v vin vc
  refine ⟨u n + x,fun k => ((eventually_ge_atTop n).and (hx k)).mono fun m ⟨mn,hm⟩ => ?_⟩
  unfold v at hm
  rwa [max_eq_right mn, sub_sub] at hm

end Gauge
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower

open FIN Function Gauge Filter

variable {R : Type} [Ring R] {p : ℕ} {S T : Tower R}

def gauge (T : Tower R) (p : ℕ) : Gauge R p (T.L p) where
  inv := T.lim.inverts_loc p
  unit := LinearMap.range (T.lim.inc p)
  cover x := by
    obtain ⟨n,y,e⟩ := (T.lim.localizes p).surj x
    exact ⟨n,y,e.symm⟩

namespace Budget

variable (h : T.Budget p)
include h

lemma inc_ball (x : T.lim) (n : ℕ) :
    T.lim.inc p x ∈ (T.gauge p).ball n ↔ T.π n x = 0 := by
  rw [mem_ball,h.π_eq_zero_iff]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,h.inc_injective (by rw [map_nsmul,hy,← (T.gauge p).scale_nat,scale_right])⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,by rw [map_nsmul,← (T.gauge p).scale_nat,scale_left]⟩

lemma frac_unit (x : T.lim) (n : ℕ) :
    T.lim.frac p n x ∈ (T.gauge p).unit ↔ T.π n x = 0 := by
  rw [← h.inc_ball,← T.lim.smul_frac p n x, ← (T.gauge p).scale_nat,
    scale_mem_ball_iff,sub_self,ball_zero]

lemma gauge_sep : (T.gauge p).Sep := by
  intro x hx
  obtain ⟨y,rfl⟩ : x ∈ (T.gauge p).unit := by rw [← ball_zero]; exact hx 0
  have hy : y = 0 := T.ext (by intro n; rw [map_zero,← h.inc_ball]; exact hx _)
  rw [hy,map_zero]

lemma gauge_complete : (T.gauge p).Complete := by
  apply complete_of_unit
  intro u hu uc
  choose y hy using hu
  have stabilize (k : ℕ) : ∃ x, ∀ᶠ m in atTop, T.π k (y m) = x := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (uc k)
    refine ⟨T.π k (y n), (eventually_ge_atTop n).mono fun m hm => ?_⟩
    rw [← sub_eq_zero, ← map_sub, ← h.inc_ball, map_sub, hy, hy]
    exact chain_ball hn m hm
  choose x hx using stabilize
  have down {m n} (le : m ≤ n) : T.down le (x n) = x m := by
    obtain ⟨_,a,b⟩ := ((hx m).and (hx n)).exists
    rw [← b,down_π,a]
  refine ⟨T.lim.inc p (T.thread x @down),fun k => (hx k.toNat).mono fun m hm =>
    (T.gauge p).ball_mono (show k ≤ k.toNat by omega) ?_⟩
  rw [← hy m,← map_sub,h.inc_ball,map_sub,π_thread,hm,sub_self]

end Budget


namespace Hom

variable (f : S ⟶t T)

lemma gain_L (p : ℕ) : (S.gauge p).Gain (T.gauge p) 0 (f.L p) := by
  rintro _ ⟨x,rfl⟩
  rw [L_inc,ball_zero]
  exact ⟨_,rfl⟩

variable (hs : S.Budget p) (ht : T.Budget p) (hf : ∀ n, Injective (f.f n))
include hs ht hf

lemma iso_L : (S.gauge p).IsoBall (T.gauge p) (f.L p) := by
  intro x
  obtain ⟨n,y,rfl⟩ := S.lim.exists_frac x
  rw [L_frac,ht.frac_unit,hs.frac_unit,π_lim]
  exact ⟨(injective_iff_map_eq_zero _).mp (hf n) _, fun h => by rw [h,map_zero]⟩

lemma shut_L : (T.gauge p).Shut (LinearMap.range (f.L p)) :=
  (f.iso_L hs ht hf).shut_range hs.gauge_complete ht.gauge_sep

lemma inc_image_L (x : T.lim) :
    T.lim.inc p x ∈ LinearMap.range (f.L p) ↔
    ∀ n, T.π n x ∈ LinearMap.range (f.f n) := by
  rw [← f.mem_range_lim hf]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (f.iso_L hs ht hf y).mp ⟨_,hy.symm⟩
    rw [L_inc] at hy
    exact ⟨_,ht.inc_injective hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,L_inc ..⟩


lemma frac_image_L (j) (x : T.lim) :
    T.lim.frac p j x ∈ LinearMap.range (f.L p) ↔
    ∀ n, T.π n x ∈ LinearMap.range (f.f n) := by
  constructor
  · intro h
    rw [← f.inc_image_L hs ht hf, ← T.lim.smul_frac p j x]
    exact (LinearMap.range _).toAddSubmonoid.nsmul_mem h _
  · intro h
    obtain ⟨y,rfl⟩ := (f.mem_range_lim hf _).mpr h
    exact ⟨_,L_frac ..⟩

end Hom

variable {U : ℕ → Tower R} (f : ∀ i, U i ⟶t T)

/-- Transfer depth completeness degreewise through a tower. -/
lemma depth_L (ht : T.Budget p) (hu : ∀ i, (U i).Budget p)
    (inj : ∀ i n, Injective ((f i).f n))
    (anti : ∀ n, Antitone (fun i => LinearMap.range ((f i).f n)))
    (sep : ∀ n x, (∀ i, x ∈ LinearMap.range ((f i).f n)) → x = 0)
    (glue : ∀ n (y : ℕ → T.X n),
      (∀ i, y (i+1) - y i ∈ LinearMap.range ((f i).f n)) →
      ∃ x, ∀ i, x - y i ∈ LinearMap.range ((f i).f n)) :
    (T.gauge p).Depth (fun i => LinearMap.range ((f i).L p)) where
  shut i := (f i).shut_L (hu i) ht (inj i)
  anti {i j} le x hx := by
    obtain ⟨k,y,rfl⟩ := T.lim.exists_frac x
    exact ((f i).frac_image_L (hu i) ht (inj i) _ _).mpr fun n =>
      anti n le (((f j).frac_image_L (hu j) ht (inj j) _ _).mp hx n)
  sep x hx := by
    obtain ⟨k,y,rfl⟩ := T.lim.exists_frac x
    have : y = 0 := T.ext (fun n => by
      rw [map_zero]
      exact sep n _ fun i => ((f i).frac_image_L (hu i) ht (inj i) _ _).mp (hx i) n)
    rw [this,map_zero]
  glue y hy hc := by
    choose z hz using hy
    have hd (n i) : T.π n (z (i+1)) - T.π n (z i) ∈ LinearMap.range ((f i).f n) := by
      rw [← map_sub]
      apply ((f i).inc_image_L (hu i) ht (inj i) _).mp _ n
      rw [map_sub,hz,hz]
      exact hc i
    choose x hx using fun n => glue n (fun i => T.π n (z i)) (hd n)
    have down {m n} (le : m ≤ n) : T.down le (x n) = x m := by
      rw [← sub_eq_zero]
      apply sep
      intro i
      have h : T.down le (x n) - T.π m (z i) ∈ LinearMap.range ((f i).f m) := by
        obtain ⟨v,hv⟩ := hx n i
        exact ⟨(U i).down le v,by rw [← (f i).down_f le v,hv,map_sub,down_π]⟩
      simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ h (hx m i)
    exact ⟨_,⟨T.thread x @down,rfl⟩,fun i => by
      rw [← hz,← map_sub]
      apply ((f i).inc_image_L (hu i) ht (inj i) _).mpr
      intro n
      rw [map_sub,π_thread]
      exact hx n i⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower
