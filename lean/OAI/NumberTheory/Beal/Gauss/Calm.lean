module

public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.Beal.Gauss.Zoom

/-! Calm comparison consequences for integral trials. -/

set_option autoImplicit false
public section

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K A : Type} [Field K] [NumberField K] [Field A] {i : K →+* A}
variable {S : System i}

namespace System.Valid

variable {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
variable (h : S.Valid)
include h

theorem dominated (T : Trial A ν X) (w : ν → ℝ) {v t} (ht : 0 < t) (s : S.Ω v t) :
    T.price S.arena (S.lab s) w ≤ S.coldPrice T w :=
  sub_nonneg.mp (h.nonneg T w ht s)

theorem mean_tendsto {D : Type*} {l : Filter D}
    (T : Trial A ν X) (v : FinPlace K) (w : D → ν → ℝ)
    {t : D → ℝ} (ht : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun d => S.mean v (t d) (S.loss T (w d))) l (𝓝 0) := by
  obtain ⟨c,hc⟩ := h.bound T v
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hub := ht.mul_const c
  rw [zero_mul] at hub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
  · filter_upwards [hpos] with d hd
    exact (S.mean v _).nonneg (h.bdd T _ _ hd) (h.nonneg T _ hd)
  · exact hpos.mono fun d hd => hc _ _ hd

end System.Valid

namespace Zoom

variable (Q : Zoom S)

theorem loss_cold (h : S.Valid) (v : FinPlace K)
    {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (T : ∀ n, Trial A (ν n) (X n)) (w : ∀ n, ν n → ℝ) :
    Tendsto (fun j => S.loss (T (Q.b j)) (w (Q.b j)) (Q.cold v j)) Q.U (𝓝 0) :=
  Q.calm_cold (v := v) (fun n _ => S.loss (T n) (w n))
    (fun _ _ _ ht => h.bdd _ _ _ ht) (fun _ _ _ ht => h.nonneg _ _ ht)
    (fun n _ => h.mean_tendsto _ _ (fun _ => w n) tendsto_id)

theorem loss_thermal (h : S.Valid)
    {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (z : Q.Z v κ)
    (T : Trial A ν X) (w : ℕ → ν → ℝ) :
    Tendsto (fun j => S.loss T (w (Q.b j)) (Q.pr z j)) Q.U (𝓝 0) := by
  have hp (n : ℕ) (hn : 0 < n) : 0 < κ / n := by positivity
  apply Q.calm z (fun n => S.loss T (w n))
    (fun n hn => h.bdd T _ _ (hp n hn)) (fun n hn => h.nonneg T _ (hp n hn))
  apply h.mean_tendsto
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,
    (eventually_gt_atTop 0).mono hp⟩

end Zoom
end OAI.NumberTheory.Beal.Gauss
