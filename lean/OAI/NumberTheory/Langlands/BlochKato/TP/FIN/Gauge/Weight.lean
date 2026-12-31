module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge.ClosureGauge

/-!
Reweight a gauge so that `z/p` has nonnegative gain.
Completing for the new gauge gives a disk. The disk only changes
the growth at infinity: its elements are still detected by all
finite truncations, under mild hypotheses given later.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

namespace Gauge

variable {R : Type} [Ring R] {p : ℕ}
  {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  (A : Gauge R p X) (z : Module.End R X)

lemma scale_indep (A B : Gauge R p X) (i) (x) : A.scale i x = B.scale i x :=
  A.map_scale B i .id x

def beta : Module.End R X := (A.scale (-1)).toLinearMap ∘ₗ z

lemma beta_apply (x) : A.beta z x = A.scale (-1) (z x) := rfl

lemma beta_pow (n : ℕ) (x) : ((A.beta z)^n) x = A.scale (-n) ((z^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, beta_apply, map_scale A A,
      ← scale_add, pow_succ', Module.End.mul_apply]
    rw [Nat.cast_succ, neg_add_rev]

/-- Lattice of finite sums of `(z/p)^k` times the original lattice. -/
def weight : Gauge R p X where
  unit := ⨆ k : ℕ, A.unit.map ((A.beta z)^k)
  inv := A.inv
  cover x := by
    obtain ⟨n,h⟩ := A.cover x
    exact ⟨n, (le_iSup (fun k : ℕ => A.unit.map ((A.beta z)^k)) 0) ⟨_, h, by simp⟩⟩

abbrev Disk := (A.weight z).Hat


@[elab_as_elim] lemma weight_induction {motive : X → Prop} {x} (hx : x ∈ (A.weight z).unit)
    (beta : ∀ (k : ℕ) x, x ∈ A.unit → motive (((A.beta z)^k) x))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  refine Submodule.iSup_induction (motive := motive) (fun k : ℕ => A.unit.map ((A.beta z)^k)) hx ?_ ?_ add
  · rintro k _ ⟨x,h,rfl⟩
    exact beta k x h
  · simpa using beta 0 _ A.unit.zero_mem

lemma beta_mem (k : ℕ) {x} (hx : x ∈ A.unit) :
    ((A.beta z)^k) x ∈ (A.weight z).unit :=
  (le_iSup (fun k : ℕ => A.unit.map ((A.beta z)^k)) k) ⟨_,hx,rfl⟩

lemma weight_le : A.unit ≤ (A.weight z).unit := by
  intro x hx
  simpa using A.beta_mem z 0 hx

lemma beta_weight {x} (hx : x ∈ (A.weight z).unit) :
    A.beta z x ∈ (A.weight z).unit := by
  refine A.weight_induction z hx ?_ ?_
  · intro k x hx
    rw [← Module.End.mul_apply, ← pow_succ']
    exact A.beta_mem z _ hx
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

lemma z_gain : (A.weight z).Gain (A.weight z) 1 z := by
  intro x hx
  rw [mem_ball, scale_indep _ A]
  exact A.beta_weight z hx

variable {A z} {B : Gauge R p Y} {f : X →ₗ[R] Y}

lemma Gain.weight_left {k}
    (h : ∀ (n : ℕ) x, x ∈ A.unit → f ((z^n) x) ∈ B.ball (k+n)) :
    (A.weight z).Gain B k f := by

  intro x hx
  refine A.weight_induction z hx ?_ ?_
  · intro n x hx
    rw [beta_pow, map_scale A B, scale_mem_ball_iff, sub_neg_eq_add]
    exact h n x hx
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

lemma Gain.weight_right {k} (h : A.Gain B k f) (w : Module.End R Y) :
    A.Gain (B.weight w) k f := by
  intro x hx
  rw [mem_ball, scale_indep _ B]
  exact B.weight_le w (h hx)

lemma Gain.weight {k} (h : A.Gain B k f) {w : Module.End R Y}
    (comm : ∀ x, f (z x) = w (f x)) :
    (A.weight z).Gain (B.weight w) k f := by
  apply weight_left
  intro n x hx
  induction n with
  | zero => simpa using h.weight_right w hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, comm]
    exact (B.weight w).ball_mono (by omega) ((B.z_gain w).ball ih)


lemma IsoBall.comp {w : Module.End R X} (h : A.IsoBall B f) (g : A.IsoBall A w) :
    A.IsoBall B (f ∘ₗ w) := fun _ => (h _).trans (g _)

lemma IsoBall.pow (h : A.IsoBall A z) (n : ℕ) : A.IsoBall A (z^n) := by
  induction n with
  | zero => rw [pow_zero]; exact A.iso_id
  | succ n ih => rw [pow_succ]; exact ih.comp h

lemma weight_split (hz : A.IsoBall A z) (n : ℕ)
    {x} (hx : x ∈ (A.weight z).unit) :
    ∃ y ∈ (A.weight z).unit, y ∈ A.ball (-n) ∧ ∃ u, x = y + (z^n) u := by
  refine A.weight_induction z hx ?_ ?_
  · intro k x hx
    by_cases h : k ≤ n
    · refine ⟨_, A.beta_mem z k hx, ?_, 0, by simp⟩
      rw [beta_pow, scale_mem_ball_iff]
      exact A.ball_mono (show _ ≤ (0:ℤ) by omega) (by rw [ball_zero, hz.pow]; exact hx)
    · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _,
        A.scale (-k) ((z^(k-n)) x), ?_⟩
      rw [beta_pow, zero_add, map_scale A A, ← Module.End.mul_apply, ←pow_add,
        show n+(k-n) = k by omega]
  · rintro _ _ ⟨x,hx,hx',u,rfl⟩ ⟨y,hy,hy',v,rfl⟩
    exact ⟨_, Submodule.add_mem _ hx hy, Submodule.add_mem _ hx' hy', u+v,
      by rw [map_add,add_add_add_comm]⟩


lemma weight_detect (hz : A.IsoBall A z) {x}
    (h : ∀ n : ℕ, ∃ u, x - (z^n) u ∈ (A.weight z).unit) :
    x ∈ (A.weight z).unit := by
  obtain ⟨n, hx⟩ := A.cover x
  rw [← A.scale_nat, scale_mem_unit_iff] at hx
  obtain ⟨u,hu⟩ := h n
  obtain ⟨y,hy,hy',v,hv⟩ := weight_split hz n hu
  have e : x-y = (z^n) (v+u) := by
    rw [sub_eq_iff_eq_add.mp hv, add_assoc, add_sub_cancel_left, map_add]
  have hw : A.scale n (v+u) ∈ A.unit := by
    rw [scale_mem_unit_iff, ← (hz.pow n).ball, ← e]
    exact Submodule.sub_mem _ hx hy'
  have ht := A.beta_mem z n hw
  rw [beta_pow, map_scale A A, scale_left, ← e] at ht
  simpa using Submodule.add_mem _ ht hy

lemma weight_ball_detect (hz : A.IsoBall A z) {k x}
    (h : ∀ n : ℕ, ∃ u, x - (z^n) u ∈ (A.weight z).ball k) :
    x ∈ (A.weight z).ball k := by
  rw [mem_ball]
  apply weight_detect hz
  intro n
  obtain ⟨u,hu⟩ := h n
  rw [mem_ball, map_sub, ← map_scale (A.weight z)] at hu
  exact ⟨_,hu⟩


lemma disk_eq_zero (hz : A.IsoBall A z) (x : A.Disk z)
    (h : ∀ (n : ℕ) k, ∃ u, x - (A.weight z).inc ((z^n) u) ∈ (A.weight z).hat.ball k) : x = 0 := by
  apply (A.weight z).hat_sep
  intro k
  obtain ⟨y,hy⟩ := (A.weight z).approx x k
  have h : (A.weight z).inc y ∈ (A.weight z).hat.ball k := by
    rw [(A.weight z).iso_inc.ball]
    apply weight_ball_detect hz
    intro n
    obtain ⟨u,hu⟩ := h n k
    refine ⟨u,?_⟩
    rw [← (A.weight z).iso_inc.ball, map_sub]
    simpa using Submodule.sub_mem _ hu hy
  simpa using Submodule.add_mem _ hy h

lemma Bound.weight_kill (hz : A.IsoBall A z) (hf : A.Bound B f)
    (n : ℕ) (h : ∀ x, f ((z^n) x) = 0) :
    (A.weight z).Bound B f := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨k+(-n), fun x hx => ?_⟩
  obtain ⟨_, _,hy',_,rfl⟩ := weight_split hz n hx
  rw [map_add,h,add_zero]
  exact hf.ball hy'


def Lifts (A : Gauge R p X) (B : Gauge R p Y) (f : X →ₗ[R] Y) : Prop :=
  ∀ ⦃y⦄, y ∈ B.unit → ∃ x ∈ A.unit, f x = y

lemma Lifts.ball (h : A.Lifts B f) {k y} (hy : y ∈ B.ball k) :
    ∃ x ∈ A.ball k, f x = y := by
  obtain ⟨x,hx,h⟩ := h ((B.mem_ball _).mp hy)
  refine ⟨A.scale k x, ?_,?_⟩
  · rwa [mem_ball, scale_left]
  · rw [map_scale A B,h,scale_right]
/-- If `f` extends to disk and lifts integral elements, then the
disk kernel is approximated by the ordinary kernel. -/
lemma approximate_ker_disk (A : Gauge R p X) (z : Module.End R X)
    (B : Gauge R p Y) (g : A.Disk z →ₗ[R] Y)
    (hg : (A.weight z).hat.Bound B g)
    (lift : A.Lifts B (g ∘ₗ (A.weight z).inc)) {x} (hx : g x = 0) (k) :
    ∃ y, g ((A.weight z).inc y) = 0 ∧ x - (A.weight z).inc y ∈ (A.weight z).hat.ball k := by
  obtain ⟨i,hg⟩ := hg
  obtain ⟨y,hy⟩ := (A.weight z).approx x (max k (k-i))
  have h := B.ball_mono (show k ≤ i + max k (k-i) by omega) (hg.ball hy)
  rw [map_sub,hx] at h
  obtain ⟨w,hw,e⟩ := lift.ball h
  refine ⟨y+w, ?_,?_⟩
  · rw [LinearMap.comp_apply] at e
    rw [map_add,map_add,e]
    simp
  · rw [map_add, ← sub_sub]
    refine Submodule.sub_mem _ ((A.weight z).hat.ball_mono (le_max_left _ _) hy) ?_
    rw [(A.weight z).iso_inc.ball,mem_ball,scale_indep _ A]
    exact A.weight_le z hw

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
