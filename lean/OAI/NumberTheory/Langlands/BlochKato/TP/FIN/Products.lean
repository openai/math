module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Fork
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Filter.Finite

/-!
Tail gauge for simultaneous engine on edges/vertices by finite products.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Gauge Filter

variable {R : Type} [Ring R] {p : ℕ} {ι : Type} [Finite ι]

namespace Gauge

variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  (A : ∀ i, Gauge R p (X i))

def pi : Gauge R p (∀ i, X i) where
  inv := by
    constructor
    · intro x y h
      exact funext fun i => (A i).inv.1 (congrFun h i)
    · intro x
      choose y hy using fun i => (A i).inv.2 (x i)
      exact ⟨y,funext hy⟩
  unit := Submodule.pi Set.univ (fun i => (A i).unit)
  cover x := by
    have h (i) : ∀ᶠ n : ℕ in atTop, p^n • x i ∈ (A i).unit := by
      obtain ⟨n,hn⟩ := (A i).cover (x i)
      refine (eventually_ge_atTop n).mono fun m hm => ?_
      rw [← Nat.sub_add_cancel hm,pow_add,mul_smul]
      exact (A i).unit.toAddSubmonoid.nsmul_mem hn _
    obtain ⟨n,hn⟩ := (eventually_all.mpr h).exists
    exact ⟨n,fun i _ => hn i⟩

lemma pi_unit (x) : x ∈ (pi A).unit ↔ ∀ i, x i ∈ (A i).unit :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩


lemma pi_ball (x k) : x ∈ (pi A).ball k ↔ ∀ i, x i ∈ (A i).ball k := by
  have scale i : (pi A).scale (-k) x i = (A i).scale (-k) (x i) :=
    (pi A).map_scale (A i) _ (LinearMap.proj i) x
  simp only [mem_ball,pi_unit,scale]

lemma Complete.pi (h : ∀ i, (A i).Complete) : (Gauge.pi A).Complete := by
  intro u hu
  have hc i : (A i).Cauchy (fun n => u n i) := fun k =>
    (hu k).mono fun _ hx => (pi_ball A _ _).mp hx i
  choose x hx using fun i => h i _ (hc i)
  exact ⟨x,fun k => (eventually_all.mpr fun i => hx i k).mono fun _ => (pi_ball A _ _).mpr⟩

lemma Shut.pi {N : ∀ i, Submodule R (X i)}
    (h : ∀ i, (A i).Shut (N i)) :
    (Gauge.pi A).Shut (Submodule.pi Set.univ N) := by
  intro x hx i _
  apply h i
  intro k
  obtain ⟨y,hy,e⟩ := hx k
  exact ⟨_,hy i trivial,(pi_ball A _ _).mp e i⟩

lemma Depth.pi {D : ∀ i, ℕ → Submodule R (X i)}
    (h : ∀ i, (A i).Depth (D i)) :
    (Gauge.pi A).Depth (fun n => Submodule.pi Set.univ (fun i => D i n)) where
  anti _ _ le _ hx i hi := (h i).anti le (hx i hi)
  sep _ hx := funext fun i => (h i).sep _ fun n => hx n i trivial
  shut n := Shut.pi A fun i => (h i).shut n
  glue y hy hc := by
    choose x hx hh using fun i => (h i).glue (fun n => y n i)
      (fun n => (pi_unit A _).mp (hy n) i) (fun n => hc n i trivial)
    exact ⟨x,(pi_unit A _).mpr hx,fun n i _ => hh i n⟩

end Gauge

namespace Tail

variable (X : ι → Tail R p)

def pi : Tail R p where
  space := Ob.pi fun i => (X i).space
  g := Gauge.pi fun i => (X i).g
  deep n := Submodule.pi Set.univ (fun i => (X i).deep n)
  z := LinearMap.piMap (fun i => (X i).z)

lemma pi_z (x : pi X) (i) : (pi X).z x i = (X i).z (x i) := rfl

lemma pi_z_pow (k : ℕ) (x : pi X) (i) : ((pi X).z ^ k) x i = ((X i).z ^ k) (x i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,pi_z,ih]

lemma pi_unit (x) : x ∈ (pi X).g.unit ↔ ∀ i, x i ∈ (X i).g.unit :=
  Gauge.pi_unit _ x

lemma pi_deep (n x) : x ∈ (pi X).deep n ↔ ∀ i, x i ∈ (X i).deep n :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

lemma pi_range_z_pow (k : ℕ) (x) :
    x ∈ LinearMap.range ((pi X).z ^ k) ↔ ∀ i, x i ∈ LinearMap.range ((X i).z ^ k) := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨_,(pi_z_pow X k y i).symm⟩
  · intro h
    choose y hy using h
    exact ⟨y,funext fun i => (pi_z_pow X k y i).trans (hy i)⟩

lemma Well.pi (h : ∀ i, (X i).Well) : (Tail.pi X).Well where
  toDepth := Depth.pi _ fun i => (h i).toDepth
  full := eq_top_iff.mpr fun x _ => (pi_deep X _ _).mpr fun i => by rw [(h i).full]; trivial

lemma depthZ_pi (h : ∀ i, (X i).g.DepthZ (X i).deep (X i).z) :
    (pi X).g.DepthZ (pi X).deep (pi X).z where
  toDepth := Depth.pi _ fun i => (h i).toDepth
  iso x := by
    rw [pi_unit,pi_unit]
    exact forall_congr' fun i => (h i).iso (x i)
  complete := Complete.pi _ fun i => (h i).complete
  pow_deep n := by
    have hh i : ∀ᶠ k : ℕ in atTop, ∀ x, ((X i).z ^ k) x ∈ (X i).deep n := by
      obtain ⟨j,hj⟩ := (h i).pow_deep n
      refine (eventually_ge_atTop j).mono fun k hk x => ?_
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add,Module.End.mul_apply]
      exact hj _
    obtain ⟨k,hk⟩ := (eventually_all.mpr hh).exists
    exact ⟨k,fun x => (pi_deep X _ _).mpr fun i => by rw [pi_z_pow]; exact hk i _⟩
  deep_pow k := by
    have hh i : ∀ᶠ n in atTop, (X i).deep n ≤ LinearMap.range ((X i).z ^ k) := by
      obtain ⟨j,hj⟩ := (h i).deep_pow k
      exact (eventually_ge_atTop j).mono fun n hn => ((h i).anti hn).trans hj
    obtain ⟨n,hn⟩ := (eventually_all.mpr hh).exists
    exact ⟨n,fun x hx =>
      (pi_range_z_pow X _ _).mpr fun i => hn i ((pi_deep X _ _).mp hx i)⟩

lemma pi_low (l) (x : pi X) (i) :
    low p (pi X).z l x i = low p (X i).z l (x i) :=
  low_comm p (LinearMap.proj i) (z := (pi X).z) (fun _ => rfl) l x

lemma pi_high (l) (x : pi X) (i) :
    high p (pi X).z l x i = high p (X i).z l (x i) :=
  high_comm p (LinearMap.proj i) (z := (pi X).z) (fun _ => rfl) l x

/-- Period convergence test by divisibility of consecutive differences. -/
lemma cauchy_pi (u : ℕ → pi X)
    (hz : ∀ i, (X i).g.IsoBall (X i).g (X i).z)
    (h : ∀ i (k : ℤ), ∀ᶠ n in atTop,
      u (n+1) i - u n i ∈ LinearMap.range ((X i).z ^ n) ∧
      u (n+1) i - u n i ∈ (X i).g.ball (k-n)) :
    (pi X).weight.Cauchy u := by
  intro k
  refine (eventually_all.mpr fun i => h i k).mono fun n hn => ?_
  obtain ⟨y,hy⟩ := (pi_range_z_pow X n (u (n+1) - u n)).mpr fun i => (hn i).1
  have yb : y ∈ (pi X).g.ball (k-n) := by
    apply (pi_ball _ _ _).mpr
    intro i
    rw [← ((hz i).pow n).ball, ← pi_z_pow X, hy]
    exact (hn i).2
  rw [← hy]
  have yb' : y ∈ (pi X).weight.ball (k-n) := by
    have hh := ((iso_id _).gain.weight_right (pi X).z).ball yb
    rwa [zero_add] at hh
  simpa using ((z_gain _ _).pow_one n).ball yb'

end Tail

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
