module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge.Factors

/-!
Submodule constraints containing the image of a low product persist on disks:
density actually gives surjectivity modulo each such constraint, and
closedness on ordinary tails gives reflection of the constraints.
Also a depth filtration API (natural indices here can be cofinal only).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

namespace Gauge

open Filter

variable {R : Type} [Ring R] {p : ℕ}
  {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  (A : Gauge R p X)

/-- Closure on the completed gauge. -/
def adhere (N : Submodule R X) : Submodule R A.Hat where
  carrier := {x | ∀ k, ∃ y ∈ N, x - A.inc y ∈ A.hat.ball k}
  zero_mem' k := ⟨0,N.zero_mem,by simp⟩
  add_mem' hx hy k := by
    obtain ⟨x,hx,ex⟩ := hx k
    obtain ⟨y,hy,ey⟩ := hy k
    exact ⟨_,N.add_mem hx hy,by rw [map_add,add_sub_add_comm]; exact Submodule.add_mem _ ex ey⟩
  smul_mem' c _ hx k := by
    obtain ⟨x,hx,ex⟩ := hx k
    exact ⟨_,N.smul_mem c hx,by rw [map_smul,← smul_sub]; exact Submodule.smul_mem _ _ ex⟩

/-- Closedness on the given gauge. -/
def Shut (N : Submodule R X) : Prop :=
  ∀ x, (∀ k, ∃ y ∈ N, x-y ∈ A.ball k) → x ∈ N


variable {N : Submodule R X}

lemma inc_adhere {x} (hx : x ∈ N) : A.inc x ∈ A.adhere N :=
  fun _ => ⟨_,hx,by simp⟩

lemma adhere_of_to {u x} (h : A.hat.To (A.inc ∘ u) x)
    (hu : ∀ᶠ n in atTop, u n ∈ N) : x ∈ A.adhere N := by
  intro k
  obtain ⟨_,hx,h⟩ := (hu.and (h k)).exists
  exact ⟨_,hx,by simpa using Submodule.neg_mem _ h⟩

lemma adhere_mono : Monotone A.adhere := by
  intro N M h x hx k
  obtain ⟨_,hy,e⟩ := hx k
  exact ⟨_,h hy,e⟩

variable {A} {B : Gauge R p Y} {M : Submodule R Y}

lemma Shut.inc (h : A.Shut N) {x} : A.inc x ∈ A.adhere N ↔ x ∈ N := by
  refine ⟨fun hx => h _ (fun k => ?_), A.inc_adhere⟩
  obtain ⟨y,hy,e⟩ := hx k
  exact ⟨y,hy,by rwa [← A.iso_inc.ball,map_sub]⟩

lemma adhere_map {F : A.Hat →ₗ[R] B.Hat} (h : A.hat.Bound B.hat F)
    (hF : ∀ x ∈ N, ∃ y ∈ M, F (A.inc x) = B.inc y)
    {x} (hx : x ∈ A.adhere N) : F x ∈ B.adhere M := by
  obtain ⟨j,h⟩ := h
  intro k
  obtain ⟨u,hu,e⟩ := hx (k-j)
  obtain ⟨v,hv,ee⟩ := hF u hu

  refine ⟨_,hv,?_⟩
  rw [← ee,← map_sub]
  exact B.hat.ball_mono (by omega) (h.ball e)

lemma Bound.adhere {f : X →ₗ[R] Y} (h : A.Bound B f)
    (hf : ∀ x ∈ N, f x ∈ M) {x} (hx : x ∈ A.adhere N) :
    A.map B f x ∈ B.adhere M :=
  adhere_map h.map (fun u hu => ⟨_,hf u hu,map_inc h u⟩) hx

variable {z : Module.End R X} {l : List ℕ}

lemma persist_ball (hz : A.IsoBall A z) (hl : ∀ x, low p z l x ∈ N)
    {x k} (hx : x ∈ (A.weight z).ball (k+l.length)) :
    ∃ y ∈ N, x - y ∈ A.ball k := by
  obtain ⟨_,hy,v,_,rfl⟩ := mod_low hz l hx
  rw [add_sub_cancel_right] at hy
  exact ⟨_,hl v,by rwa [add_sub_cancel_right]⟩

lemma Shut.weight (h : A.Shut N) (hz : A.IsoBall A z)
    (hl : ∀ x, low p z l x ∈ N) : (A.weight z).Shut N := by
  intro x hx
  apply h
  intro k
  obtain ⟨y,hy,e⟩ := hx (k+l.length)
  obtain ⟨_,hv,ev⟩ := persist_ball hz hl e
  exact ⟨_,N.add_mem hy hv,by rwa [← sub_sub]⟩

lemma low_adhere (hl : ∀ x, low p z l x ∈ N) (w : A.Disk z) :
    low p (A.turn z) l w ∈ (A.weight z).adhere N := by
  intro k

  obtain ⟨x,hx⟩ := (A.weight z).approx w k
  refine ⟨_,hl x,?_⟩
  rw [inc_low,← map_sub]
  exact (A.weight z).hat.ball_mono (by omega)
    ((low_gain (A.turn_gain z) l).ball hx)

lemma low_lift (hz : A.IsoBall A z) (ha : A.Complete) (hl : ∀ x, low p z l x ∈ N)
    {x : A.Disk z} {k} (hx : x ∈ (A.weight z).hat.ball (k+l.length)) :
    ∃ y ∈ A.ball k, x - (A.weight z).inc y ∈ (A.weight z).adhere N := by
  obtain ⟨_,hy,w,rfl⟩ := low_in_disk hz ha l hx
  rw [add_sub_cancel_right] at hy
  exact ⟨_,hy,by rw [add_sub_cancel_left]; exact low_adhere hl w⟩

/-- Depth filtration is separated and closed at each depth. Integral
points glue for coherent approximations in depth. -/
structure Depth (A : Gauge R p X) (F : ℕ → Submodule R X) : Prop where
  anti : Antitone F
  sep (x) : (∀ n, x ∈ F n) → x = 0
  shut (n) : A.Shut (F n)
  glue (y : ℕ → X) (hy : ∀ n, y n ∈ A.unit)
    (hc : ∀ n, y (n+1) - y n ∈ F n) :
    ∃ x ∈ A.unit, ∀ n, x - y n ∈ F n

structure DepthZ (A : Gauge R p X) (F : ℕ → Submodule R X)
    (z : Module.End R X) : Prop extends Depth A F where

  iso : A.IsoBall A z
  complete : A.Complete
  pow_deep (n) : ∃ k : ℕ, ∀ x, (z^k) x ∈ F n
  deep_pow (k : ℕ) : ∃ n, F n ≤ LinearMap.range (z^k)

namespace DepthZ
variable {F : ℕ → Submodule R X} (h : A.DepthZ F z)
include h

lemma low_deep (n) : ∃ l, ∀ x, low p z l x ∈ F n := by
  have e (k : ℕ) : low p z (List.replicate k 0) = z^k := by
    induction k with
    | zero => rw [List.replicate_zero,low_nil,pow_zero]
    | succ k ih =>
      rw [List.replicate_succ, low_cons,ih,mul_zero,zero_smul,sub_zero,pow_succ']
  obtain ⟨k,hk⟩ := h.pow_deep n
  exact ⟨_,fun x => by simpa only [← e k] using hk x⟩

lemma inc_deep (n) (x) :
    (A.weight z).inc x ∈ (A.weight z).adhere (F n) ↔ x ∈ F n := by
  obtain ⟨_,hl⟩ := h.low_deep n
  exact ((h.shut n).weight h.iso hl).inc

lemma inc_injective : Function.Injective (A.weight z).inc := by
  intro x y he
  apply sub_eq_zero.mp
  apply h.sep
  intro n
  rw [← h.inc_deep, map_sub,he,sub_self]
  exact Submodule.zero_mem _


lemma lift (x : A.Disk z) (n) :
    ∃ y, x - (A.weight z).inc y ∈ (A.weight z).adhere (F n) := by
  obtain ⟨l,hl⟩ := h.low_deep n
  obtain ⟨k,hk⟩ := (A.weight z).hat.some_ball x
  rw [← sub_add_cancel k (l.length:ℤ)] at hk
  obtain ⟨_,_,hy⟩ := low_lift h.iso h.complete hl hk
  exact ⟨_,hy⟩

lemma sep_disk (x : A.Disk z) (hx : ∀ n, x ∈ (A.weight z).adhere (F n)) :
    x = 0 := by
  apply disk_eq_zero h.iso
  intro k i
  obtain ⟨n,hn⟩ := h.deep_pow k
  obtain ⟨_,hy,e⟩ := hx n i
  obtain ⟨_,rfl⟩ := hn hy
  exact ⟨_,e⟩

/-- Integral lattice is closed in the disk topology. -/
lemma integral_disk {x : A.Disk z} (hx : x ∈ (A.weight z).adhere A.unit) :
    ∃ y ∈ A.unit, (A.weight z).inc y = x := by
  let B := A.weight z
  have approx (n) : ∃ y ∈ A.unit, x - B.inc y ∈ B.adhere (F n) := by
    obtain ⟨l,hl⟩ := h.low_deep n
    obtain ⟨_,hy,e⟩ := hx (0+l.length)
    obtain ⟨_,hv,ev⟩ := low_lift h.iso h.complete hl e
    rw [ball_zero] at hv
    exact ⟨_,A.unit.add_mem hy hv,by rw [map_add,← sub_sub]; exact ev⟩
  choose y hy ey using approx

  have yc (n) : y (n+1) - y n ∈ F n := by
    rw [← h.inc_deep, map_sub]
    simpa using Submodule.sub_mem _ (ey n)
      (B.adhere_mono (h.anti (Nat.le_succ n)) (ey (n+1)))
  obtain ⟨v,hv,ev⟩ := h.glue y hy yc
  refine ⟨_,hv,sub_eq_zero.mp (h.sep_disk _ (fun n => ?_))⟩
  have h := (h.inc_deep n _).mpr (ev n)
  rw [map_sub] at h
  simpa [B] using Submodule.sub_mem _ h (ey n)

end DepthZ
end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
