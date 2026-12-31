module
import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge.Persist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob

/-!
# Two local equations in FIN

We start at **fixed** tail depth D.
X = caps at vertices.
Y = caps at edges.
C = caps on the designated critical edges. We solve t−r equations on C first.
"Detector": a valid edge vanishing on C is zero (depth-effective).
Valid means period obstruction vanishes modulo underlying vertex primitives,
plus edge tests.

Away from p the equations can be solved integrally by Neumann.
Here interfaces for both near and away.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Gauge Function Filter

structure Tail (R : Type) [Ring R] (p : ℕ) where
  space : Ob R
  g : Gauge R p space
  deep : ℕ → Submodule R space
  /-- Phase Teich operator at p. Can be zero away. -/
  z : Module.End R space

variable {R : Type} [Ring R] {p : ℕ}

instance : CoeSort (Tail R p) Type := ⟨fun X => X.space⟩

namespace Tail

variable (X Y : Tail R p)

structure Well : Prop extends X.g.Depth X.deep where
  full : X.deep 0 = ⊤

def Step (f : X →ₗ[R] Y) : Prop :=
  (X.g.Gain Y.g 0 f) ∧ ∀ n, ∀ x ∈ X.deep n, f x ∈ Y.deep n

abbrev weight := X.g.weight X.z
abbrev Disk := X.weight.Hat
abbrev inc := X.weight.inc
abbrev turn := X.g.turn X.z
abbrev disk := X.weight.hat

end Tail

structure Fork (R : Type) [Ring R] (p : ℕ) where
  X : Tail R p
  Y : Tail R p
  C : Tail R p
  r : X →ₗ[R] Y
  t : X →ₗ[R] Y
  π : Y →ₗ[R] C
  valid : Submodule R Y

namespace Fork

variable (F : Fork R p)


def d := F.t - F.r
def leg := F.π ∘ₗ F.r
def crossed : Submodule R F.Y := (LinearMap.range F.leg).comap F.π

structure Rules : Prop where
  restriction : F.X.Step F.Y F.r
  transmission : F.X.Step F.Y F.t
  proj : F.Y.Step F.C F.π
  detect (n) : ∃ m, ∀ y ∈ F.valid, F.π y ∈ F.C.deep m → y ∈ F.Y.deep n

structure Away : Prop extends F.Rules where
  vertex : F.X.Well
  edge : F.Y.Well
  crit : F.C.Well
  valid (x) : F.d x ∈ F.valid
  surj : Surjective F.leg
  iso : F.X.g.IsoBall F.C.g F.leg
  reflect (n x) : F.leg x ∈ F.C.deep n → x ∈ F.X.deep n
  progress (n) : ∀ x ∈ F.X.deep n, F.t x ∈ F.Y.deep (n+1)

/-- Extra near data. N the kernel of vertex reading.
Exact nominal readings given by period approximants. -/
structure Beat where
  l : List ℕ
  h : List ℕ
  z' : Module.End R F.Y
  σ : F.C →ₗ[R] F.X
  N : Submodule R F.X

variable {F} (B : F.Beat)

def Beat.gap : ℕ := B.l.length + 1 + B.h.length

structure Near (B : F.Beat) : Prop extends F.Rules where
  vertex : F.X.g.DepthZ F.X.deep F.X.z
  edge : F.Y.g.DepthZ F.Y.deep F.Y.z
  crit : F.C.g.DepthZ F.C.deep F.C.z
  high_ok : ∀ k ∈ B.h, 2 ≤ k
  dual : F.C.g.Gain F.X.g 0 B.σ
  dual_left (x) : B.σ (F.leg x) = high p F.X.z B.h x
  dual_right (y) : F.leg (B.σ y) = high p F.C.z B.h y
  comm_σ (y) : B.σ (F.C.z y) = F.X.z (B.σ y)
  comm_r (x) : F.r (F.X.z x) = F.Y.z (F.r x)
  comm_π (y) : F.π (F.Y.z y) = F.C.z (F.π y)
  comm_t (x) : F.t (F.X.z x) = B.z' (F.t x)
  comm_z (y) : B.z' (F.Y.z y) = F.Y.z (B.z' y)
  gain_z : F.Y.g.Gain F.Y.g 0 B.z'
  speed (n : ℕ) (x) : F.t ((F.X.z ^ n) x) ∈ LinearMap.range (F.Y.z ^ (n+B.gap))
  valid : ∀ x ∈ B.N, F.d x ∈ F.valid
  crossed : F.valid ≤ F.crossed
  shut : F.X.g.Shut B.N
  low_mem (x) : low p F.X.z B.l x ∈ B.N
  low_ok : ∀ c ∈ B.l, ∃ j : ℕ, c = p^j

structure Pulse {T : Type} (β : T → F.Y) (u : T → ℕ → F.X) : Prop where
  crossed (a) : β a ∈ F.crossed
  cauchy (a) : F.X.weight.Cauchy (u a)
  jets (a n) : ∀ᶠ m in atTop, F.d (u a m) - β a ∈ F.Y.deep n
  nominal (a m) : u a m - u a 0 ∈ B.N
  separate (a b) : u a 0 - u b 0 ∈ B.N → a = b
  horizontal (x y y') :
    F.d x + (low p F.Y.z B.l y + low p B.z' B.l y') ∈ F.valid →
    ∃ a, x - u a 0 ∈ B.N


lemma Rules.step_d (H : F.Rules) : F.X.Step F.Y F.d :=
  ⟨H.transmission.1.sub H.restriction.1, fun n x hx =>
    (F.Y.deep n).sub_mem (H.transmission.2 n x hx) (H.restriction.2 n x hx)⟩

lemma leg_apply (F : Fork R p) (x) : F.leg x = F.π (F.r x) := rfl

lemma d_apply (F : Fork R p) (x) : F.d x = F.t x - F.r x := rfl

namespace Away

variable (H : F.Away)
include H

/-- Neumann uniqueness. -/
lemma injective : Injective F.d := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  apply H.vertex.sep
  intro n
  induction n with
  | zero => rw [H.vertex.full]; trivial
  | succ n ih =>
    apply H.reflect
    rw [d_apply, sub_eq_zero] at hx
    rw [leg_apply, ← hx]
    exact H.proj.2 _ _ (H.progress _ _ ih)

/-- Neumann solution on the designated critical. The recursion
is allowed integrally; the integral lattice is depth-complete. -/
lemma integral (c : F.C) (hc : c ∈ F.C.g.unit) :
    ∃ x, F.π (F.d x) = c := by
  choose lift hlift using H.surj
  let u : ℕ → F.X := Nat.rec 0 (fun _ x => lift (F.π (F.t x) - c))
  have hu n : F.leg (u (n+1)) = F.π (F.t (u n)) - c := hlift _
  have int n : u n ∈ F.X.g.unit := by
    induction n with
    | zero => exact Submodule.zero_mem _
    | succ n ih =>
      rw [← H.iso, hu]
      exact F.C.g.unit.sub_mem (by
        simpa only [LinearMap.comp_apply, add_zero, ball_zero] using (H.proj.1.comp H.transmission.1) ih) hc
  have diff n : u (n+1) - u n ∈ F.X.deep n := by
    induction n with
    | zero => rw [H.vertex.full]; trivial
    | succ n ih =>
      apply H.reflect
      rw [map_sub, hu (n+1), hu n, sub_sub_sub_cancel_right, ← map_sub, ← map_sub]
      exact H.proj.2 _ _ (H.progress _ _ ih)
  obtain ⟨x,-,hx⟩ := H.vertex.glue u int diff
  refine ⟨x, sub_eq_zero.mp <| H.crit.sep _ fun n => ?_⟩
  have ht := H.proj.2 _ _ (H.transmission.2 _ _ (hx n))
  have hr : F.leg (x - u (n+1)) ∈ F.C.deep n :=
    H.proj.2 _ _ (H.restriction.2 _ _ (H.vertex.anti (Nat.le_succ n) (hx (n+1))))
  rw [map_sub, map_sub] at ht
  rw [map_sub, hu] at hr
  convert (F.C.deep n).sub_mem ht hr using 1
  rw [d_apply, map_sub, leg_apply]
  abel

lemma solve : F.valid ≤ LinearMap.range F.d := by
  intro y hy
  obtain ⟨k,hk⟩ := F.C.g.some_ball (F.π y)
  rw [mem_ball] at hk
  obtain ⟨x,hx⟩ := H.integral _ hk
  let z := F.X.g.scale k x
  have e : F.π (F.d z) = F.π y := by
    unfold z
    rw [F.X.g.map_scale F.Y.g, F.Y.g.map_scale F.C.g, hx, scale_right]
  refine ⟨z, sub_eq_zero.mp <| H.edge.sep _ fun n => ?_⟩
  obtain ⟨m,hm⟩ := H.detect n
  exact hm _ (F.valid.sub_mem (H.valid z) hy) (by rw [map_sub,e,sub_self]; exact Submodule.zero_mem _)

end Away
end Fork

namespace Gauge

variable {X : Type} [AddCommGroup X] [Module R X]
  {A : Gauge R p X} {D : ℕ → Submodule R X} {z : Module.End R X}

lemma Depth.gauge_sep (h : A.Depth D) : A.Sep :=
  fun x hx => h.sep x fun n => h.shut n x fun k =>
    ⟨0,(D n).zero_mem,by rw [sub_zero]; exact hx k⟩

lemma Gain.unit {Y : Type} [AddCommGroup Y] [Module R Y]
    {B : Gauge R p Y} {f : X →ₗ[R] Y}
    (h : A.Gain B 0 f) {x} (hx : x ∈ A.unit) : f x ∈ B.unit := by
  simpa only [ball_zero] using h hx

lemma residue_low (A : Gauge R p X) (z : Module.End R X) (l : List ℕ) (hl : ∀ c ∈ l, ∃ j : ℕ, c = p^j)
    (x : X) : ∃ u v, low p z l u = x + z v := by
  induction l generalizing x with
  | nil => exact ⟨x, 0, by simp [low_nil]⟩
  | cons c l ih =>
    obtain ⟨j,rfl⟩ := hl c (by simp)
    obtain ⟨y,hy⟩ := (A.scale ↑(j+1 : ℕ)).surjective (-x)
    rw [scale_nat, pow_succ'] at hy
    obtain ⟨u,v,hu⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) y
    refine ⟨u, low p z l u - (p*p^j) • v, ?_⟩
    simp only [low_cons, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_nsmul, hu, smul_add, hy]
    abel


/-- Low nonzero factors invertible modulo z powers. -/
lemma lift_low (A : Gauge R p X) (z : Module.End R X)
    (l : List ℕ) (hl : ∀ c ∈ l, ∃ j : ℕ, c = p^j)
    (x : X) (n : ℕ) : ∃ u v, low p z l u = x + (z^n) v := by
  induction n generalizing x with
  | zero => exact ⟨0,-x,by simp⟩
  | succ n ih =>
    obtain ⟨u,v,hu⟩ := residue_low A z l hl x
    obtain ⟨w,b,hw⟩ := ih (-v)
    refine ⟨u + z w, b, ?_⟩
    rw [map_add, hu, ← low_comm p z (z := z) (fun _ => rfl), hw,
      map_add, map_neg, pow_succ', Module.End.mul_apply]
    abel

lemma DepthZ.lift_low (h : A.DepthZ D z)
    (l : List ℕ) (hl : ∀ c ∈ l, ∃ j : ℕ, c = p^j)
    (x : A.Disk z) (n : ℕ) :
    ∃ v, x - (A.weight z).inc (low p z l v) ∈ (A.weight z).adhere (D n) := by
  obtain ⟨u,hu⟩ := h.lift x n
  obtain ⟨k,hk⟩ := h.pow_deep n
  obtain ⟨v,w,hv⟩ := Gauge.lift_low A z l hl u k
  exact ⟨v, by
    rw [hv, map_add, ← sub_sub]
    exact Submodule.sub_mem _ hu ((A.weight z).inc_adhere (hk w))⟩

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
