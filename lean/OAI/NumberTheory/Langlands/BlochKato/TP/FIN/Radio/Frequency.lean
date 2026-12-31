module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Radio
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Solve

/-! Product version of the near engine. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Gauge Filter

namespace Radio

variable {R V : Type} [Ring R] {J : Finset ℕ} {b : Board}
variable {A : Current R V J b} {v : V} {p : ℕ} (W : Radio A v p)

/-- Operators through the cutoff polynomial. Needed on the centered critical. -/
structure Waves where
  l : List ℕ
  h : List ℕ
  z' (e) : Module.End R (W.Y e)
  σ (e) : W.C e →ₗ[R] W.X e.x
  high_ok : ∀ k ∈ h, 2 ≤ k
  low_ok : ∀ c ∈ l, ∃ j : ℕ, c = p^j

structure Harmonic (B : W.Waves) : Prop extends W.Wired where
  x (i) : (W.X i).g.DepthZ (W.X i).deep (W.X i).z
  y (e) : (W.Y e).g.DepthZ (W.Y e).deep (W.Y e).z
  c (e) : (W.C e).g.DepthZ (W.C e).deep (W.C e).z
  dual (e) : (W.C e).g.Gain (W.X e.x).g 0 (B.σ e)
  dual_left (e z) : B.σ e (W.leg e z) = high p (W.X e.x).z B.h z
  dual_right (e z) : W.leg e (B.σ e z) = high p (W.C e).z B.h z
  comm_σ (e z) : B.σ e ((W.C e).z z) = (W.X e.x).z (B.σ e z)
  comm_r (e z) : W.r e ((W.X e.x).z z) = (W.Y e).z (W.r e z)
  comm_π (e z) : W.π e ((W.Y e).z z) = (W.C e).z (W.π e z)
  comm_t (e z) : W.t e ((W.X e.y).z z) = B.z' e (W.t e z)
  comm_z (e z) : B.z' e ((W.Y e).z z) = (W.Y e).z (B.z' e z)
  gain (e) : (W.Y e).g.Gain (W.Y e).g 0 (B.z' e)
  speed (e) (n : ℕ) (z) : W.t e (((W.X e.y).z ^ n) z) ∈
    LinearMap.range ((W.Y e).z ^ (n+(B.l.length+1+B.h.length)))
  shut (i) : (W.X i).g.Shut (W.N i)
  low_mem (i z) : low p (W.X i).z B.l z ∈ W.N i
  crossed (e) : ∀ y ∈ W.O e, W.π e y ∈ LinearMap.range (W.leg e)

/-- Period solving data. -/
structure Notes (B : W.Waves) {T : Type}
    (β : T → W.VY) (u : T → ℕ → W.VX) : Prop where
  period (a e) : β a e ∈ W.O e
  growth (a i) (k : ℤ) : ∀ᶠ n in atTop,
    u a (n+1) i - u a n i ∈ LinearMap.range ((W.X i).z ^ n) ∧
    u a (n+1) i - u a n i ∈ (W.X i).g.ball (k-n)
  jets (a e n) : ∀ᶠ m in atTop,
    W.t e (u a m e.y) - W.r e (u a m e.x) - β a e ∈ (W.Y e).deep n
  nominal (a m i) : u a m i - u a 0 i ∈ W.N i
  separate (a b) : (∀ i, u a 0 i - u b 0 i ∈ W.N i) → a = b
  horizontal (x : W.VX) :
    (∀ e, ∃ y z, W.t e (x e.y) - W.r e (x e.x)
      + (low p (W.Y e).z B.l y + low p (B.z' e) B.l z) ∈ W.O e) →
    ∃ a, ∀ i, x i - u a 0 i ∈ W.N i

variable {W} (j : J.card=4)

abbrev Waves.za (B : W.Waves) : Module.End R W.VY := LinearMap.piMap B.z'

lemma Waves.za_low (B : W.Waves) (l) (y) (e : Edge J) :
    low p B.za l y e = low p (B.z' e) l (y e) :=
  low_comm p (LinearMap.proj e) (z := B.za) (fun _ => rfl) l y

variable [Fintype V]

def Waves.beat (B : W.Waves) : (W.fork j).Beat where
  l := B.l
  h := B.h
  z' := B.za
  σ := LinearMap.piMap (fun i => B.σ (arc j i))
  N := W.VN

namespace Harmonic
variable {B : W.Waves} (H : W.Harmonic B)
include H

lemma cross (y : W.VY) (hy : y ∈ W.VO) : y ∈ (W.fork j).crossed := by
  choose x hx using fun i => LinearMap.mem_range.mp (H.crossed (arc j i) _ (hy _ trivial))
  exact ⟨x,funext hx⟩

lemma near {h} (L : A.Field h) : Fork.Near (B.beat j) where
  toRules := H.rules j L
  vertex := Tail.depthZ_pi _ H.x
  edge := Tail.depthZ_pi _ H.y
  crit := Tail.depthZ_pi _ (fun _ => H.c _)
  high_ok := B.high_ok
  dual := fun _ hx i _ => (H.dual (arc j i)).unit (hx i trivial)
  dual_left x := funext fun i =>
    (H.dual_left (arc j i) (x i)).trans (Tail.pi_high W.X B.h x i).symm
  dual_right z := funext fun i =>
    (H.dual_right (arc j i) (z i)).trans (Tail.pi_high (fun i => W.C (arc j i)) B.h z i).symm
  comm_σ y := funext fun i => H.comm_σ (arc j i) (y i)
  comm_r x := funext fun e => H.comm_r e (x e.x)
  comm_π y := funext fun i => H.comm_π (arc j i) (y _)
  comm_t x := funext fun e => H.comm_t e (x _)
  comm_z y := funext fun e => H.comm_z e (y e)
  gain_z := fun _ hy e _ => (H.gain e).unit (hy e trivial)
  speed n x := by
    refine (Tail.pi_range_z_pow W.Y _ _).mpr fun e => ?_
    change W.t e (((Tail.pi W.X).z ^ n) x e.y) ∈ _
    rw [Tail.pi_z_pow]
    exact H.speed ..
  valid x := H.d_valid j x
  crossed y hy := H.cross j y (H.unobserved j y hy)
  shut := Gauge.Shut.pi _ H.shut
  low_mem x i _ := by
    change low p (Tail.pi W.X).z B.l x i ∈ W.N i
    rw [Tail.pi_low]
    exact H.low_mem ..
  low_ok := B.low_ok


variable {T : Type} {β : T → W.VY} {u : T → ℕ → W.VX}
  (N : W.Notes B β u)
include N

lemma pulse : Fork.Pulse (B.beat j) β u where
  crossed a := H.cross j _ (fun e _ => N.period a e)
  cauchy a := Tail.cauchy_pi _ (u a) (fun i => (H.x i).iso) (N.growth a)
  jets a n := by
    filter_upwards [eventually_all.mpr (fun e => N.jets a e n)] with m k
    exact fun e _ => k e
  nominal a m i _ := N.nominal a m i
  separate a b k := N.separate a b (fun i => k i trivial)
  horizontal x y z k := by
    have per e : W.t e (x e.y) - W.r e (x e.x) +
        (low p (W.Y e).z B.l (y e) + low p (B.z' e) B.l (z e)) ∈ W.O e := by
      rw [← Tail.pi_low,← Waves.za_low]
      exact H.unobserved j _ k e trivial
    obtain ⟨a,w⟩ := N.horizontal x (fun e => ⟨_,_,per e⟩)
    exact ⟨a,fun i _ => w i⟩

lemma works {h} (L : A.Field h) : A.cable.Twist v (fun a => W.IY (β a)) where
  toLive := H.live L.card (H.near L.card L).injective
  period a := by
    rw [H.map_wire]
    exact ⟨_,fun e _ => N.period a e,rfl⟩
  solve y hy := by
    obtain ⟨z,hz,rfl⟩ := H.pull L.card y hy
    simp_rw [← map_sub,H.map_d L.card]
    exact (H.near L.card L).solve (H.pulse L.card N) hz

end Harmonic
end Radio

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
