module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Triple.TrillFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane.Batch

/-!
# The Frobenius substitution on parallel lines
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

/-- An affine map with unit slope. -/
structure Stroke (p : Nat.Primes) where
  slope : (TiltInt p)ˣ
  base : TiltInt p

namespace Stroke

variable (g : Stroke p)

def read (c) := g.slope.val * c + g.base

def through (b) := Plane.line (bud g.slope.val) (bud (g.base - b))


lemma through_d (b n) : (g.through b).d n = 1 := rfl

/-- (X=read(c)-b,Y=c) lies on our graph to precision 1. -/
lemma on_line (b c n) :
    Bound (cool p n) ((bud (g.read c - b)).val n -
      (bud g.slope.val).val n * (bud c).val n - (bud (g.base - b)).val n) := by
  have h := bud_sub (g.read c - b) (g.slope.val * c) n
  rw [show g.read c - b - g.slope.val * c = g.base - b by unfold read; ring, map_mul] at h
  exact h.mono (cool_le_one ..)

lemma bound {c n x y u} (hx : Bound (cool p n) x)
    (hy : Bound u (y - (bud c).val n)) (hu : u ≤ cool p n) :
    Bound u ((g.through (g.read c)).apply n x y) := by
  have hy' := ((bud g.slope.val).bound n).mul hy
  rw [zero_add] at hy'
  have h := (g.on_line (g.read c) c n).mono hu
  rw [sub_self,map_zero] at h
  change Bound u (0 - _ - _) at h
  rw [through,Plane.line_apply]
  convert ((hx.mono hu).sub hy').add h using 1
  ring

end Stroke


open Trill Trill.Ax
namespace Triple

variable (D : Triple W)

/-- Lift of X = c(g(Z)−T)^Q. -/
def arch (g : Stroke p) (c : TiltInt p) (Q : ℕ) : Graph p where
  Q := Q
  μ := bud (-c)
  ν := bud (c * g.slope.val ^ Q)
  ρ := bud (c * g.base ^ Q)

variable {Q : ℕ} (g : Stroke p) (c : TiltInt p) (i : Fp p)

lemma arch_shadow (hq : ∃ k : ℕ, Q = p ^ k) (n) (t z : CpInt p) :
    floor p ((bud (c*g.base^Q)).int n + (bud (-c)).int n * t^Q +
      (bud (c*g.slope.val^Q)).int n * z^Q - (bud (digit i * c)).int n) =
    floor p ((bud (-c)).int n *
      (t - ((bud (g.base-digit i)).int n + (bud g.slope.val).int n * z))^Q) := by
  obtain ⟨k,rfl⟩ := hq
  let := floor_char p
  have e : (sprout p n (digit i)) ^ ((p : ℕ)^k) = sprout p n (digit i) := by
    rw [← map_pow,digit_pow]
  simp only [map_sub (floor p),map_add (floor p),map_mul (floor p),map_pow (floor p),floor_bud]
  simp only [map_sub,map_mul,map_pow,map_neg,sub_pow_expChar_pow,add_pow_expChar_pow,mul_pow,e]
  ring

lemma arch_region (hq : ∃ k : ℕ, Q = p ^ k) (d) :
    (W.pad D.X).van (bud (digit i * c)).val d ≤
      D.test (region (arch g c Q) (bud g.slope.val) (bud (g.base-digit i)) 1 (Q : ℝ)⁻¹ 0) d := by
  rw [W.van_cloud, D.test_x (fun n x => Bound (D.X.σ p n) (x - _))]
  refine D.mono (fun n x t z e => ?_) d
  rw [region,one_mul,zero_mul] at e
  rw [D.coolX]
  obtain ⟨hx, ht, hz⟩ := e
  have hq0 : 0 < (Q : ℝ) := by
    obtain ⟨k,rfl⟩ := hq
    exact_mod_cast pow_pos p.prop.pos k
  have ht0 : Bound 0 t :=
    (Graph.line _ _ _ le_rfl hz).sub_iff.mp
      (ht.mono (mul_nonneg (by positivity) (cool_pos p n).le))
  refine ⟨?_, ht0, hz⟩
  rw [← sub_add_sub_cancel x ((arch g c Q).fn n t z)]
  refine hx.add ?_
  have he := (floor_eq ..).mp (arch_shadow g c i hq n
    ⟨t,Bound.norm.mp ht0⟩ ⟨z,Bound.norm.mp hz⟩)
  have hh := ((bud (-c)).bound n).mul (ht.pow Q)
  rw [zero_add,mul_inv_cancel_left₀ hq0.ne'] at hh
  exact hh.sub_iff.mp (he.mono (cool_le_one p n))

/-- The graph trick: parallel-line readings have a low-cost
representative. B is an independent bound on total T,Z degree. -/
lemma interpolate {d a δ e B r : ℝ} (ha : a ≤ d)
    (hq : ∃ k : ℕ, Q = p ^ k)
    (hr : r ≤ Q * (d - 5*a)) (h : Q * d + δ + D.rate * e ≤ D.T)
    {f y : El W.room}
    (fx : f ∈ (W.pad D.X).deg a) (ft : f ∈ D.P.padX.deg δ) (fz : f ∈ D.P.padY.deg e)
    (yx : y ∈ (W.pad D.X).deg d) (yt : y ∈ D.P.padX.deg δ) (yz : y ∈ D.P.padY.deg e)
    (tot : y ∈ D.P.total 1 B)
    (van : ∀ i, y - ink i • f ∈ (W.pad D.X).van (bud (digit i * c)).val (d - 4*a)) :
    ∃ v ∈ D.P.padX.deg (Q*d + δ), v ∈ D.P.total 1 (Q*d + B) ∧
      ∀ i, v - ink i • f ∈ D.P.order (g.through (digit i)) r := by
  let G := arch g c Q
  have hf := D.fit G h (mem_of_le ((W.pad _).deg_mono ha) fx) ft fz
  obtain ⟨v,hv⟩ := D.exists_split G a (D.fit G h yx yt yz)
  refine ⟨v, hv.short yx yt, hv.total yx tot, fun i => ?_⟩
  have he := hv.sub (Plane.zsmul_mem (ink i) hf) (Plane.zsmul_mem _ fx)
  refine he.through _ _ ?_ (mem_of_le (D.arch_region g c i hq _) (van i)) ?_
  · change 0 < (Q : ℝ)
    obtain ⟨k,rfl⟩ := hq
    exact_mod_cast pow_pos p.prop.pos k
  rw [show d - 4*a - a = d - 5*a by ring]
  exact hr

end Triple

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
