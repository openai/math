module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Price.Cross
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Market
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Truss
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tariff

/-!
# Two placements in the triple ambient

Axes x,y,z (z is the spare spectator). U subtracts p on xy;
V subtracts p on zy. Both also pay A on the remaining axis.
Bell is common comparison kernel via xz.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L]

structure Booth (R : Rates K) (t : Weight) (W : Box (Pole K) → L)
    (x y z : ℕ) (p : Seam K) (e m : ℝ) (A S : Pole K) (F : Profile K) :
    Prop extends Sale R p e m A S F, Ax x y z where
  price : Price (coin R) t W
  hush : Hush R p

namespace Booth
variable {R : Rates K} {t : Weight} {W : Box (Pole K) → L}
  {p : Seam K} {e m : ℝ} {A S : Pole K} {F : Profile K} {x y z : ℕ}
  (b : Booth R t W x y z p e m A S F)
variable {B : Box (Pole K)} {r s : ℝ}

structure Height (_ : Booth R t W x y z p e m A S F) (B : Box (Pole K)) (r s : ℝ) :
    Prop where
  wx : (t.atBox B).w x = r + p.mass
  wy : (t.atBox B).w y = s + p.flip.mass
  wz : (t.atBox B).w z = p.mass + m
  large : 4*p.mass ≤ r
  sn : 0 ≤ s

abbrev U (_ : Booth R t W x y z p e m A S F) (B) := soak W x y p (cut B z A)
abbrev V (_ : Booth R t W x y z p e m A S F) (B) := soak W z y p (cut B x A)
abbrev bell (_ : Booth R t W x y z p e m A S F) :=
  sieve W z x (Gleam p e m F A S)

include b

theorem rect : Rect t W := b.price.toRect
theorem ea : e < p.mass := by linarith [b.a, b.pos]
theorem ap : 0 < p.mass := b.pos.trans b.ea

variable {b} in
theorem Height.rn (ht : b.Height B r s) :
    0 ≤ r := by linarith [ht.large,b.ap]

variable [OrderBot L]

theorem mono_u : Monotone b.U := fun _ _ le => b.rect.sieve_mono (cut_mono le)
theorem mono_v : Monotone b.V := fun _ _ le => b.rect.sieve_mono (cut_mono le)
theorem mono_bell : Monotone b.bell := b.rect.sieve_mono

theorem le_u : b.U B ≤ W B := sieve_le.trans (b.rect.below b.nnA)
theorem le_v : b.V B ≤ W B := sieve_le.trans (b.rect.below b.nnA)

theorem hit_u {i j} (g : p.Grip i j) :
    b.U B ≤ pane W B x y i j :=
  (sieve_hit g).trans (b.rect.pane_mono (cut_le b.nnA))

theorem hit_v {i j} (g : p.Grip i j) :
    b.V B ≤ pane W B z y i j :=
  (sieve_hit g).trans (b.rect.pane_mono (cut_le b.nnA))

variable [Valley L] [Fine K] [HaveEdgeGeometry]

theorem rank_u (ht : b.Height B r s) :
    rk (b.U B) = m * (r*s) * (t.atBox B).coeff {y,z,x} := by
  unfold U
  rw [b.price.soak_rk b.xy b.hush, Weight.drench_atBox, b.toAx.vol,
    Weight.drench_i _ b.xy, Weight.drench_j _ b.xy, Weight.drench_other _ b.zx b.zy,
    Weight.drench_coeff _ (by simp) (by simp),
    t.w_cut, t.w_away b.zx, t.w_away b.zy, t.coeff_cut (by simp),
    ht.wx, ht.wy, ht.wz, b.widthA, add_sub_cancel_right, add_sub_cancel_right,
    add_sub_cancel_left, max_eq_left ht.rn, max_eq_left ht.sn, max_eq_left b.disc.pos.le]
  ring

theorem rank_v (ht : b.Height B r s) :
    rk (b.V B) = m * (r*s) * (t.atBox B).coeff {y,z,x} := by
  unfold V
  rw [b.price.soak_rk b.zy b.hush, Weight.drench_atBox, b.toAx.vol,
    Weight.drench_i _ b.zy, Weight.drench_j _ b.zy, Weight.drench_other _ b.zx.symm b.xy,
    Weight.drench_coeff _ (by simp) (by simp),
    t.w_cut, t.w_away b.zx.symm, t.w_away b.xy, t.coeff_cut (by simp),
    ht.wx, ht.wy, ht.wz, b.widthA, add_sub_cancel_right, add_sub_cancel_right,
    add_sub_cancel_left, max_eq_left ht.rn, max_eq_left ht.sn, max_eq_left b.disc.pos.le]
  ring

end Booth
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
