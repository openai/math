module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Indep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Rig
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Generic comparison from raw kernel data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

open Set TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}

namespace Pact

open Langlands

variable {A : Station G ι K} {P Q : Slice G ι} {z : TimeGroup G}
  (T : Pact A P Q z) (B : SceneBox P.w Q.w)

/-- Denominator after also cutting the P slice by x. -/
def footL (x : MP G ι) (i) :=
  K.cyl (P.w.inl Q.w) (A.slot P.level (P.base + x)) ⊔
  K.cyl (P.w.inr Q.w) (A.slot Q.level (T.b i))

def footR (y : MP G ι) (i) :=
  K.cyl (P.w.inr Q.w) (A.slot Q.level (Q.base + y)) ⊔
  K.cyl (P.w.inl Q.w) (A.slot P.level (T.a i))

/-- Just the two-wire raw seam tests. -/
structure Core (j : ι) : Prop extends T.Proper j where
  fullL : T.M.Close (fun i => T.D i ⊔ T.footL 0 i) (fun _ => ⊤)
  fullR : T.M.Close (fun i => T.D i ⊔ T.footR 0 i) (fun _ => ⊤)
  test (x) : T.M.Close (fun i => T.D i ⊓ T.footL x i)
    (fun i => T.D i ⊓ T.footR (x.zoom z) i)

private theorem amp_l (x i) :
    (T.left B).raw.amp (K.cyl B.lx (A.slot P.level (P.base + x))) i =
      K.cyl B.pair (T.footL x i) := by
  simp only [Sleeve.amp, Arm.raw, left, rep_one, footL,
    (K.cyl B.pair).app_sup, ← K.cyl_seq, B.left]

private theorem amp_r (x i) :
    (T.right B).raw.amp (K.cyl B.ry (A.slot Q.level (Q.base + x))) i =
      K.cyl B.pair (T.footR x i) := by
  simp only [Sleeve.amp, Arm.raw, right, rep_one, footR,
    (K.cyl B.pair).app_sup, ← K.cyl_seq, B.right]

private theorem hem_l (i) :
    (T.left B).raw.hem i = K.cyl B.pair (T.footL 0 i) := by
  simpa only [add_zero, Sleeve.amp, rep_one] using! T.amp_l B 0 i

private theorem hem_r (i) :
    (T.right B).raw.hem i = K.cyl B.pair (T.footR 0 i) := by
  simpa only [add_zero, Sleeve.amp, rep_one] using! T.amp_r B 0 i

namespace Core

variable {T} {j : ι} (c : T.Core j) (h : A.MDS)
include h

private theorem rate (n : ℕ) {x} {s m : ℝ} (p : 0 ≤ s) (p' : 0 < m)
    (e : stationSize n - Finsupp.mass x = s * m) :
    1 - (K.sys _).len (A.slot n x) = (s / stationSize n) * m := by
  have d := h.len n x
  rw [min_eq_right (by linarith only [e, mul_nonneg p p'.le])] at d
  rw [div_mul_eq_mul_div, eq_div_iff (stationSize_pos n).ne']
  linarith only [d, e]

include c

theorem rate_l : (T.left B).Rate := by
  filter_upwards [T.M.pos.pos, c.size] with i hi e
  exact rate h Q.level zero_le_one hi (e.2.trans (one_mul _).symm)

theorem rate_r : (T.right B).Rate := by
  filter_upwards [T.M.pos.pos, c.size] with i hi e
  exact rate h P.level (scale_pos z).le hi e.1

theorem slot (x) : T.Pairing B
    (K.cyl B.lx (A.slot P.level (P.base + x)))
    (K.cyl B.ry (A.slot Q.level (Q.base + x.zoom z))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rep_one]
    exact (K.cyl B.lx).mono (h.mono _ le_self_add)
  · rw [rep_one]
    exact (K.cyl B.ry).mono (h.mono _ le_self_add)
  · unfold Sleeve.grab
    simpa only [rep_one, T.amp_l, T.amp_r, cloth,
      (K.cyl B.pair).app_inf] using (c.test x).cyl B.pair

theorem rig : Rig (T.left B).raw (T.right B).raw (T.cloth B) where
  left := by
    apply (T.left B).fit (c.rate_l B h)
    simpa only [T.hem_l, cloth, (K.cyl B.pair).app_sup, (K.cyl B.pair).app_top]
      using c.fullL.cyl B.pair
  right := by
    apply (T.right B).fit (c.rate_r B h)
    simpa only [T.hem_r, cloth, (K.cyl B.pair).app_sup, (K.cyl B.pair).app_top]
      using c.fullR.cyl B.pair
  base := by
    simpa only [MP.zoom_zero, add_zero] using! c.slot B h 0

theorem generic : T.Generic B where
  related := (c.rig B h).related
  slot := c.slot B h
  external {Z} f g e {n} x := by
    have s (i k) : f.seq B.l i ≠ B.pair k := by
      cases k with
      | inl k => rw [e]; exact B.rsep (g i) k
      | inr k => exact B.lsep (f i) k
    have v (i k) : g.seq B.r i ≠ B.pair k := by rw [← e]; exact s i k
    have t := (c.rig B h).base.close.replicate n
    refine ⟨le_sup_right, le_sup_right, .trans (.of_eq fun i => ?_) (Mill.Close.trans
      ((Mill.Close.refl (x := fun i => rep n (T.cloth B i) ⊓ K.cyl (f.seq B.l) x)).sup t)
      (.of_eq fun i => ?_))⟩
    · rw [Sleeve.grab_base]
      exact (T.left B).external B.pair f s x _ i (T.hem_l B i) (d := T.D i) rfl
    · rw [Sleeve.grab_base, e]
      exact ((T.right B).external B.pair g v x _ i (T.hem_r B i) (d := T.D i) rfl).symm

end Core

end Pact

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
