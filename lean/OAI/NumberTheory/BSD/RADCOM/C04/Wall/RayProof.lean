module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ray
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayGrowth
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# WallRayTheory service

The last issue: monicity of each operator of a marker pencil in a
growing direction, by embedding a high-power operator in a Koszul
row known to be monic.
-/

namespace OAI.NumberTheory.BSD.RADCOM
namespace WallRep.OneRay
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom}
  {A G H : HMat ℕ} {p q : Wall J} {ℓ : C.LocLen} {v : QRow ℕ}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} {x y : T.A}
  {a c t : ℝ}

variable [ℓ.Strict] [Nontrivial J] [T.BasicLaws]

theorem markMono (g : W.GrowsAt D ℓ A v)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (pc : D.MarkClosed P) (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m)
    (hv : D.Ray v) (ht : D.Scalar t) (pos : 0 < t) (he : H = t • v.sq)
    (hA : D.Valid A) (hH : P H) (hS : H.Step) (pen : T.Pencil H x y) :
    (m H A x).Mono := by
  obtain ⟨a,c,-,pr⟩ := g.profile
  obtain ⟨k,hk⟩ := exists_nat_gt (a / t)
  let n := k+1
  have neg : a - n • t ≤ 0 := by
    rw [nsmul_eq_mul, show (n:ℝ) = (k:ℝ)+1 by simp [n]]
    linarith [(div_lt_iff₀ pos).mp hk]
  have hn := dc.nsmul ht n
  have eq : n • H = (n • t) • v.sq := by rw [he, smul_assoc]
  have d : Along D v (n • H) := ⟨_, hn, nsmul_nonneg pos.le _, eq⟩
  have b : D.Valid (A - n • H) := by rw [eq]; exact dc.back' hA hv hn
  have pr' : W.Profile D ℓ (A - n • H) v (a - n • t) c := by
    rw [eq]; exact pr.sub dc hn
  let K := Pencil.mark pc ml (pc.nsmul hH n) (pen.pow n)
  have le := K.ker_x_le loc b (K.sized_growth dc loc l cv
    (Pencil.mark_cover mc (hS.nsmul n)) b hv d d (pr'.growsAt dc loc b hv))
  rw [sub_add_cancel, pr'.len dc, max_eq_right neg, mul_zero] at le
  have := K.xon hA
  have high : (K.x A).Mono := ℓ.eq_bot ((loc hA).of_le (by wt)) le
  change (m ((k+1) • H) A (x^(k+1))).Mono at high
  rw [succ_nsmul', pow_succ, ml.mul hA hH (pc.nsmul hH k) pen.left (pen.pow k).left] at high
  exact high.of_comp

theorem markLex (r : W.Regular D ℓ) (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D)
    (pc : D.MarkClosed P) (ps : D.MarkSteps P)
    (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m) :
    m.Lex D P := by
  intro A H x y hA hH hS pen
  by_cases z : H = 0
  · subst H
    exact (Pencil.mark pc ml hH pen).pb_zero r.isLocal (Pencil.mark_cover mc hS) hA
  obtain ⟨v,t,hv,ht,pos,he⟩ := ps hH hS z
  have d : Along D v H := ⟨_,ht,pos.le,he⟩
  let K := Pencil.mark pc ml hH pen
  have ck : K.Cover := Pencil.mark_cover mc hS
  rcases r.shape hA hv with g|g
  · have mono : (K.x A).Mono :=
      markMono g dc r.isLocal l cv pc ml mc hv ht pos he hA hH hS pen
    exact (K.pb_iff r.isLocal hA).mpr
      ⟨mono.pair_left _, K.sized_growth dc r.isLocal l cv ck hA hv d d g⟩
  · exact K.pb_constant dc r.isLocal ck hA hv d g

end WallRep.OneRay

public theorem wall_ray_theory : WallRayTheory where
  mono := WallRep.OneRay.wallMono
  pullback := WallRep.OneRay.pullback
  split := WallRep.OneRay.split
  cover := WallRep.OneRay.wallCover
  mark_mono := WallRep.OneRay.markMono
  markLex := WallRep.OneRay.markLex
  markCover := WallRep.OneRay.markCover

end OAI.NumberTheory.BSD.RADCOM
