module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Bin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Grid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Cost
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.ENNReal.Operations
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
# Corner: square amplification

Proof of beam detection for a window.
Suppose the operator kills fine beams.
Apply Cost to three-direction interpolation in a fresh pair of markers.
Unknowns are a triple (u,v,w) in rectangular (resp. sheared) boxes,
readouts at a k-dimensional grid. The length cost exceeds the
length of unknowns by only 16 times the single-datum length.
But solutions give seed data in the kernel (first Grid then Bin),
and are recovered from seed data. Also kernel length scales uniformly
across ordinary boxes (operator commutes with unary commands on both markers).
Thus at most 16/k proportion lost to the operator, arbitrarily small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

variable {A : Type} [CommRing A] {ℓ : Lens A} {W : Window ℓ}

structure Centers (ℓ : Lens A) (k : ℕ) where
  c : Grid ℓ.p k → A
  zero : c 0 = 0
  apart : ℓ.apart c
  close : ∀ i j, ℓ.ge (c i - (c (i-j) + c j)) 1


namespace Chart
open Sweep
variable (C : Chart W)
local notation "X" => W.P.cut C.x
local notation "Y" => W.P.cut C.y
local notation "Rx" => W.P.read C.x
local notation "Ry" => W.P.read C.y

private abbrev box (s t) := (X).low s ⊓ (Y).low t

private abbrev triple (a s) :=
  (C.box s a) × (C.box a s) × ↥(C.strip (2*a) ⊓ (X).low s)

private theorem fin (a s) : W.E.length (C.triple a s) ≠ ⊤ := by
  unfold triple
  rw [Point.length_prod,Point.length_prod,ENNReal.add_ne_top,ENNReal.add_ne_top]
  exact ⟨W.finite _,W.finite _,W.finite _⟩

private theorem len {a s} (ha : 0 < a) (ay : 2*a < aperture C.y) (one : a ≤ s)
    (sx : s ≤ aperture C.x) (sy : s ≤ aperture C.y) :
    (W.E.length (C.triple a s)).toReal = 4 * C.ρ * s * a := by
  have sx0 := ha.le.trans one
  unfold triple
  rw [Point.length_prod,Point.length_prod,ENNReal.toReal_add (W.finite _)
    (ENNReal.add_ne_top.mpr ⟨W.finite _,W.finite _⟩),ENNReal.toReal_add (W.finite _) (W.finite _),
    ← Window.len, ← Window.len, ← Window.len]
  unfold box
  rw [C.len_rect sx0 sx ha.le (one.trans sy), C.len_rect ha.le (one.trans sx) sx0 sy,
    C.len_strip sx0 sx (by linarith only [ha]) ay]
  ring

private def diag {a r} (ar : a ≤ r) : C.box a a →ₗ[W.E.R] C.triple a r where
  toFun v :=
    have x := C.sx.low_mono ar v.property.1
    have y := C.sy.low_mono ar v.property.2
    have h := C.rect v.property.1 v.property.2 (two_mul a).ge
    (⟨v,x,v.property.2⟩, ⟨v,v.property.1,y⟩, ⟨v,C.strip_B _ h,x⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def read (a s r) (b : A) : C.triple a s →ₗ[W.E.R] C.triple a r where
  toFun v :=
    (⟨Rx b r v.1,W.j.read_low .., ((C.compat b 0).atCut r).low v.1.property.2⟩,
     ⟨Ry b r v.2.1,((C.compat 0 b).symm.atCut r).low v.2.1.property.1, W.j.read_low ..⟩,
     ⟨C.H b r v.2.2,C.H_strip _ _ v.2.2.property.1,C.H_low ..⟩)
  map_add' _ _ := Prod.ext (Subtype.ext (map_add _ _ _))
    (Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _)))
  map_smul' _ _ := Prod.ext (Subtype.ext (map_smul _ _ _))
    (Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _)))

variable [NeZero ℓ.p] {k n : ℕ} {f : W.End}
local notation "I" => Grid ℓ.p k
local notation "q" => (Fintype.card I : ℝ)

private theorem force (G : Centers ℓ k) (kill : W.Kill n f)
    {a s r : ℝ}
    (ha : 0 < a) (ar : a ≤ r) (small : 10*a ≤ r)
    (nx : n ≤ C.x) (nd : n ≤ r) (na : n*a ≤ r)
    (nr : ℓ.depth ≤ r) (rs : r ≤ s) (sr : s ≤ q*r)
    (rx : q*r ≤ aperture C.x) (ry : q*r ≤ aperture C.y)
    (fit : 2*a+s + a ≤ aperture C.x)
    (room : 2*a+s + a ≤ aperture C.y - aperture C.x)
    (lt : 2*a+s < q*(r-ℓ.depth))
    (F : I →+ C.box a a) (v : C.triple a s)
    (read : ∀ i, C.read a s r (G.c i) v = C.diag ar (F i)) :
    (∀ i, (F i : W.V) ∈ f.ker ⊓ C.box a a) ∧ ((∀ i, F i = 0) → v = 0) := by
  have hu (i) : Rx (G.c i) r v.1 = F i :=
    congrArg (fun t : C.triple a r => t.1.val) (read i)
  have hv (i) : Ry (G.c i) r v.2.1 = F i :=
    congrArg (fun t : C.triple a r => t.2.1.val) (read i)
  have hw (i) : C.H (G.c i) r v.2.2 = F i :=
    congrArg (fun t : C.triple a r => t.2.2.val) (read i)
  have bu : v.1.val ∈ C.B (2*a+s) :=
    C.rect v.1.property.1 v.1.property.2 (by linarith only [ha])
  have bv : v.2.1.val ∈ C.B (2*a+s) :=
    C.rect v.2.1.property.1 v.2.1.property.2 (by linarith only [ha])
  have e := C.relation G.apart G.close nr rx ry lt (by linarith only [room,ha])
    (F:=fun i => F i) (fun i j => congrArg Subtype.val (map_sub F i j))
    (fun i => C.rect (F i).property.1 (F i).property.2 (by linarith only [ha,ar,rs]))
    bu bv (C.strip_low v.2.2.property.1 v.2.2.property.2) hu hv hw
  constructor
  · intro i
    refine ⟨LinearMap.mem_ker.mpr ?_,(F i).property⟩
    rw [← W.j.read_fix (G.c i) (F i).property.2, ← hv,(W.j.sweep _ _).nest_le ar]
    apply C.kills kill (by linarith only [rs,ha]) ha small fit room nx nd na _ v.1.property.2
      v.2.1.property.1 (e.symm ▸ v.2.2.property.1) _ _ bu bv
    · apply C.high_x
      exact mem_high.mpr (by simpa [Pens.cut,G.zero] using hu 0)
    · apply C.high_y
      exact mem_high.mpr (by simpa [Pens.cut,G.zero] using hv 0)
  · intro z
    have pos := ha.le.trans ar
    have x := W.detect G.apart pos rx (C.sx.low_mono sr v.1.property.1)
      (fun i => by rw [hu,z]; rfl)
    have y := W.detect G.apart pos ry (C.sy.low_mono sr v.2.1.property.2)
      (fun i => by rw [hv,z]; rfl)
    rw [x,y,sub_self] at e
    exact Prod.ext (Subtype.ext x) (Prod.ext (Subtype.ext y) (Subtype.ext e.symm))

omit [NeZero ℓ.p] in
private theorem kernel {a : ℝ}
    (cx : W.Commutes C.x f) (cy : W.Commutes C.y f)
    (ha : 0 ≤ a) (ax : a ≤ aperture C.x) (ay : a ≤ aperture C.y) :
    W.len (f.ker ⊓ C.box a a) =
      W.len f.ker * (a/aperture C.x) * (a/aperture C.y) := by
  have stable {z} (c : W.Commutes z f) : W.P.Stable z f.ker := by
    intro n v hv
    rw [LinearMap.mem_ker, ← Module.End.mul_apply,(c n).eq,Module.End.mul_apply,
      LinearMap.mem_ker.mp hv,map_zero]
  have s : W.P.Stable C.y (f.ker ⊓ (X).low a) := fun n _ h =>
    ⟨stable cy n h.1,(W.run C.ne n).cut.low h.2⟩
  rw [Window.len,box, ← inf_assoc,W.j.len_part W.j.finite s ha ay,
    W.j.len_part W.j.finite (stable cx) ha ax]
  rfl

private theorem bound (G : Centers ℓ k) (kill : W.Kill n f) (q2 : 2 ≤ q)
    {a r : ℝ} (ha : 0 < a) (small : 10*a ≤ r)
    (nx : n ≤ C.x) (nd : n ≤ r) (na : n*a ≤ r)
    (depth : q*ℓ.depth ≤ a)
    (rx : q*r ≤ aperture C.x)
    (room : q*r ≤ aperture C.y - aperture C.x)
    (cx : W.Commutes C.x f) (cy : W.Commutes C.y f) :
    k * W.L ≤ 16 * W.L + k * W.len f.ker := by
  have ar : a ≤ r := by linarith only [ha,small]
  have nr : ℓ.depth ≤ r := le_trans
    (le_mul_of_one_le_left W.j.depth_nonneg (by linarith only [q2])) (depth.trans ar)
  have big := mul_le_mul_of_nonneg_right q2 (ha.le.trans ar)
  have x := aperture_pos C.x
  have y := aperture_pos C.y
  have ry : q*r ≤ aperture C.y := by linarith only [x,room]
  let s := q*r - 4*a
  have rs : r ≤ s := by unfold s; linarith only [ha,small,big]
  have sr : s ≤ q*r := by unfold s; linarith only [ha]
  have sr' : 2*a+s+a ≤ q*r := by unfold s; linarith only [ha]
  have lt : 2*a+s < q*(r-ℓ.depth) := by unfold s; linarith only [ha,depth]
  have ay : 2*a < aperture C.y := by linarith only [ha,small,big,ry]
  have sx := sr.trans rx
  have sy := sr.trans ry
  have ax := ar.trans (rs.trans sx)
  have ay' := ar.trans (rs.trans sy)
  have cost := W.cost k (C.box a a) (f.ker ⊓ C.box a a) (C.fin a s) (C.fin a r)
    (fun i => C.read a s r (G.c i)) (C.diag ar)
    (C.force G kill ha ar small nx nd na nr rs sr rx ry (sr'.trans rx) (sr'.trans room) lt)
  rw [C.len ha ay (ar.trans rs) sx sy, C.len ha ay ar (rs.trans sx) (rs.trans sy),
    C.kernel cx cy ha.le ax ay', box,C.len_rect ha.le ax ha.le ay',ρ] at cost
  unfold s at cost
  apply le_of_mul_le_mul_right _ (mul_pos (div_pos ha x) (div_pos ha y))
  linear_combination cost

end Chart

theorem fresh (m : ℕ) (r : ℝ) : ∃ x, m < x ∧ r ≤ aperture x := by
  obtain ⟨t,h⟩ := exists_rat_gt (max 0 r)
  obtain ⟨x,l,e⟩ := exists_aperture (Rat.cast_pos.mp (max_lt_iff.mp h).1) (m+1)
  exact ⟨x,l,e.symm ▸ (max_lt_iff.mp h).2.le⟩

/-- Vanishing on sufficiently fine beams detects an operator, provided
it commutes with all sufficiently fresh markers. -/
theorem Window.zero (W : Window ℓ) (p : 2 ≤ ℓ.p)
    (centers : ∀ k, Nonempty (Centers ℓ k))
    {m n} {f : W.End} (comm : ∀ x, m < x → W.Commutes x f)
    (kill : W.Kill n f) : f = 0 := by
  have : NeZero ℓ.p := ⟨by omega⟩
  suffices h : W.L ≤ W.len f.ker by
    rw [← LinearMap.ker_eq_top]
    refine W.j.stone.eq_of_length_le (W.j.stone.ker W.j.stone _) (W.finite _) le_top ?_
    rw [Point.length_top]
    exact (ENNReal.toReal_le_toReal W.j.finite.ne (W.finite _)).mp h
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (16 * W.L / (W.L - W.len f.ker)))
  rw [max_lt_iff,div_lt_iff₀ (sub_pos.mpr h),Nat.cast_pos] at hk
  let q : ℝ := Fintype.card (Grid ℓ.p k)
  have q2 : 2 ≤ q := by
    unfold q Grid
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact_mod_cast p.trans (le_self_pow₀ (by omega) hk.1.ne')
  let a := max 1 (q * ℓ.depth)
  have ha := zero_lt_one.trans_le (le_max_left 1 (q * ℓ.depth))
  let r := max (10*a) (max (n:ℝ) (n*a))
  obtain ⟨x,hx,rx⟩ := fresh (max m n) (q*r)
  obtain ⟨y,hy,ry⟩ := fresh x (q*r + aperture x)
  obtain ⟨_,line⟩ := W.j.line hy.ne
  let C : Chart W := ⟨_,_,hy.ne,_,line⟩
  obtain ⟨mx,nx⟩ := max_lt_iff.mp hx
  have e := C.bound (centers k).some kill q2 (a:=a) ha (r:=r) (le_max_left ..)
    nx.le (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))
    (le_max_right ..) rx (le_sub_iff_add_le.mpr ry) (comm x mx) (comm y (mx.trans hy))
  rw [mul_sub,lt_sub_iff_add_lt] at hk
  exact hk.2.not_ge e

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
