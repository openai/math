module

public import OAI.NumberTheory.BSD.C05.Grid.Probe.Star
public import OAI.NumberTheory.BSD.C05.Grid.Probe.Trial
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Coord
import OAI.NumberTheory.BSD.C05.Var.Profile
import OAI.NumberTheory.BSD.C04.ColRat
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Probe test and bounds from section evaluation facts

Coordinate faces of fixed thickness. Package simple geometric and section
facts at the point and its subfaces in `Chart` (proved later).
Deduce probe inequalities on the width box by checking corners.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Probe


open ShaFiniteness Stage HeckeWeil.AR

/-- Which coordinates are free. -/
inductive Mask where
  | point
  | curve (i : Fin 2)
  | plane

namespace Mask

def free : Mask → Fin 2 → Bool
  | .point => fun _ => false
  | .curve i => fun j => i == j
  | .plane => fun _ => true

/-- Normalized capacity. -/
def cap (U : Mat) : Mask → ℝ
  | .point => 1
  | .curve i => max (U i i) 0
  | .plane => U.delta

end Mask

abbrev Pattern := Bool → Mask

namespace Pattern

def face (L : ℝ) (p : Pattern) : DFace Ax :=
  DFace.coord (fun b i => if (p b).free i then 0 else L)

def cap (p : Pattern) (X : DWidth Ax) : ℝ :=
  (p false).cap (X false) * (p true).cap (X true)

def free (p : Pattern) (i : Leg) : Bool := (p i.1).free i.2

def one (b : Bool) (m : Mask) : Pattern :=
  fun c => if c = b then m else .point

def pair (m n : Mask) : Pattern := fun b => cond b n m

def root : Pattern := fun _ => .point

def leaf (i : Leg) : Pattern := one i.1 (.curve i.2)

def wing (b : Bool) : Pattern := one b .plane

variable {L : ℝ} {p q : Pattern} {i : Leg}

lemma free_leaf (i j) : (leaf i).free j ↔ i = j := by
  rcases i with ⟨b,i⟩; rcases j with ⟨c,j⟩
  by_cases h : c = b
  · simp [free, leaf, one, h, Mask.free]
  · simp [free, leaf, one, h, Ne.symm h, Mask.free]

lemma subset (h : ∀ i, q.free i → p.free i) : (p.face L).Subset (q.face L) := by
  apply DFace.coord_subset_coord
  intro b i hi
  have hp : ¬(p b).free i := by intro e; rw [ite_eq_left e] at hi; exact lt_irrefl _ hi
  have hq : ¬(q b).free i := mt (h (b,i)) hp
  rw [ite_eq_right hq, ite_eq_right hp]

lemma subset_root (p : Pattern) : (p.face L).Subset (root.face L) :=
  subset fun _ h => Bool.noConfusion h

lemma leaf_le (hi : p.free i) : p.face L ≤ (leaf i).face L :=
  (subset fun _ hj => (free_leaf _ _).mp hj ▸ hi).le

lemma root_point (hL : 0 < L) : (root.face L).Point :=
  DFace.point_coord.mpr fun _ _ => hL

lemma leaf_cuts (hL : 0 < L) (b : Bool) (i : Fin 2) :
    ((leaf (b,i)).face L).Cuts (root.face L) (.coord b i) L := by
  change (DFace.coord _).Cuts (DFace.coord (fun _ _ => L)) _ L
  apply DFace.cuts_coord (t := fun _ _ => L) _ hL
  · intro j hj; simp [leaf, one, Mask.free, Ne.symm hj]
  · intro c hc; simp [leaf, one, Mask.free, hc]
  · simp [leaf, one, Mask.free]

lemma leaf_curve (hL : 0 < L) (i : Leg) : ((leaf i).face L).Curve := by
  rw [DFace.Curve, ← (leaf_cuts hL i.1 i.2).dim, show (root.face L).dim = 0 from root_point hL]

lemma wing_ortho (hL : 0 < L) (b) (d) : ((wing b).face L).Ortho d := by
  apply DFace.ortho_of_dim_zero _ (!b)
  convert (DFace.point_iff.mp (root_point hL)) (!b) using 2
  cases b <;> rfl

lemma wing_free (b i) : (wing b).free (b,i) := by simp [free, wing, one, Mask.free]

lemma root_cap (X) : root.cap X = 1 := one_mul _

lemma one_cap (b m X) : (one b m).cap X = m.cap (X b) := by
  cases b
  · exact mul_one _
  · exact one_mul _

lemma leaf_cap (b i X) : (leaf (b,i)).cap X = max (X b i i) 0 :=
  one_cap _ _ _

lemma wing_cap (b X) : (wing b).cap X = (X b).delta :=
  one_cap _ _ _

lemma pair_cap (m n X) : (pair m n).cap X = m.cap (X false) * n.cap (X true) := rfl

end Pattern

open Pattern

variable {L : ℝ}

@[implicit_reducible] def quad (hL : 0 < L) : Quad Ax where
  root := ⟨_,(root_point hL).tiny⟩
  leaf i := ⟨_,(leaf_curve hL i).tiny⟩
  reach _ := (subset_root _).le

variable {C : Stage} {M : MarkAlg}

/-- Capacity and injectivity facts at coordinate subfaces. -/
structure Chart (d : GDiag M Ax C) (hL : 0 < L) : Prop where
  cap (p : Pattern) (X : DWidth Ax) : (p.face L).cap (L • X) = L^4 * p.cap X
  inject (p : Pattern) {X} (hx : ∀ b, DiagOK (X b)) :
    Function.Injective (d.seval (quad hL).root (subset_root p).le (L • X))
  has : d.HasSections

/-! ## Varying a single color -/

def patch (b : Bool) (u v : Mat) : DWidth Ax := fun c => if c = b then u else v

variable {b : Bool} {u v : Mat} {d : GDiag M Ax C}

@[simp] lemma patch_here (b u v) : patch b u v b = u := ite_eq_left rfl

lemma patch_surj (b) (X : DWidth Ax) : patch b (X b) (X (!b)) = X := by
  funext c; cases b <;> cases c <;> rfl

lemma patch_ok (b) (hu : DiagOK u) (hv : DiagOK v) : ∀ c, DiagOK (patch b u v c) := by
  intro c; unfold patch; split <;> assumption

lemma patch_inc (L : ℝ) (b u v) (t : ℝ) (z : Mat) :
    L • patch b (u + t • z) v =
      L • patch b u v + t • (L • DWidth.single (ι := Ax) b z) := by
  funext c
  by_cases e : c = b
  · subst c; simp [smul_add, smul_comm L t]
  · simp [patch, e]

lemma patch_cont (L : ℝ) (b v) : Continuous (fun u => L • patch b u v) := by
  refine (continuous_const (y := L)).smul (show Continuous (fun u => patch b u v) from ?_)
  apply continuous_pi
  intro c
  by_cases e : c = b
  · subst c; simp; exact continuous_id
  · simp [patch, e]; exact continuous_const

private lemma test_profile (t : DTest Ax) (hd : d.Pencils) :
    DWidth.Profile (t.vol d) :=
  DWidth.profile_vol (t.op d) (t.deg_op d) (t.op_commute d) (t.pencil hd)

lemma convex_test (hL : 0 < L) (t : DTest Ax) (hd : d.Pencils) (b v) :
    LineConvex (fun u => t.vol d (L • patch b u v)) := by
  intro u x
  simp only [patch_inc]
  refine (test_profile t hd).convex _ fun c => ?_
  exact smul_nonneg hL.le (DWidth.single_nonneg (ι := Ax) (b := b) (Herm.outer_nonneg x) c)

lemma pair_test (hL : 0 < L) (t : DTest Ax) (hd : d.Pencils) :
    ConvexPair (fun u v => t.vol d (L • patch false u v)) := by
  have eq (u v) : patch false u v = patch true v u := by funext b; cases b <;> rfl
  exact
    { cont₁ := fun v => (test_profile t hd).continuous.comp (patch_cont L false v)
      cont₂ := fun u => by
        simp only [eq]
        exact (test_profile t hd).continuous.comp (patch_cont L true u)
      left := convex_test hL t hd false
      right := fun u => by simp only [eq]; exact convex_test hL t hd true u }

private lemma thin_wall (hu : Thin u) (b) :
    ∃ (w : DWall Ax) (r : ℝ), 0 < r ∧ DWidth.single (ι := Ax) b (1-u) = r • w.cost := by
  obtain ⟨c,x,hc,hx⟩ := hu.opp
  have hn : x ≠ 0 := by
    rintro rfl
    rw [show (fun i => ((0 : Fin 2 → ℚ) i : ℝ)) = 0 by ext; simp,
        Herm.outer_zero, smul_zero] at hx
    have ht := hu.trace
    rw [← sub_eq_zero.mp hx] at ht
    simp at ht
  obtain ⟨z,hz⟩ := Col.exists_col x hn
  have hp := (Rat.cast_pos (K := ℝ)).mpr (Col.content_pos hn)
  refine ⟨⟨b,z.wall 0⟩, c * (Col.content x : ℝ)^2, by positivity, ?_⟩
  have e : (fun i => (x i : ℝ)) = (Col.content x : ℝ) • z.vec ℝ := by
    funext i
    simpa using congrArg (Rat.cast (K := ℝ)) (congrFun hz.symm i)
  rw [hx, e, Herm.outer_smul, smul_smul, DWidth.single_smul]
  rfl

def halfway (u : Mat) := u + (1/2 : ℝ) • (1-u)

lemma Box.halfway (hu : Box u) : Box (Probe.halfway u) :=
  hu.between (by cash) (by cash)

lemma Thin.pencil (hu : Thin u) (hL : 0 < L) (M : MarkAlg) (b v) :
    ∃ a c : FLbl M Ax, a.Pencil c ∧
      L • patch b u v + a.deg = L • patch b (halfway u) v ∧
      L • patch b u v + c.deg = L • patch b (halfway u) v ∧
      L • patch b (halfway u) v + c.deg = L • patch b 1 v := by
  obtain ⟨w,r,hr,he⟩ := thin_wall hu b
  obtain ⟨z,hz⟩ := w.exists_alt
  have ht : 0 < (1/2)*(L*r) := by positivity
  refine ⟨_,_,.wall hz ht ht, ?_⟩
  rw [FLbl.deg_wall _ ht.le, FLbl.deg_wall _ ht.le, ← hz.cost, mul_smul, mul_smul, ← he]
  refine ⟨(patch_inc ..).symm,(patch_inc ..).symm,?_⟩
  rw [← patch_inc, halfway, add_assoc, ← add_smul, add_halves, one_smul, add_sub_cancel]

/-! ## Consequences of Chart -/

variable {hL : 0 < L} {k : C.Scalars Kalg} {m : ℝ} {X : DWidth Ax}

namespace Chart

lemma monic (hc : Chart d hL) (hx : ∀ b, DiagOK (X b)) :
    (quad hL).Monic d (L • X) := by
  intro i x y h
  have sur := (hc.has.eval_bijective_tiny ((quad hL).leaf i) (L • X)).2
  obtain ⟨x,rfl⟩ := sur x
  obtain ⟨y,rfl⟩ := sur y
  rw [d.res_eval_apply, d.res_eval_apply] at h
  exact congrArg _ (hc.inject (leaf i) hx h)

lemma cell_vol (hc : Chart d hL) (hd : d.Grid k m) (X) (p : Pattern)
    (hp : (p.face L).Tiny) :
    (d.cell ⟨p.face L,hp⟩ (L • X)).vol = m * L^4 * p.cap X := by
  rw [hd.vol, hc.cap, mul_assoc]

lemma score_le (hc : Chart d hL) (hd : d.Grid k m) {r : ℝ} (hr : 1 ≤ r)
    (hx : ∀ b i, X b i i ≤ r) :
    (quad hL).score.vol d (L • X) ≤ 6 * (m * L^4 * r) := by
  have h0 : 0 ≤ m * L^4 := mul_nonneg hd.nonneg (by positivity)
  apply Quad.score_le
  · refine (hc.cell_vol hd X root _).le.trans ?_
    rw [root_cap]; exact mul_le_mul_of_nonneg_left hr h0
  · rintro ⟨b,i⟩
    refine (hc.cell_vol hd X (leaf (b,i)) _).le.trans ?_
    rw [leaf_cap]
    exact mul_le_mul_of_nonneg_left (max_le (hx _ _) (zero_le_one.trans hr)) h0

lemma image_len (hc : Chart d hL) (hd : d.Grid k m) (hx : ∀ b, DiagOK (X b)) (b i) :
    len ((quad hL).image d (L • X) (b,i)) = m * L^4 * X b i i := by
  rw [Rooted.image_len _ (hc.monic hx)]
  refine (hc.cell_vol hd X (leaf (b,i)) _).trans ?_
  rw [leaf_cap, max_eq_left (hx b i).1]

local notation "T" h:arg b:arg => Rooted.star (Quad.two (quad h) (b,0) (b,1))

lemma two_le (hc : Chart d hL) (hd : d.Grid k m) (hx : ∀ b, DiagOK (X b)) (b : Bool) (i : Fin 2) :
    (T hL b).vol d (L • X) ≤ m * L^4 * X b i i := by
  rw [Quad.two_vol _ _ _ (hc.monic hx), ← hc.image_len hd hx b i]
  apply len_mono
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact inf_le_left
  · exact inf_le_right

variable {p : DPairing Ax}

lemma vol_wing (hc : Chart d hL) (ho : d.OrthoFull m p)
    (b v) (hu : Box u) :
    d.vol ((wing b).face L) (L • patch b u v) = m * L^4 * u.det := by
  rw [ho _ (wing_ortho hL b p) _, hc.cap, wing_cap, patch_here,
      Herm.delta_of_nonneg hu.1, mul_assoc]

lemma midpoint (hc : Chart d hL) (hd : d.Grid k m) (ho : d.OrthoFull m p)
    (b) (hu : Thin u) (hv : DiagOK v) :
    (T hL b).vol d (L • patch b u v) + m * L^4 ≤
      2 * (T hL b).vol d (L • patch b (halfway u) v) := by
  obtain ⟨a,c,hab,ha,hb,hl⟩ := hu.pencil hL M b v
  have du := patch_ok b hu.box.diagOK hv
  have dh := patch_ok b hu.box.halfway.diagOK hv
  have de := patch_ok b (Corner.box (.inr (.inl rfl))).diagOK hv
  rw [Quad.two_vol _ _ _ (hc.monic du), Quad.two_vol _ _ _ (hc.monic dh)]
  have h := (quad hL).intersection_pencil hd.pencil hab ha hb hl
    (i := (b,0)) (j := (b,1)) (leaf_le (wing_free b 0)) (leaf_le (wing_free b 1))
    (hc.inject _ du) (hc.inject _ dh) (hc.inject _ de)
  rw [hc.vol_wing ho b v hu.box.halfway, hc.vol_wing ho b v hu.box,
      hu.det, show (halfway u).det = 1/2 from hu.between_det _, mul_zero, zero_add,
      mul_left_comm (2 : ℝ), mul_one_div_cancel (by norm_num), mul_one] at h
  exact h

lemma thin_nonpos (hc : Chart d hL) (hd : d.Grid k m) (ho : d.OrthoFull m p)
    (b) (hu : Thin u) (hv : DiagOK v) :
    (T hL b).vol d (L • patch b u v) ≤ 0 := by
  refine (convex_test hL (T hL b) hd.pencil b v).thin ?_ hu (hc.midpoint hd ho b hu hv)
  intro A ha i
  simpa only [patch_here] using hc.two_le hd (patch_ok b ha hv) b i

variable [C.Strict]

lemma edge (hc : Chart d hL) (hd : d.Grid k m) (ho : d.OrthoFull m p)
    (hx : ∀ b, Corner (X b)) (b) :
    Edge (m * L^4) ((quad hL).image d (L • X) (b,0))
      ((quad hL).image d (L • X) (b,1)) (X b) := by
  have dx := fun b => (hx b).box.diagOK
  refine ⟨hx b,hc.image_len hd dx b 0,hc.image_len hd dx b 1,fun hu => ?_⟩
  have h := hc.thin_nonpos hd ho b hu (dx (!b))
  rw [patch_surj, Quad.two_vol _ _ _ (hc.monic dx)] at h
  symm
  refine eq_of_len_eq bot_le ?_
  exact le_antisymm (len_mono bot_le) (by rw [Obj.Cut.len_bot]; exact h)

lemma fourfold (hc : Chart d hL) (hd : d.Grid k m) (ho : d.OrthoFull m p)
    (hx : ∀ b, OpenBox (X b)) :
    (quad hL).star.vol d (L • X) ≤ m * L^4 * ((X false).det * (X true).det) := by
  nth_rw 1 [← patch_surj false X]
  refine (pair_test hL (quad hL).star hd.pencil).le_fourfold (hx _) (hx _) ?_
  intro x y hx hy
  have h : ∀ b, Corner (patch false x y b) := by rintro (_|_); exact hx; exact hy
  rw [Quad.star_vol _ (hc.monic fun b => (h b).box.diagOK)]
  exact fourfold_le (hc.edge hd ho h false) (hc.edge hd ho h true)

lemma upper (hc : Chart d hL) (hd : d.Grid k m) (ho : d.OrthoFull m p)
    (hx : ∀ b, OpenBox (X b)) :
    (quad hL).score.vol d (L • X) + ((quad hL).two (false,0) (true,0)).star.vol d (L • X) ≤
      m * L^4 * (charge (X false) (X true) + X false 0 0 * X true 0 0) := by
  nth_rw 1 2 [← patch_surj false X]
  refine ((pair_test hL _ hd.pencil).add (pair_test hL _ hd.pencil)).le_charge (hx _) (hx _) ?_
  intro x y hx hy
  have h : ∀ b, Corner (patch false x y b) := by rintro (_|_); exact hx; exact hy
  have hm := hc.monic fun b => (h b).box.diagOK
  rw [Quad.score_vol _ hm, Quad.two_vol _ _ _ hm]
  exact sol_corner (hc.edge hd ho h false) (hc.edge hd ho h true)

lemma lower (hc : Chart d hL) (hd : d.Grid k m) (hf : ∀ f, d.FullAt m f)
    (hx : ∀ b, OpenBox (X b)) :
    m * L^4 * charge (X false) (X true) ≤ (quad hL).score.vol d (L • X) := by
  let Y (p : Pattern) := (d.seval (quad hL).root (subset_root p).le (L • X)).range
  have dx := fun b => (hx b).box.diagOK
  have incl (p : Pattern) {i} (hi : p.free i) : Y p ≤ (quad hL).image d (L • X) i :=
    Rooted.seval_le _ (leaf_le hi)
  have e a b : len (Y (pair a b)) = m * L^4 * (a.cap (X false) * b.cap (X true)) := by
    unfold Y
    rw [seval_len (hc.inject _ dx), hf _ _, hc.cap, pair_cap, mul_assoc]
  have ec b i : (Mask.curve i).cap (X b) = X b i i := max_eq_left (dx b i).1
  have ep b : Mask.plane.cap (X b) = (X b).det := (hx b).1.delta
  rw [Quad.score_vol _ (hc.monic dx)]
  apply charge_le
  · rw [← ec, ← ec, ← e]
    exact len_mono (le_inf (incl _ rfl) (incl _ rfl))
  · rw [← ep, ← ec, ← e]
    exact len_mono (le_inf (le_inf (incl _ rfl) (incl _ rfl)) (incl _ rfl))
  · rw [← ec, ← ep, ← e]
    exact len_mono (le_inf (le_inf (incl _ rfl) (incl _ rfl)) (incl _ rfl))
  · rw [← Quad.star_vol _ (hc.monic dx)]
    exact hc.fourfold hd (p := 0) (fun f _ => hf f) hx

end Chart
end OAI.NumberTheory.BSD.C05.Probe
