module
public import OAI.NumberTheory.BSD.C11.C.Axis.API
public import OAI.NumberTheory.BSD.C11.C.Axis.Extraction
public import OAI.NumberTheory.BSD.C11.C.Axis.Chord
public import OAI.NumberTheory.BSD.C11.C.Axis.Reads

/-!
# Coordinate readings

Auxiliary curve coordinates give the frame for reconstruction.
Also, in a gauged fiber with invertible z(q), compute readings of
coordinate sections and θ-monomials.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Axis
open ShaFiniteness Stage AG AuxGeom
open scoped AuxFast

open Action

variable {X : Shape} {C : Stage} {W : C.Obj}

section

variable [Tors.PtAPI] [Curve.CoordAPI]

lemma z_one {r : Tors} (h : r ≠ 0) :
    Curve.Z auxCurve r.pt = 1 :=
  zeta_one (by simpa using Tors.pt_injective.ne h)

lemma cubic {r : Tors} (h : r ≠ 0) :
    (Curve.Y auxCurve r.pt : Kalg) ^ 2 = Curve.X auxCurve r.pt ^ 3 - Curve.X auxCurve r.pt := by
  rw [(Curve.coord _).equation, z_one h, auxCurve_a, auxCurve_b]
  simp [sub_eq_add_neg]

variable [Curve.NegAPI]

def p : Frame Kalg where
  z r := Curve.Z auxCurve r.pt
  x r := Curve.X auxCurve r.pt
  y r := Curve.Y auxCurve r.pt
  z_zero := by rw [map_zero, Curve.CoordAPI.Z_zero]
  x_zero := by rw [map_zero, Curve.CoordAPI.X_zero]
  y_zero := by rw [map_zero, Curve.CoordAPI.Y_zero]
  z_eq_one := z_one
  cubic := cubic
  x_neg r := by rw [map_neg, Curve.X_neg]
  y_neg {r} h := by rw [map_neg, (Curve.coords_neg_unit (by rw [z_one h]; exact isUnit_one)).2.2]
  fiber {r s} hr hs hx := by
    have sq : (Curve.Y auxCurve r.pt : Kalg) ^ 2 = Curve.Y auxCurve s.pt ^ 2 := by
      rw [cubic hr, cubic hs, hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · left
      exact Tors.pt_injective (Curve.ext ((z_one hr).trans (z_one hs).symm) hx e)
    · right
      apply Tors.pt_injective
      rw [map_neg]
      have neg := Curve.coords_neg_unit (p := s.pt) (by rw [z_one hs]; exact isUnit_one)
      exact Curve.ext (by rw [neg.1, z_one hr, z_one hs]) (hx.trans neg.2.1.symm)
        (e.trans neg.2.2.symm)

variable [Curve.ThetaAPI]

lemma pz_mem : p.z ∈ Γ ((1 : ℕ) • θ .id) := by
  rw [one_smul]; exact zeta_mem _

lemma px_mem : p.x ∈ Γ ((2 : ℕ) • θ .id) :=
  ΓOn.mem (section_xVal _) _

lemma py_mem : p.y ∈ Γ ((3 : ℕ) • θ .id) :=
  ΓOn.mem (section_yVal _) _

lemma zetaVal_const (r : Tors) :
    zetaVal (X := X) (.const r.pt) = algebraMap Kalg _ (p.z r) :=
  (rigid_θ .id).val_const r.pt (section_zetaVal _)

lemma xVal_const (r : Tors) :
    xVal (X := X) (.const r.pt) = algebraMap Kalg _ (p.x r) :=
  ((rigid_θ .id).nsmul 2).val_const r.pt (section_xVal _)

lemma yVal_const (r : Tors) :
    yVal (X := X) (.const r.pt) = algebraMap Kalg _ (p.y r) :=
  ((rigid_θ .id).nsmul 3).val_const r.pt (section_yVal _)

lemma AxisCodes.good [Action C Kalg] {B : ℕ} {c : Codes W}
    (h : AxisCodes scalars B c) : Good p B c where
  mds := h.mds
  scalar hn _ hf a := h.mul hn (d := 0) (s := fun _ => a)
    (by rw [zero_smul]; exact ΓOn.const _ _) hf
  z hn _ hf := h.mul hn pz_mem hf
  x hn _ hf := h.mul hn px_mem hf
  y hn _ hf := h.mul hn py_mem hf
  adm := h.admissible

end

variable {L : Line X.sp}

section

variable (F : LexMod X.chart C) (g : F.sec L ≅ₒ W) (q : Map X M)

/-- Reading of a section of weight m, denominator z(q)ᵐ. -/
def eval (m : ℕ) (s : Val X.sp) : W.End :=
  g.conj (F.ratio s (zetaVal q ^ m) L.vb)

abbrev evalX := eval F g q 2 (xVal q)
abbrev evalY := eval F g q 3 (yVal q)

end

variable {F : LexMod X.chart C} {q : Map X M}
variable (g : F.sec L ≅ₒ W)
variable (hz : F.RegularUnit (θ q) (zetaVal q))
include hz

lemma reads_eval {m : ℕ} {s} (hs : (m • θ q).Section s) :
    Reads F g g s (zetaVal q ^ m) (eval F g q m s) :=
  Reads.ratio g (hz.pow m) hs

lemma eval_zeta (m : ℕ) :
    eval F g q m (zetaVal q ^ m) = 1 := by
  rw [eval, (hz.pow m).ratio_self, map_one]

lemma eval_mul {m n : ℕ} {s t} (hs : (m • θ q).Section s) (ht : (n • θ q).Section t) :
    eval F g q (m+n) (s * t) = eval F g q m s * eval F g q n t := by
  unfold eval
  rw [pow_add, (hz.pow m).ratio_mul hs (hz.pow n) ht, map_mul]

lemma eval_pow {m : ℕ} {s} (hs : (m • θ q).Section s) (n : ℕ) :
    eval F g q (m*n) (s ^ n) = eval F g q m s ^ n := by
  unfold eval
  rw [pow_mul, (hz.pow m).ratio_pow hs, map_pow]

lemma eval_add {m : ℕ} {s t} (hs : (m • θ q).Section s) (ht : (m • θ q).Section t) :
    eval F g q m (s + t) = eval F g q m s + eval F g q m t := by
  unfold eval
  rw [(hz.pow m).ratio_add hs ht, map_add]

lemma eval_zero (m : ℕ) : eval F g q m 0 = 0 := by
  rw [eval, (hz.pow m).ratio_zero, map_zero]

lemma eval_sub {m : ℕ} {s t} (hs : (m • θ q).Section s) (ht : (m • θ q).Section t) :
    eval F g q m (s - t) = eval F g q m s - eval F g q m t := by
  unfold eval
  rw [(hz.pow m).ratio_sub hs ht, map_sub]

variable [Action C Kalg] (hl : F.IsLinear (scalars (K := Kalg)))
include hl

lemma eval_smul {m : ℕ} {s} (hs : (m • θ q).Section s) (a : Kalg) :
    eval F g q m (a • s) = algebraMap Kalg _ a * eval F g q m s := by
  unfold eval
  have eq : g.conj (scalars.map _ a) = algebraMap Kalg _ a :=
    Obj.Iso.conj_eq_iff.mpr (scalars.comm _ _)
  rw [(hz.pow m).ratio_smul hs hl, map_mul, eq]

section

variable [Tors.PtAPI] [Curve.CoordAPI] [Curve.NegAPI] [Curve.ThetaAPI]

lemma eval_dx (r : Tors) :
    eval F g q 2 (dx (.const r.pt) q) =
      algebraMap Kalg _ (p.x r) - algebraMap Kalg _ (p.z r ^ 2) * evalX F g q := by
  have h := (hz.pow 2).isSection
  rw [dx, xVal_const, zetaVal_const, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def,
    eval_sub g hz (h.smul _) ((section_xVal _).smul _),
    eval_smul g hz hl h, eval_smul g hz hl (section_xVal _),
    eval_zeta g hz, mul_one]

lemma eval_dy (r : Tors) :
    eval F g q 3 (dy (.const r.pt) q) =
      algebraMap Kalg _ (p.y r) - algebraMap Kalg _ (p.z r ^ 3) * evalY F g q := by
  have h := (hz.pow 3).isSection
  rw [dy, yVal_const, zetaVal_const, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def,
    eval_sub g hz (h.smul _) ((section_yVal _).smul _),
    eval_smul g hz hl h, eval_smul g hz hl (section_yVal _),
    eval_zeta g hz, mul_one]

end

open RankCircuits.EC (Weight xpow ypow)

lemma eval_mem [Basic] [AuxGeom.Good X] [Curve.MonomialAPI] [Curve.ThetaAPI]
    (S : Subring W.End) (scalar : ∀ a, algebraMap Kalg _ a ∈ S)
    (hq : SplitAdd q) (hx : evalX F g q ∈ S) (hy : evalY F g q ∈ S)
    {m : ℕ} {s} (hs : (m • θ q).Section s) :
    eval F g q m s ∈ S := by
  let P (n : ℕ) (s : Val X.sp) := (n • θ q).Section s ∧ eval F g q n s ∈ S
  have mul {n n' s t} (hs : P n s) (ht : P n' t) : P (n+n') (s*t) := by
    refine ⟨by rw [add_smul]; exact hs.1.mul ht.1, ?_⟩
    rw [eval_mul g hz hs.1 ht.1]
    exact S.mul_mem hs.2 ht.2
  have smul {n s} (a : Kalg) (hs : P n s) : P n (a • s) := by
    refine ⟨hs.1.smul a, ?_⟩
    rw [eval_smul g hz hl hs.1]
    exact S.mul_mem (scalar a) hs.2
  have power {n s} (hs : P n s) (e) : P (n*e) (s ^ e) := by
    refine ⟨by rw [mul_comm, mul_smul]; exact hs.1.pow e, ?_⟩
    rw [eval_pow g hz hs.1]
    exact S.pow_mem hs.2 _
  have z (n) : P n (zetaVal q ^ n) :=
    ⟨(hz.pow n).isSection, by rw [eval_zeta g hz]; exact S.one_mem⟩

  have x : P 2 (xVal q) := ⟨section_xVal q, hx⟩
  have y : P 3 (yVal q) := ⟨section_yVal q, hy⟩
  suffices P m s from this.2
  obtain ⟨c, e⟩ := theta_expand hq hs
  rw [e]
  refine Finset.sum_induction _ (P m) ?_ ?_ ?_
  · intro s t hs ht
    refine ⟨hs.1.add ht.1, ?_⟩
    rw [eval_add g hz hs.1 ht.1]
    exact S.add_mem hs.2 ht.2
  · exact ⟨Line.section_zero _, by rw [eval_zero g hz]; exact S.zero_mem⟩
  · intro i _
    obtain ⟨le, ne⟩ := RankCircuits.EC.mem_weights.mp i.property
    have h := mul (mul (z (m - i)) (power x (xpow i))) (power y (ypow i))
    rw [add_assoc, RankCircuits.EC.weight_eq ne, Nat.sub_add_cancel le] at h
    exact smul _ h

end OAI.NumberTheory.BSD.C11.Axis
