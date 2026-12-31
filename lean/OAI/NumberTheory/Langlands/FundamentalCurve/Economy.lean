module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.LinearAlgebra.Langlands.BinaryPolar
import OAI.NumberTheory.Langlands.SubobjectMayerVietoris
import OAI.NumberTheory.Langlands.AFBasic
import OAI.CategoryTheory.Langlands.TensorRightExactness
import Mathlib.Tactic.FieldSimp

/-!
# Spectator by binary polarization

A numerical criterion. A cost function on bundles that is controlled under
short exact sequences, and scales on tensoring with a wire,
must be proportional to rank on every saturated interval of such a wire.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- A cost controlled by rank. -/
structure Economy (a : R.C → ℝ) (M : ℝ) : Prop where
  nonneg (X) [IsBundle X] : 0 ≤ a X
  bound (X) [IsBundle X] : a X ≤ M * R.rk X
  iso {X Y} [IsBundle X] [IsBundle Y] : IsoA X Y → a X = a Y
  add (X Y) [IsBundle X] [IsBundle Y] : a (bip X Y) = a X + a Y
  short {X Y Z} [IsBundle X] [IsBundle Y] [IsBundle Z]
    {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g →
    a Y ≤ a X + a Z ∧ a X ≤ a Y + M * R.rk Z ∧ a Z ≤ a Y + M * R.rk X

/-- Scaling on tensoring with this fixed bundle. -/
def Scaler (a : R.C → ℝ) (Y : R.C) : Prop :=
  ∀ X, ∀ [IsBundle X], a (X ⊗ₒ Y) = a X * R.rk Y

namespace Economy

open CategoryTheory.Langlands LinearAlgebra.Langlands

noncomputable section

private theorem polar (P : ℝ → ℝ → ℝ → Prop) (B : ℝ)
    (bounds : ∀ {n k z}, P n k z → 0 ≤ k ∧ k ≤ n ∧ z ≤ B*k ∧ z ≤ B*(n-k))
    (step : ∀ {n k z}, P n k z → ∃ x y, P (n*n) (k*k) x ∧
      P (n*n) (n*k+n*k-k*k) y ∧ n*z+n*z ≤ x+y)
    {n k z} (h : P n k z) :
    z ≤ 0 := by
  rcases (bounds h).1.eq_or_lt with e | e
  · simpa [← e] using (bounds h).2.2.1
  have pos := e.trans_le (bounds h).2.1
  have bp : BinaryPolar (fun p r => ∃ n, 0 < n ∧ P n (p*n) (-r*n)) := by
    constructor
    · rintro p r ⟨_,pn,t⟩
      exact nonneg_of_mul_nonneg_left (bounds t).1 pn
    · rintro p r ⟨_,pn,t⟩
      exact le_of_mul_le_mul_right ((bounds t).2.1.trans_eq (one_mul _).symm) pn
    · rintro p r ⟨n,pn,t⟩
      obtain ⟨x,y,tx,ty,c⟩ := step t
      have pp := mul_pos pn pn
      refine ⟨-(x/(n*n)), -(y/(n*n)), ⟨_,pp,?_⟩, ⟨_,pp,?_⟩, ?_⟩
      · rw [neg_neg,div_mul_cancel₀ _ pp.ne']
        convert tx using 1; ring
      · rw [neg_neg,div_mul_cancel₀ _ pp.ne']
        convert ty using 1; ring
      · rw [← neg_div,← neg_div,← add_div]
        apply (div_le_iff₀ pp).mpr
        linarith only [c]
  suffices 0 ≤ -(z/n) by
    simpa using (div_le_iff₀ pos).mp (neg_nonneg.mp this)
  refine bp.cost_nonneg (M := B) (N := B) (p₀ := k/n) ?_ ?_ ⟨_,pos,?_⟩
  · rintro p r ⟨_,pn,t⟩
    exact le_of_mul_le_mul_right ((bounds t).2.2.1.trans_eq (mul_assoc ..).symm) pn
  · rintro p r ⟨_,pn,t⟩
    exact le_of_mul_le_mul_right ((bounds t).2.2.2.trans_eq (by ring)) pn
  · rwa [neg_neg,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne']

private def d (a : R.C → ℝ) (X : R.C) : ℝ :=
  a X - a (tUnit R.C) * R.rk X

variable {a : R.C → ℝ} {M : ℝ} (h : Economy a M)
variable {X Y Z : R.C}
include h

private theorem d_iso [IsBundle X] [IsBundle Y] (e : IsoA X Y) : d a X = d a Y := by
  simp only [d,h.iso e,R.rk_iso e]

private theorem d_add [IsBundle X] [IsBundle Y] :
    d a (bip X Y) = d a X + d a Y := by
  rw [d,d,d,h.add,R.rk_bip]
  ring

private theorem d_short [IsBundle X] [IsBundle Y] [IsBundle Z]
    {f : Mor X Y} {g : Mor Y Z} (e : ShortExactA f g) :
    d a Y ≤ d a X + d a Z := by
  rw [d,d,d,R.rk_exact e]
  linarith only [(h.short e).1]

omit h in
private theorem d_mul [IsBundle X] (s : Scaler a Y) :
    d a (X ⊗ₒ Y) = d a X * R.rk Y := by
  rw [d,d,s,R.rk_tensor]
  ring

private theorem d_eq [IsBundle Y] (s : Scaler a Y) : d a Y = 0 :=
  sub_eq_zero.mpr ((h.iso (tLUnit Y)).symm.trans (s _))

theorem scaler_tensor [IsBundle X] [IsBundle Y] (r : Scaler a X) (s : Scaler a Y) :
    Scaler a (X ⊗ₒ Y) := by
  intro Z i
  rw [← h.iso (tAssoc ..),s,r,R.rk_tensor,mul_assoc]

private def event (a : R.C → ℝ) (n k z : ℝ) : Prop :=
  ∃ (X Y Z : R.C) (_ : IsBundle X) (_ : IsBundle Y) (_ : IsBundle Z)
    (f : Mor X Y) (g : Mor Y Z),
    Scaler a Y ∧ ShortExactA f g ∧ n = R.rk Y ∧ k = R.rk X ∧ z = max (d a X) (d a Z)


private theorem bounds {n k z} (p : event a n k z) :
    0 ≤ k ∧ k ≤ n ∧ z ≤ (M + a (tUnit R.C)) * k ∧ z ≤ (M + a (tUnit R.C)) * (n-k) := by
  obtain ⟨X,Y,Z,ix,iy,iz,_,_,s,e,rfl,rfl,rfl⟩ := p
  obtain ⟨-,u,v⟩ := h.short e
  have eq := h.d_eq s
  unfold d at eq ⊢
  rw [R.rk_exact e] at eq ⊢
  rw [add_sub_cancel_left]
  have wx := mul_nonneg (h.nonneg (tUnit R.C)) (R.rk_nonneg X)
  have wz := mul_nonneg (h.nonneg (tUnit R.C)) (R.rk_nonneg Z)
  exact ⟨R.rk_nonneg _,le_add_of_nonneg_right (R.rk_nonneg _),
    max_le (by linarith only [h.bound X,wx]) (by linarith only [v,eq]),
    max_le (by linarith only [u,eq]) (by linarith only [h.bound Z,wz])⟩

omit h in
private theorem event_sb {T : R.C} [IsBundle T] (s : Scaler a T) (W : Sb T)
    [IsBundle W.quot] {n k} (rn : R.rk T = n) (rk : R.rk W.obj = k) :
    event a n k (max (d a W.obj) (d a W.quot)) :=
  ⟨_,_,_,inferInstance,inferInstance,inferInstance,_,_,s,W.short,rn.symm,rk.symm,rfl⟩

private theorem grid {n k a₀ a₁ : ℝ} {T : R.C} [IsBundle T]
    (s : Scaler a T) (rt : R.rk T = n*n)
    (U V : Sb T) [IsBundle U.quot] [IsBundle V.quot] [IsBundle (U ⊔ V).quot]
    (ru : R.rk U.obj = k*n) (rv : R.rk V.obj = k*n)
    (rq : R.rk (U ⊔ V).quot = (n-k)*(n-k))
    (uo : d a U.obj = a₀*n) (vo : d a V.obj = a₀*n)
    (uq : d a U.quot = a₁*n) (vq : d a V.quot = a₁*n) :
    ∃ x y, event a (n*n) (k*k) x ∧ event a (n*n) (n*k+n*k-k*k) y ∧
      n*max a₀ a₁ + n*max a₀ a₁ ≤ x+y := by
  obtain ⟨_,_,e⟩ := U.mayer_obj V
  obtain ⟨_,_,f⟩ := U.mayer_quot V
  have : IsBundle (U ⊓ V).quot := IsBundle.of_monic f.monic
  have t := R.rk_exact (U ⊔ V).short
  rw [rt,rq] at t
  have u := R.rk_exact e
  rw [R.rk_bip,ru,rv] at u
  refine ⟨_,_,event_sb s (U ⊓ V) rt (by linarith only [t,u]),
    event_sb s (U ⊔ V) rt (by linarith only [t]),?_⟩
  rw [mul_comm n]
  rcases max_choice a₀ a₁ with b|b
  · rw [b]
    have g := h.d_short e
    rw [h.d_add,uo,vo] at g
    exact g.trans (add_le_add (le_max_left ..) (le_max_left ..))
  · rw [b]
    have g := h.d_short f
    rw [h.d_add,uq,vq] at g
    exact g.trans (add_le_add (le_max_right ..) (le_max_right ..))

private theorem step {n k z} (p : event a n k z) :
    ∃ x y, event a (n*n) (k*k) x ∧ event a (n*n) (n*k+n*k-k*k) y ∧
      n*z+n*z ≤ x+y := by
  obtain ⟨X,Y,Z,ix,iy,iz,f,g,s,e,rfl,rfl,rfl⟩ := p
  let U := (f ▷ₐ Y).range
  let V := (Y ◁ₐ f).range
  have eu : ShortExactA (f ▷ₐ Y) (g ▷ₐ Y) := R.exact_right Y e
  have ev : ShortExactA (Y ◁ₐ f) (Y ◁ₐ g) := R.exact_left Y e
  let u := U.incl_monic.iso eu.monic U.range_incl
  let v := V.incl_monic.iso ev.monic V.range_incl
  let r := U.proj_epic.iso eu.epic (U.ker_proj.trans eu.exact.range)
  let t := V.proj_epic.iso ev.epic (V.ker_proj.trans ev.exact.range)
  obtain ⟨ex,ep⟩ := exact_desc_tensor R.rightExact_left R.rightExact_right
    e.exact e.epic e.exact e.epic
  let w := (U ⊔ V).proj_epic.iso ep (by rw [Sb.ker_proj,← ex.range,bip.range_desc])
  let := IsBundle.of_iso r
  let := IsBundle.of_iso t
  let := IsBundle.of_iso w
  apply h.grid (h.scaler_tensor s s) (R.rk_tensor Y Y) U V
  · rw [R.rk_iso u,R.rk_tensor]
  · rw [R.rk_iso v,R.rk_tensor,mul_comm]
  · rw [R.rk_iso w,R.rk_tensor,R.rk_exact e,add_sub_cancel_left]
  · rw [h.d_iso u,d_mul s]
  · rw [h.d_iso v,h.d_iso (tBraid Y X),d_mul s]
  · rw [h.d_iso r,d_mul s]
  · rw [h.d_iso t,h.d_iso (tBraid Y Z),d_mul s]

variable [IsBundle X] [IsBundle Y] [IsBundle Z]

private theorem d_zero (s : Scaler a Y) {f : Mor X Y} {g : Mor Y Z}
    (e : ShortExactA f g) : d a X = 0 ∧ d a Z = 0 := by
  have p : event a _ _ _ := ⟨_,_,_,inferInstance,inferInstance,inferInstance,
    f,g,s,e,rfl,rfl,rfl⟩
  obtain ⟨u,v⟩ := max_le_iff.mp (polar _ _ h.bounds h.step p)
  constructor <;> linarith only [u,v,h.d_eq s,h.d_short e]

/-- On any interval of a scaling wire, cost is proportional to rank. -/
theorem interval (s : Scaler a Y) {f : Mor X Y} {g : Mor Y Z}
    (e : ShortExactA f g) {I : R.C} [IsBundle I] {q : Mor X I} (hq : q.Epic) :
    a I = a (tUnit R.C) * R.rk I := by
  obtain ⟨u,v⟩ := h.d_zero s e
  obtain ⟨J,p,_,sq,-,row,k⟩ := e.exists_push q
  have : IsBundle J := IsBundle.of_exact row
  let l := bip.inl ≫ₐ p
  have sl : ShortExactA l.ker.incl l := ⟨l.ker.incl_monic,l.exact_ker,k hq⟩
  have w := (h.d_zero s sl).2
  have t := h.d_short sq
  rw [h.d_add] at t
  have : d a I = 0 := by linarith only [t,h.d_short row,h.d_eq s,u,v,w]
  exact sub_eq_zero.mp this

end
end Economy
end OAI.NumberTheory.Langlands.FundamentalCurve
