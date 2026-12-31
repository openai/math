module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Press
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Compare

/-!
# Press back out of the spare dimension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def Large (t : Weight) (x y : ℕ) (p : Seam K) (B : Box (Pole K)) : Prop :=
  4*p.mass ≤ (t.atBox B).w x ∧ 4*p.flip.mass ≤ (t.atBox B).w y
end

def priceTag {P : Type*} [AddCommGroup P] [Fuel P] (t : Weight) (x y z : ℕ)
    (q : Term (Box P)) (e : ℝ) :=
  t.w z * q.charge (fun B => err e ((t.atBox B).w x) ((t.atBox B).w y)
    ((t.atBox B).coeff {y,z,x}))

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
namespace Booth
variable {R : Rates K} {t : Weight} {W : Box (Pole K) → L}
  {p : Seam K} {e m : ℝ} {A S : Pole K} {F : Profile K} {x y z : ℕ}
  (b : Booth R t W x y z p e m A S F)
variable {B : Box (Pole K)} {r s : ℝ}

omit [OrderBot L] [Valley L] in
private theorem room (h : Large t x y p B) {Z C : Pole K}
    (w : t.w z + mass Z = p.mass + m) (wc : mass C = p.flip.mass) :
    b.Height (put (boost B x y A C) z Z) ((t.atBox B).w x) ((t.atBox B).w y) := by
  refine ⟨?_, ?_, by rwa [w_put], h.1, by linarith [h.2,b.b,b.pos]⟩
  · rw [boost_cut,put,t.w_away b.zx,t.w_away b.xy.symm,t.w_cut,map_neg,b.widthA,
      sub_neg_eq_add]
  · rw [boost_cut,put,t.w_away b.zy,t.w_cut,t.w_away b.xy,map_neg,wc,sub_neg_eq_add]

variable [Fine K] [HaveEdgeGeometry]

include b

theorem flatten {D G I C : Pole K} (c : Token p e m D G I)
    (q : Term (Box (Pole K))) (nn : 0 ≤ t.w z) (wc : mass C = p.flip.mass)
    (h : ∀ B ∈ q.vars, B z = 0 ∧ Large t x y p B ∧ Receipt R p e ((t.atBox B).w y) S F) :
    |rk (q.eval (fun B => soak W x y p (boost B x y A C))) -
      rk (q.eval (fun B => W (cut B y (D-C))))| ≤ priceTag t x y z q e := by
  obtain ⟨Z,w⟩ := money_eq (P := Pole K) (p.mass + m - t.w z)
  have w' : t.w z + mass Z = p.mass + m := by rw [w,add_sub_cancel]
  let H B := boost B x y A C
  obtain ⟨T,le⟩ := (q.finite.image H).bddAbove
  have cmp := b.compare c q (C := put T z Z) (by rwa [w_put])
    (B := fun B => put (H B) z Z)
    (k := fun B => (t.atBox B).coeff {y,z,x})
    (fun B hB =>
      ⟨room b (h B hB).2.1 w' wc, (h B hB).2.2,
      by unfold H; rw [put,t.coeff_cut (by simp),boost_cut,t.coeff_cut (by simp),t.coeff_cut (by simp)],
      put_mono (le (Set.mem_image_of_mem H hB)) le_rfl⟩)
  simp only [U,H,N,put_erase b.toAx,put_cut] at cmp
  have pos := b.disc.pos
  have right := b.rect.press q (z := z) (Z := Z-G) (B := fun B => cut B y (D-C))
    (fun B hb => by rw [cut_away b.zy.symm,(h B hb).1]) nn
    (by rw [map_sub,c.g]; linarith) pos.le
  have dz := t.drench_other b.zx b.zy p
  have left := (b.price.soak_rect b.xy b.hush).press q (z := z) (Z := Z-A) (B := H)
    (fun B hb => (boost_z b.toAx ..).trans (h B hb).1) (by rwa [dz])
    (by rw [dz,map_sub,b.widthA]; linarith) pos.le
  rw [dz] at left
  apply (mul_le_mul_iff_right₀ pos).mp
  unfold H at left
  have abs_m (r) : m * |r| = |m*r| := by rw [abs_mul,abs_of_pos pos]
  rw [abs_m,mul_sub,← right,← left,← mul_sub,
    abs_mul,abs_of_nonneg nn,priceTag,mul_left_comm m]
  exact mul_le_mul_of_nonneg_left cmp nn

end Booth
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
