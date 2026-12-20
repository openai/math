module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Roof
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Central

/-!
# Lines

`W.Line L` means a form over the generic unit, not necessarily
invertible. Such a factor commutes strictly with all objects.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {L M A B : W.C.Ob}

@[simp, wt] theorem line_one (W : Coh) [W.Strict] : W.Line 1 :=
  ⟨W.bundle_one, W.η.ob_one⟩

namespace Line

@[wt] theorem mul [W.Strict] (h : W.Line L) (k : W.Line M) : W.Line (L * M) := by
  refine ⟨h.bundle.mul k.bundle, ?_⟩
  rwₒ [W.η.ob_mul, h.eta, k.eta, one_mul]

theorem r (h : W.Line L) : W.r L = 1 := by
  rw [Coh.r, h.eta, rk_one]

theorem r_pos (h : W.Line L) : 0 < W.r L :=
  h.r.symm ▸ (zero_lt_one : (0 : ℝ) < 1)

theorem r_mul (h : W.Line L) (A) : W.r (L * A) = W.r A := by
  rw [W.r_mul, h.r, one_mul]

theorem d_mul (h : W.Line L) (A) :
    W.d (L * A) = W.d A + W.d L * W.r A := by
  rw [W.d_mul h.bundle, h.r, one_mul]

theorem charge_full_mul (h : W.Line L) {U} (u : U ≤ A.full) :
    W.charge (L.full * U) = W.charge U + W.d L * len (W.η.cut U) := by
  rw [W.charge_full_mul h.bundle u, h.r, one_mul]

theorem bundle_mul (h : W.Line L) : W.Bundle (L * A) ↔ W.Bundle A :=
  ⟨fun b => b.of_mul_right h.r_pos, h.bundle.mul⟩

theorem tor_mul (h : W.Line L) : W.Tor (L * A) ↔ W.Tor A := by
  simp only [Tor, h.r_mul]

variable [W.Strict]

theorem eta_ob (h : W.Line L) (A) :
    W.η.ob (L * A) = W.η.ob A := by
  rwₒ [W.η.ob_mul, h.eta, one_mul]

theorem eta_arr (h : W.Line L) (f : W.C.Arr) :
    W.η.arr (L.id * f) = W.η.arr f := by
  rwₒ [W.η.arr_mul, W.η.arr_idT, h.eta, id_one, one_mul]

theorem eta_cut (h : W.Line L) (U : W.C.Cut) :
    W.η.cut (L.full * U) = W.η.cut U := by
  rw [W.η.cut_mul, W.η.cut_fullT, h.eta, full_one, one_mul]

theorem isom (h : W.Line L) {f} (i : W.Isom A B f) :
    W.Isom (L * A) (L * B) f := by
  have p := (W.isom_id h.bundle).mul i
  rwa [h.eta, id_one, one_mul] at p

theorem integral (h : W.Line L) {f} (i : W.Integral A B f) :
    W.Integral (L * A) (L * B) f := by
  have p := (W.integral_id h.bundle).mul i
  rwa [h.eta, id_one, one_mul] at p

theorem lift_mul (h : W.Line L) {f} (i : W.Integral A B f) :
    W.lift (L * A) (L * B) f = L.id * W.lift A B f := by
  have p := (W.integral_id h.bundle).lift_mul i
  rwa [W.lift_id h.bundle, h.eta, id_one, one_mul] at p

theorem below (h : W.Line L) (i : W.Below A B) : W.Below (L * A) (L * B) :=
  h.bundle.below.mul i

theorem incl_mul (h : W.Line L) (i : W.Below A B) :
    W.incl (L * A) (L * B) = L.id * W.incl A B := by
  rw [h.bundle.below.incl_mul i, W.incl_self h.bundle]

end Line

theorem Below.line (h : W.Below A B) : W.Line A ↔ W.Line B :=
  ⟨fun l => ⟨h.right, h.eta.symm.trans l.eta⟩, fun l => ⟨h.left, h.eta.trans l.eta⟩⟩

variable [W.Strict]

/-- If generically apart and also the roof domains are apart, then apart. -/
theorem apart_of_roof_apart
    (g : (W.η.ob A).Apart (W.η.ob B))
    (k : (W.roof A).src.Apart (W.roof B).src) :
    A.Apart B := by
  unfold Apart
  refine W.compare (swap_on ..) (iso_swap ..) ?_ fun n => ?_
  · rwₒ [W.η.arr_swap, g.swap, W.η.ob_mul]
  · have n' : ¬ W.Bundle (B*A) := by
      rw [← W.bundle_iso (swap_on A B) (iso_swap ..)]
      exact n
    rw [W.roof_mul n, W.roof_mul n',
      swap_nat_of_tgt (W.roof_tgt _) (W.roof_tgt _),
      k.swap, k.eq, comp_id (src_mul ..)]

namespace Line

theorem central (h : W.Line L) : L.Central := by
  intro X
  apply apart_of_roof_apart
  · rw [h.eta]
    exact one_apart _
  · rw [W.roof_id h.bundle, src_id]
    apply h.bundle.apart (W.roof_src _)
    rw [h.eta]
    exact one_apart _

theorem roof_mul (h : W.Line L) (X) :
    W.roof (L * X) = L.id * W.roof X := by
  by_cases b : W.Bundle (L * X)
  · rw [W.roof_id b, W.roof_id (h.bundle_mul.mp b), id_mul]
  · rw [W.roof_mul b, W.roof_id h.bundle]

end Line

end OAI.NumberTheory.BSD.RADCOM.Coh
