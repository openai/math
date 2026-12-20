module

public import OAI.NumberTheory.BSD.C04.B.Complete.TailQuot
import OAI.NumberTheory.BSD.C03.Place.Coprime

/-!
# Local reduction helpers for slot completion
-/

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {X Y Z W : A.Bundle}

abbrev R (p : pr) (t : ℝ) (X : A.Bundle) := (H.v p).RL t X

abbrev r (p : pr) (t : ℝ) (f : X ⟶ᵦ Y) : H.R p t X ⟶ₒ H.R p t Y :=
  ((H.v p).redL t).map f.obj

variable (p : pr) (t : ℝ)

theorem vol_R (X : A.Bundle) : (H.R p t X).vol = max t 0 * X.rank :=
  (H.v p).vol_RL ..

theorem r_comp (g : Y ⟶ᵦ Z) (f : X ⟶ᵦ Y) :
    H.r p t (g ∘ᵦ f) = (H.r p t g).comp (H.r p t f) :=
  ((H.v p).redL t).map_comp _ _

theorem r_sq {f : X ⟶ᵦ Y} {g : Y ⟶ᵦ Z} {f' : X ⟶ᵦ W} {g' : W ⟶ᵦ Z}
    (h : g ∘ᵦ f = g' ∘ᵦ f') :
    (H.r p t g).comp (H.r p t f) = (H.r p t g').comp (H.r p t f') := by
  rw [← r_comp, ← r_comp, h]

theorem r_zero (f : X ⟶ᵦ Y) : H.r p t f = 0 ↔ f.red (H.v p) t = 0 :=
  ⟨fun h => Hom.ext (fun x => DFunLike.congr_fun h x),
   fun h => Hom.ext (fun x => DFunLike.congr_fun h x)⟩

theorem drop_len (f : X ⟶ᵦ Y) : f.drop (H.v p) t = len (H.r p t f).ker := by
  change _ = len ((H.v p).wrapR t X (f.red (H.v p) t).ker)
  rw [(H.v p).len_wrapR, (H.v p).ord_len, show (H.v p).n = 1 from H.V.wt_one p, div_one]
  rfl

theorem drop_nonneg (f : X ⟶ᵦ Y) : 0 ≤ f.drop (H.v p) t := by
  rw [drop_len]
  exact Cut.len_nonneg _

theorem drop_zero (f : X ⟶ᵦ Y) : f.drop (H.v p) t = 0 ↔ Injective (H.r p t f) := by
  rw [drop_len, Hom.len_ker_eq_sub, sub_eq_zero, eq_comm, Hom.rk_eq_src]

theorem drop_red_zero (f : X ⟶ᵦ Y) (h : f.red (H.v p) t = 0) :
    f.drop (H.v p) t = max t 0 * X.rank := by
  rw [drop_len, Hom.len_ker_eq_sub, (H.r_zero ..).mpr h, Hom.rk_zero, sub_zero, vol_R]

theorem drop_comp (g : Y ⟶ᵦ Z) (f : X ⟶ᵦ Y) :
    (g ∘ᵦ f).drop (H.v p) t ≤ f.drop (H.v p) t + g.drop (H.v p) t := by
  rw [drop_len, drop_len, drop_len, r_comp, Hom.len_ker_eq_sub, Hom.len_ker_eq_sub,
      Hom.len_ker_eq_sub]
  exact (sub_le_sub_left (Hom.le_rk_comp ..) _).trans_eq (by abel)

theorem len_ker_sq {C : Stage} {X Y Z W : C.Obj} {f : X ⟶ₒ Y} {g : W ⟶ₒ Z}
    {i : X ⟶ₒ W} {j : Y ⟶ₒ Z}
    (sq : j.comp f = g.comp i) (hi : Bijective i) (hj : Injective j) :
    len f.ker = len g.ker := by
  rw [Hom.len_ker_eq_sub, Hom.len_ker_eq_sub, ← Hom.rk_comp_of_injective hj, sq,
      Hom.rk_comp_of_surjective _ hi.2, ← Hom.rk_of_injective hi.1, Hom.rk_of_surjective hi.2]

theorem drop_sq {f : X ⟶ᵦ Y} {g : W ⟶ᵦ Z} {i : X ⟶ᵦ W} {j : Y ⟶ᵦ Z}
    (sq : j ∘ᵦ f = g ∘ᵦ i) (hi : Bijective (H.r p t i)) (hj : Bijective (H.r p t j)) :
    f.drop (H.v p) t = g.drop (H.v p) t := by
  rw [drop_len, drop_len]
  exact len_ker_sq (H.r_sq p t sq) hi hj.1

theorem bij_of_surj {C : Stage} [C.Strict] {X Y : C.Obj} {f : X ⟶ₒ Y}
    (hf : Surjective f) (hr : X.vol = Y.vol) : Bijective f :=
  ⟨Hom.rk_eq_src.mp ((Hom.rk_of_surjective hf).trans hr.symm), hf⟩

theorem bij_of_inj {C : Stage} [C.Strict] {X Y : C.Obj} {f : X ⟶ₒ Y}
    (hf : Injective f) (hr : X.vol = Y.vol) : Bijective f :=
  ⟨hf, Hom.rk_eq_tgt.mp ((Hom.rk_of_injective hf).trans hr)⟩

theorem bij_fiber (f : X ⟶ᵦ Y) (hb : Bijective (H.r p 1 f)) : Bijective f.fiber := by
  apply bij_of_surj
  · have h := (H.v p).map_specL_le 1 f (Hom.map_top f.fiber).le
    change (H.r p 1 f).map _ ≤ _ at h
    rw [Place.specL_top, Hom.map_top, Hom.range_eq_top.mpr hb.2, top_le_iff] at h
    have hl := congrArg len h
    rw [Place.len_specL, Obj.len_top, (H.v p).vol_RL, max_eq_left zero_le_one,
        one_mul, one_mul] at hl
    exact Hom.rk_eq_tgt.mp hl
  · have h := (Hom.rk_of_injective hb.1).symm.trans (Hom.rk_of_surjective hb.2)
    rw [vol_R, vol_R, max_eq_left zero_le_one, one_mul, one_mul] at h
    exact h

section
variable {C : AC} (v : C.BarePlace)

private theorem surj_iff {X Y : C.C.Obj} (f : X ⟶ₒ Y) (s : ℝ) :
    Surjective ((v.red s).map f) ↔ v.ideal s f.range.quot = ⊤ := by
  have h := AddFun.map_rexact (F := v.red s) f.rexact_range
  rw [← Hom.range_eq_top, h.exact.range, Hom.ker_top_iff, v.ideal_top_iff]
  constructor
  · intro e
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := h.2 x
    obtain ⟨y,rfl⟩ := h.2 y
    rw [e]; rfl
  · intro e
    exact Hom.ext fun _ => e.elim _ _

/-- Surjectivity on reduction at positive duration implies it on any reduction. -/
theorem surj_all {X Y : C.C.Obj} (f : X ⟶ₒ Y) {s : ℝ} (hs : 0 < s)
    (hf : Surjective ((v.red s).map f)) (t : ℝ) : Surjective ((v.red t).map f) := by
  rw [surj_iff] at hf ⊢
  have step (n : ℕ) : v.ideal (n * s) f.range.quot = ⊤ := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, v.ideal_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul,
        ← v.ideal_ideal (mul_nonneg (Nat.cast_nonneg n) hs.le) hs.le rfl]
      rw [v.map_ideal _ (Hom.range_eq_top.mp ((Cut.range_incl _).trans ih))]
      exact hf
  obtain ⟨n, hn⟩ := exists_nat_gt (t / s)
  exact top_unique ((step n).ge.trans (v.ideal_anti _ ((div_lt_iff₀ hs).mp hn).le))

end

end OAI.NumberTheory.BSD.C04.TailData
