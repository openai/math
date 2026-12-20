module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Term rank calculus

Consequences of `Kit.PPRank`, and signature `Kit.PPLL` for the
local Lipschitz law.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {I I' : Type} [Fintype I] [Fintype I']
    {P : Pins I} {P' : Pins I'} {Y Z : s.N.Ob} {X : HMat I} {X' : HMat I'}

/-- Local Lipschitz law for PP ranks on legal covariance domain. -/
class Kit.PPLL (s : Kit) : Prop where
  locallyLipschitzOn_rk {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob}
    (U : Term s P Y) : LocallyLipschitzOn {X | P.Legal X} U.rk

/-- Restriction to displayed pins preserves weight along a free embedding. -/
theorem Ctx.Weighs.restrict {c : Ctx P'} (w : c.Weighs X')
    {e : PinEmb P P'} (he : e.Free) :
    (c.restrict e).Weighs (X'.select e.anc) := by
  rcases w.covariance with ⟨A, hA, hx⟩
  refine ⟨w.pos, he.trans w.free, A, hA, ?_⟩
  rw [hx, HMat.select_select]
  rfl

namespace Term
export Kit.PPLL (locallyLipschitzOn_rk)

theorem continuousOn_rk [s.PPLL] (U : Term s P Y) :
    ContinuousOn U.rk {X | P.Legal X} :=
  U.locallyLipschitzOn_rk.continuousOn

theorem continuousAt_rk [s.PPLL] (U : Term s P Y) (h : P.Legal X) :
    ContinuousAt U.rk X :=
  U.continuousOn_rk.continuousAt h.eventually

theorem rk_cast (U : Term s P Y) (h : Y = Z) : (U.cast h).rk = U.rk := rfl

variable [s.PPRank]

theorem rk_bot (h : P.Legal X) : (⊥ : Term s P Y).rk X = 0 := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval h, mul_zero, eval_bot, Cut.len_bot]

theorem rk_top (h : P.Legal X) : (⊤ : Term s P Y).rk X = Y.rk := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval h, eval_top, Cut.len_mul (c.core_le s) le_rfl, Ob.len_full]

theorem rk_mono (h : P.Legal X) {U V : Term s P Y} (hle : U ≤ V) :
    U.rk X ≤ V.rk X := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  apply le_of_mul_le_mul_left _ (w.pos_core s)
  rw [← w.len_eval h, ← w.len_eval h]
  exact len_mono (hle c)

theorem rk_nonneg (h : P.Legal X) (U : Term s P Y) : 0 ≤ U.rk X :=
  (rk_bot h).ge.trans (rk_mono h bot_le)

theorem rk_le (h : P.Legal X) (U : Term s P Y) : U.rk X ≤ Y.rk :=
  (rk_mono h le_top).trans (rk_top h).le

theorem rk_val (h : P.Legal X) (U V : Term s P Y) :
    (U ⊓ V).rk X + (U ⊔ V).rk X = U.rk X + V.rk X := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  apply mul_left_cancel₀ (w.pos_core s).ne'
  simp only [mul_add, ← w.len_eval h, eval_inf, eval_sup]
  exact len_val ..

theorem rk_lift (h : P'.Legal X') {e : PinEmb P P'} (he : e.Free) (U : Term s P Y) :
    (U.lift e).rk X' = U.rk (X'.select e.anc) := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval h, eval_lift]
  exact (w.restrict he).len_eval (h.select e) U

theorem rk_extCut (h : P.Legal X) {a : s.N.Cut} (ha : a ≤ Y.full) :
    (extCut s P Y a).rk X = len a := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval h, eval_extCut, inf_eq_left.mpr ha, Cut.len_mul (c.core_le s) ha]

theorem rk_amp (h : P.Legal X) (U : Term s P Y) (Z : s.N.Ob) :
    (U.amp Z).rk X = U.rk X * Z.rk := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval h, eval_amp, ← mul_assoc, ← w.len_eval h,
    Cut.len_mul (U.eval_le_full c) le_rfl, Ob.len_full]

theorem rk_map_add (h : P.Legal X) (U : Term s P Y) (Z : s.N.Ob) (f : s.N.Arr) :
    (U.map Z f).rk X + (U ⊓ (⊥ : Term s P Z).comap Y f).rk X = U.rk X := by
  obtain ⟨c, w⟩ := h.exists_ctx s
  let g := (c.board s).id * (Z.id ⊚ f ⊚ Y.id)
  have hu : U.eval c ≤ g.src.full := by
    rw [show g.src = c.board s * Y from Tensor.src_mul ..]
    exact U.eval_le_full c
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [mul_add, ← w.len_eval h, ← w.len_eval h, ← w.len_eval h, eval_inf]
  change len (g.map (U.eval c)) + len (U.eval c ⊓ (_ ⊓ g.ker)) = _
  rw [← inf_assoc, inf_eq_left.mpr (U.eval_le c), g.len_map_add hu]

theorem rk_map_le (h : P.Legal X) (U : Term s P Y) (Z : s.N.Ob) (f : s.N.Arr) :
    (U.map Z f).rk X ≤ U.rk X :=
  (le_add_of_nonneg_right (rk_nonneg h _)).trans (rk_map_add h U Z f).le

theorem rk_comap (h : P.Legal X) (V : Term s P Z) (Y : s.N.Ob) (f : s.N.Arr) :
    (V.comap Y f).rk X = ((⊥ : Term s P Z).comap Y f).rk X +
      ((⊤ : Term s P Y).map Z f ⊓ V).rk X := by
  nth_rw 1 [← rk_map_add h (V.comap Y f) Z f]
  rw [inf_eq_right.mpr (comap_mono bot_le Y f), map_comap, add_comm]

theorem rk_map_of_mono (h : P.Legal X) {f : s.N.Arr}
    (hf : f :ₒ Y ⟶ Z) (hm : f.Mono) (U : Term s P Y) :
    (U.map Z f).rk X = U.rk X := by
  have e := rk_map_add h U Z f
  rw [comap_bot_of_mono hf hm, inf_bot_eq, rk_bot h, add_zero] at e
  exact e

theorem rk_comap_of_epi (h : P.Legal X) {f : s.N.Arr}
    (hf : f :ₒ Y ⟶ Z) (he : f.Epi) (V : Term s P Z) :
    (V.comap Y f).rk X = len f.ker + V.rk X := by
  rw [rk_comap h, comap_bot hf, map_top_of_epi hf he, top_inf_eq, rk_extCut h]
  rw [← hf.src]; exact f.ker_le_full

omit [s.PPRank] in
/-- Rank distance. -/
@[expose] noncomputable def rdist (X : HMat I) (U V : Term s P Y) : ℝ :=
  (U ⊔ V).rk X - (U ⊓ V).rk X

/-- Rank as a valuation (to use `Val.gap` etc.). -/
@[expose] noncomputable def rankVal (h : P.Legal X) : Val (Term s P Y) :=
  ⟨fun U => U.rk X, fun _ _ e => rk_mono h e, rk_val h⟩

theorem rdist_eq (h : P.Legal X) (U V : Term s P Y) :
    rdist X U V = (rankVal h).d1 U V :=
  ((rankVal h).d1_eq_sub U V).symm

theorem rdist_nonneg (h : P.Legal X) (U V : Term s P Y) :
    0 ≤ rdist X U V :=
  sub_nonneg.mpr (rk_mono h (inf_le_left.trans le_sup_left))

theorem rdist_lift (h : P'.Legal X') {e : PinEmb P P'} (he : e.Free)
    (U V : Term s P Y) :
    rdist X' (U.lift e) (V.lift e) = rdist (X'.select e.anc) U V := by
  rw [rdist, ← lift_sup, ← lift_inf, rk_lift h he, rk_lift h he]; rfl

end Term

namespace Ctx.Weighs

variable [s.PPRank] {c : Ctx P}

theorem dist_eval (w : c.Weighs X) (h : P.Legal X) (U V : Term s P Y) :
    dist (U.eval c) (V.eval c) = len (c.core s) * Term.rdist X U V := by
  rw [Cut.dist_eq, d1_eq_sub, Term.rdist, mul_sub,
    ← w.len_eval h, ← w.len_eval h]
  rfl

theorem eval_eq (w : c.Weighs X) (h : P.Legal X) (U V : Term s P Y) :
    U.eval c = V.eval c ↔ Term.rdist X U V = 0 := by
  rw [← dist_eq_zero, w.dist_eval h, mul_eq_zero, or_iff_right (w.pos_core s).ne']

theorem eval_le_iff (w : c.Weighs X) (h : P.Legal X) (U V : Term s P Y) :
    U.eval c ≤ V.eval c ↔ (U ⊓ V).rk X = U.rk X := by
  rw [← inf_eq_left, ← Term.eval_inf, w.eval_eq h, Term.rdist,
    sup_eq_right.mpr inf_le_left, inf_eq_left.mpr inf_le_left,
    sub_eq_zero, eq_comm]

end Ctx.Weighs
end OAI.NumberTheory.BSD.RADCOM.C10
