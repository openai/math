module
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Layer
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Split

/-!
# The veil

The blend with the spectator moved into the middle slot.
Splitting criterion and cost.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14

open Sheet Coh Ob Arr Cut

namespace Drum.Sheetwise

variable {W : Coh} {D : Drum W} {U : Thread W}

theorem join {ι : Type*} [Fintype ι] {U : ι → Thread W} (x : ∀ i, D.Sheetwise (U i)) :
    D.Sheetwise (fun B w => Finset.univ.sup fun i => U i B w) where
  le B w := Finset.sup_le fun i _ => (x i).le B w
  p B _ _ hu := by simp_rw [map_finset_sup, (x _).p B hu]
  q B _ _ hu := by simp_rw [map_finset_sup, (x _).q B hu]
  up h w := by
    rw [map_finset_sup]
    exact Finset.sup_mono_fun fun i _ => (x i).up h w
  split h w := by
    simp_rw [map_finset_sup]
    rw [Finset.sup_comm]
    simp_rw [(x _).split h w]

variable [BackAPI] [W.Here]

theorem mul (x : D.Sheetwise U) (h : D.Good)
    {A K} (hk : K ≤ (W.H A).full) :
    (D.extend A).Sheetwise (fun B w => U B w * K) where
  le B w := by rw [S_extend, W.H_mul]; exact mul_le_full (x.le ..) hk
  p B _ _ hu := by
    rw [p_extend, del_extend, map_mul_id _ hk, x.p B hu]
    rw [h.src_del]
    exact x.le ..
  q B _ _ hu := by
    rw [q_extend, del_extend, map_mul_id _ hk, x.q B hu]
    rw [h.src_del]
    exact x.le ..
  up g w := by
    rw [up_extend, map_mul_id _ hk]
    · exact mul_le_mul' (x.up g w) le_rfl
    rw [h.src_up]
    exact x.le ..
  split g w := by
    rw [← x.split g, finset_sup_mul]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [up_extend, map_mul_id _ hk]
    rw [h.src_up]
    exact x.le ..

omit [BackAPI] in
private theorem slide {C : Sheet} [C.Tensor] {X Y A B : C.Ob} {f g}
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ A ⟶ B) (U) :
    (f * B.id).map ((X.id * g).map U) = (Y.id * g).map ((f * A.id).map U) := by
  rw [← map_comp, ← map_comp, ← hf.src, ← hf.tgt, ← hg.src, ← hg.tgt,
      ← mul_eq_comp, ← mul_eq_comp']

theorem map_right {A C} (x : (D.extend A).Sheetwise U) (h : D.Good)
    {g} (hg : g :ₒ W.H A ⟶ W.H C) :
    (D.extend C).Sheetwise (fun B w => ((W.H (D.S B w)).id * g).map (U B w)) where
  le B w := by
    refine (map_le_full ..).trans ?_
    rw [S_extend, W.H_mul, tgt_mul, tgt_id, hg.tgt]
  p B _ _ hu := by
    rw [del_extend, slide (h.del_on ..) hg, ← del_extend]
    exact congrArg _ (x.p B hu)
  q B _ _ hu := by
    rw [del_extend, slide (h.del_on ..) hg, ← del_extend]
    exact congrArg _ (x.q B hu)
  up l w := by
    rw [up_extend, slide (h.up_on ..) hg, ← up_extend]
    exact map_mono _ (x.up l w)
  split l w := by
    rw [← x.split l, map_finset_sup]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [up_extend, slide (h.up_on ..) hg, ← up_extend]

theorem splits [DrumAPI] (x : D.Sheetwise U) (h : D.Good) {B w}
    (r : W.Regular (D.S B w) (U B w)) : D.Splits B U :=
  h.splits x.p x.q x.split r

end Drum.Sheetwise

namespace Terrain
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {Λ R : Type} [AddCommGroup Λ] [Fintype R] [AddCommGroup R] {p : Param}
variable (L : Lodge W R) (V : Vt W p Λ) (H : Hz W p Λ) (a : R →+ Sites p Λ)

structure Route [W.Here] (w c e : ℝ) : Prop where
  lg : L.Good V.D.v
  site : Site L H a
  cliff : Cliff V L.rel a V.D.p w
  summit : Summit L V H a w c e
  width : 0 < w

/-- The blend reordering map. -/
def turn (B : Box) (u : ℝ) : W.G.Back.Arr :=
  (W.H (V.D.S B u)).id * (W.H H.E).swap (W.H (L.pkt * L.sep))

/-- The blend after reordering. -/
def veil (c e : ℝ) : Drum.Thread W :=
  fun B u => (turn L V H B u).map (blend V H L.K a c e B u)

lemma veil_spans [W.Core] (c e B u) :
    Spans (veil L V H a c e B u) (fun P => ∀ r, P ((turn L V H B u).map
      (Duo.cone V H (a r) e (slope c) B u * L.K r))) :=
  ((Spans.fin ..).map _).iff (by simp)

namespace Route
variable {L V H a} {w c e : ℝ} [BackAPI] [W.Here] (rte : Route L V H a w c e)
include rte

theorem rect {B u} {X Y} (hx : X ≤ (W.H (V.D.S B u)).full)
    (hy : Y ≤ (W.H H.E).full) (r) :
    (turn L V H B u).map (X * Y * L.K r) = X * (L.K r * Y) := by
  rw [turn, mul_assoc, map_id_mul hx, map_swap_mul hy (K_le rte.lg r)]
  rw [src_swap]
  exact mul_le_full hy (K_le rte.lg r)

theorem cost :
    let B := active p c
    let cut := veil L V H a c e B B.mass
    let E := V.D.S B B.mass * L.U
    W.Regular E cut ∧ W.cost E cut ≤ W.r E * p.L := by
  intro B
  let S := V.D.S B B.mass
  let f := S.back.id * H.E.back.swap (L.pkt * L.sep).back
  have hf : f :ₒ (S * H.E * (L.pkt * L.sep)).back ⟶ (S * L.U).back := by
    rw [rte.site.U_eq]
    exact (by unfold f; wt)
  have eq : turn L V H B B.mass = W.Harr f := by
    rw [turn, Harr_mul, Harr_swap, Harr_id]
  obtain ⟨reg,bound⟩ := rte.summit.cost
  dsimp only
  rw [veil, eq]
  refine ⟨reg.map ((rte.cliff.drum.bundle_S ..).mul rte.lg.register_U.bundle) hf, ?_⟩
  rw [reg.cost_map_of_mono hf (by unfold f; wt)]
  refine bound.trans_eq ?_
  rw [rte.site.U_eq]
  simp only [W.r_mul]
  ring

variable [DrumAPI] [Duo.API]

theorem sheet :
    (V.D.extend L.U).Sheetwise (veil L V H a c e) := by
  have h := rte.cliff.drum
  have x : (V.D.extend (H.E * (L.pkt * L.sep))).Sheetwise (blend V H L.K a c e) := by
    rw [← Drum.extend_extend]
    exact Drum.Sheetwise.join fun r =>
      (Duo.API.sheetwise rte.cliff.toGood rte.site.toGood ..).mul
        (h.extend rte.site.reg) (K_le rte.lg r)
  rw [rte.site.U_eq]
  exact x.map_right h (by wt)

theorem splits : (V.D.extend L.U).Splits (active p c) (veil L V H a c e) :=
  rte.sheet.splits (rte.cliff.drum.extend rte.lg.register_U) rte.cost.1

end Route

/-- Criterion for carrying an inclusion (in eliminator form) through
tensoring on the right and mapping. -/
theorem through {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.ProductLength]
    {X K T : C.Cut} {f : C.Arr} (bound : C.Cut)
    (h : ∀ U, (∀ Y ≤ bound, f.map (Y * K) ≤ T → Y ≤ U) → X ≤ U) :
    f.map (X * K) ≤ T := by
  let s := {Y | Y ≤ bound ∧ f.map (Y * K) ≤ T}
  have gen := Spans.sSup (s := s) ⟨bound, fun _ hy => hy.1⟩
  exact (map_mono f (mul_le_mul' (h _ fun Y hy hfy => gen.gens Y ⟨hy,hfy⟩) le_rfl)).trans
    (((gen.mul K).map f).le fun _ hy => hy.2)

end Terrain
end OAI.NumberTheory.BSD.RADCOM.C14
