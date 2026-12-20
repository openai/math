module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Geometric
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Transport of a regular competitor through a relation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Lace
variable {C : Sheet} [C.Length] {P X : C.Ob} {U : C.Cut}

theorem len_right (hu : U ≤ (P ⊞ X).full) :
    len (ker P X U) + len ((P.fst X).map U) = len U := by
  rw [ker, (P.mono_inr X).len_comap, Arr.len_map hu, Ob.ker_fst,
    Ob.im_inr, gap_eq, inf_comm _ U]
  abel

theorem len_left (hu : U ≤ (P ⊞ X).full) :
    len ((P.inl X).comap U) + len (ran P X U) = len U := by
  rw [ran, (P.mono_inl X).len_comap, Arr.len_map hu, Ob.ker_snd,
    Ob.im_inl, gap_eq, inf_comm _ U]
  abel

/-- In the large limit the relation must be an underlying isomorphism. -/
structure Clear (P X : C.Ob) (U : C.Cut) : Prop where
  host : U ≤ (P ⊞ X).full
  rank_left : len U = P.rk
  rank_right : len U = X.rk
  ker : ker P X U = ⊥
  ran : ran P X U = X.full

namespace Clear
variable [C.Ranked] (h : Clear P X U)
include h

theorem kernel : (P.inl X).comap U = ⊥ := by
  have w := len_left h.host
  rw [h.ran, h.rank_right, Ob.rk, add_eq_right] at w
  exact Cut.len_eq_zero.mp w

theorem isGraph : P.IsGraph X U := by
  refine ⟨h.host, eq_of_len (Arr.map_le_full _ U) ?_, h.ker⟩
  have w := len_right h.host
  rw [h.ker, Cut.len_bot, zero_add, h.rank_left] at w
  exact w.ge

theorem exists_iso : ∃ f, (f :ₒ P ⟶ X) ∧ f.Iso ∧ f.graph = U := by
  obtain ⟨f, hf, e⟩ := h.isGraph.exists_arr
  have w := h.ran
  rw [Lace.ran, ← e, Arr.graph, ← Arr.im_comp, hf.src,
    Arr.snd_comp_pair P.tgt_id hf.tgt] at w
  · have he : f.Epi := by rwa [Arr.Epi, hf.tgt]
    exact ⟨f, hf, he.iso_of_le (by rw [hf.src, hf.tgt, ← h.rank_left, h.rank_right]), e⟩
  · simp [hf.src]

end Clear

section Degree
variable {S : Shell C} {d : Chart S ℝ} {A B : S.F}
  (hd : d.Law) (ha : S.Ok A) (hb : S.Ok B)
  (hU : d.Reg (S.plus A B) U)
include hd ha hb hU

omit [C.Length] in
theorem reg_ker : d.Reg B (ker (S.η A) (S.η B) U) :=
  (hd.separate_right ha hb hU).2.1

omit [C.Length] in
theorem reg_ran : d.Reg B (ran (S.η A) (S.η B) U) :=
  (hd.separate_left ha hb hU).2.1

theorem Clear.bounds [C.Ranked] (h : Clear (S.η A) (S.η B) U) :
    d.deg (S.plus A B) U ≤ d.d A ∧ d.deg (S.plus A B) U ≤ d.d B := by
  have h₁ := (hd.separate_left ha hb hU).2.2
  have h₂ := (hd.separate_right ha hb hU).2.2
  rw [h.kernel, hd.deg_bot ha, zero_add, ← Lace.ran, h.ran] at h₁
  rw [h.isGraph.total, h.isGraph.single, hd.deg_bot hb, add_zero] at h₂
  exact ⟨h₂, h₁⟩

local notation "l" => S.η A
local notation "r" => S.η B

/-- Transport a regular cut in the right axis back to the left axis. -/
theorem transport {x} (hx : d.Reg B x) :
    let u := x ⊓ ker l r U
    let w := x ⊔ ran l r U
    ∃ y, d.Reg A y ∧
      d.deg B x - d.deg B u - d.deg B w + d.deg (S.plus A B) U ≤ d.deg A y ∧
      len y = len x - len u + (len U - len w) := by
  let i := (l).inr r
  have hi := hd.tight_inr ha hb
  have hm := (l).mono_inr r
  have hu := hd.inf hx (reg_ker hd ha hb hU)
  have hnew := hd.sup (hi.map hd hx) hU
  have wh : ran l r (i.map x ⊔ U) = x ⊔ ran l r U := by
    rw [ran, ran, Arr.map_sup, ← Arr.map_comp, Ob.snd_inr, Ob.map_id, inf_eq_left.mpr (hd.le hx)]
  have ih : i.map x ⊓ U = i.map (x ⊓ ker l r U) := (i.map_inf_comap ..).symm
  obtain ⟨hy, -, hle⟩ := hd.separate_left ha hb hnew
  refine ⟨_, hy, ?_, ?_⟩
  · have h := hd.supermod (hi.map hd hx) hU
    rw [ih, hi.deg_map_mono hd hm hx, hi.deg_map_mono hd hm hu] at h
    rw [← ran, wh] at hle
    linarith only [h, hle]
  · have h := len_val (i.map x) U
    have le := hd.le hnew
    rw [S.eta_plus] at le
    rw [ih, hm.len_map (hd.le hx), hm.len_map (hd.le hu), ← len_left le, wh] at h
    linarith only [h]

end Degree
end Lace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
