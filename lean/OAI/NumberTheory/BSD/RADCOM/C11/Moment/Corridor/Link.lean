module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Geometric
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Horizontal link calculus

Relations are cuts in a direct sum, `Link X f U V` means
`(f ⊞ id_X)(U) ⊆ V`, and entails |U| ≤ |V| + |ker f|.
Equality gives equality of both relations after push and pull
(`ExactLink`), hence compatibility of degrees for a tight f.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Lace
variable {C : Sheet}
variable {P Q X : C.Ob} {U V : C.Cut} {f : C.Arr}

/-- Exact correspondence along a link. -/
structure ExactLink (X : C.Ob) (f : C.Arr) (U V : C.Cut) : Prop where
  map : (f ⊞ X.id).map U = V
  comap : (f ⊞ X.id).comap V = U

theorem ExactLink.ker_eq (h : ExactLink X f U V) (hf : f :ₒ P ⟶ Q) :
    ker P X U = ker Q X V := by
  rw [ker, ← h.comap, ← Arr.comap_comp, Arr.plus_inr hf.src X.src_id, hf.tgt]
  · simp [ker]
  · simp [hf.src]

theorem ExactLink.ran_eq (h : ExactLink X f U V) (hf : f :ₒ P ⟶ Q) :
    ran P X U = ran Q X V := by
  rw [ran, ran, ← h.map, ← Arr.map_comp, Arr.snd_plus hf.tgt X.tgt_id, hf.src]
  simp

private theorem ker_plus (X : C.Ob) (hf : f.src = P) :
    (f ⊞ X.id).ker = P.box X f.ker ⊥ := by
  rw [Arr.ker_plus, hf, X.mono_id.ker]
  rfl

section Rank
variable [C.Length]

private theorem len_comap (X : C.Ob) (f : C.Arr) (V : C.Cut) :
    len ((f ⊞ X.id).comap V) = len ((f ⊞ X.id).im ⊓ V) + len f.ker := by
  rw [Arr.len_comap, ker_plus _ rfl, Ob.len_box f.ker_le_full bot_le]
  simp

theorem Link.debt (h : Link X f U V) (hu : U ≤ (f.src ⊞ X).full) :
    len U ≤ len V + len f.ker :=
  (len_mono ((Arr.map_le_iff_le_comap hu).mp h)).trans
    ((len_comap ..).le.trans (add_le_add_left (len_mono inf_le_right) _))

theorem Link.exact [C.Ranked] (h : Link X f U V) (hu : U ≤ (f.src ⊞ X).full)
    (pay : len V + len f.ker ≤ len U) : ExactLink X f U V := by
  have hx : U ≤ (f ⊞ X.id).comap V := (Arr.map_le_iff_le_comap hu).mp h
  have hc : U = (f ⊞ X.id).comap V :=
    eq_of_len hx ((len_comap ..).le.trans
      ((add_le_add_left (len_mono inf_le_right) _).trans pay))
  refine ⟨?_, hc.symm⟩
  rw [hc, Arr.map_comap]
  rw [hc, len_comap] at pay
  exact eq_of_len inf_le_right ((add_le_add_iff_right _).mp pay)

theorem ExactLink.len_eq (h : ExactLink X f U V) :
    len U = len V + len f.ker := by
  conv_lhs => rw [← h.comap, len_comap, ← Arr.map_comap, h.comap, h.map]

theorem Pos.exact (h : Pos Q X f.im V) (hf : f.tgt = Q) :
    ExactLink X f ((f ⊞ X.id).comap V) V := by
  refine ⟨?_, rfl⟩
  rw [Arr.map_comap, inf_eq_right, Arr.im_plus, hf, Ob.im_id, Ob.tgt_id]
  rw [Ob.box_full_right]
  exact (Arr.map_le_iff_le_comap h.host).mp h.map

theorem Pos.len_comap (h : Pos Q X f.im V) (hf : f :ₒ P ⟶ Q) :
    OAI.NumberTheory.HeckeWeil.AR.len ((f ⊞ X.id).comap V) = P.rk := by
  rw [(h.exact hf.tgt).len_eq, h.len, ← hf.src]
  exact f.len_add_ker

theorem Neg.exact (h : Neg P X f.ker U) (hf : f.src = P) :
    ExactLink X f U ((f ⊞ X.id).map U) := by
  refine ⟨rfl, ?_⟩
  rw [Arr.comap_map, Arr.src_plus, hf, Ob.src_id, inf_eq_left.mpr h.host, sup_eq_right,
    ker_plus _ hf, Ob.box_bot_right]
  exact h.map

theorem Neg.len_map (h : Neg P X f.ker U) (hf : f.src = P) :
    OAI.NumberTheory.HeckeWeil.AR.len ((f ⊞ X.id).map U) = X.rk :=
  add_right_cancel ((h.exact hf).len_eq.symm.trans h.len)

end Rank

section Degree
variable {S : Shell C} {d : Chart S ℝ} {A B X : S.F}

theorem tight (hd : d.Law) (hx : S.Ok X) (hf : d.Tight A B f) :
    d.Tight (S.plus A X) (S.plus B X) (f ⊞ (S.η X).id) :=
  hf.plus hd (hd.isom_id hx).toTight

namespace ExactLink
variable (h : ExactLink (S.η X) f U V) (hd : d.Law)
  (hx : S.Ok X) (hf : d.Tight A B f)
include h hd hx hf

theorem reg_iff : d.Reg (S.plus A X) U ↔ d.Reg (S.plus B X) V :=
  ⟨fun hu => h.map ▸ (tight hd hx hf).map hd hu,
    fun hv => h.comap ▸ (tight hd hx hf).comap hd hv⟩

theorem deg (hu : d.Reg (S.plus A X) U) :
    d.deg (S.plus A X) U = d.deg (S.plus B X) V + d.deg A f.ker := by
  have hk : (f ⊞ (S.η X).id).ker ≤ U := h.comap ▸ Arr.ker_le_comap _ _
  rw [← h.map, (tight hd hx hf).deg_map hd hu hk,
    ker_plus _ hf.on.src, hd.deg_box (hf.ker hd) (hd.bot hx), hd.deg_bot hx]
  abel

end ExactLink
end Degree
end Lace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
