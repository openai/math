module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Map Arr

variable {C E : Sheet} [C.Tensor] [E.Tensor] [C.Rectangle] [E.Rectangle]
    [C.Length] [E.Length] {n : ℕ}
    {F : C.Map E} [F.PP] [F.Sym] [F.Rect] [F.LengthPreserving]
    {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}

section
variable (t p x : F.Link)
  (d : D ≤ (t.src*p.src).full)
  (k : ∀ j, K j ≤ t.src.full)
  (k' : ∀ j, K' j ≤ t.src.full)

include d k

private theorem len_spect_map {M : C.Cut} {Z : Fin n → C.Cut}
    (m : M ≤ (p.src*x.src).full) (z : ∀ j, Z j ≤ (p.src*x.src).full) :
    len (spectCut t.tgt p.tgt ((t*p).cut D) (fun j => t.cut (K j)) x.tgt
        ((p*x).cut M) (fun j => (p*x).cut (Z j))) =
    len (spectCut t.src p.src D K x.src M Z) := by
  rw [← (t*p*x).len_cut (spectCut_le (X := x.src) d)]
  symm
  congr 1
  unfold spectCut
  apply spectFold_map (t*p*x).cut_inf
  · rw [Link.cut_inf, Link.cut_mul _ _ d le_rfl, x.cut_full, mul_assoc,
        Link.cut_mul _ _ le_rfl m, t.cut_full]
  · intro j
    unfold Ob.cross
    rw [Link.cut_sup, mul_assoc,
        Link.cut_mul _ _ (k j) (show (p.src*x.src).full ≤ _ from le_rfl),
        (p*x).cut_full_of (X := p.src*x.src) rfl, Link.cut_mul _ _ le_rfl (z j), t.cut_full]
    rfl

include k'

theorem SpectBound.reflectLink [F.Total]
    (h : SpectBound t.tgt p.tgt ((t*p).cut D)
      (fun j => t.cut (K j)) (fun j => t.cut (K' j)) r) :
    SpectBound t.src p.src D K K' r := by
  refine ⟨d, k, k', fun X => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : F.Link, x.src = X := ⟨F.link X, by wt⟩
  intro M Z m z
  rw [← len_spect_map t p x d k m z,
      ← len_spect_map t p x d k' m z, ← x.rk_tgt]
  exact h.bound _ _ _ ((p*x).cut_le_full _) (fun _ => (p*x).cut_le_full _)

omit d k k' in
theorem SpectBound.pushLink [F.CutSurj] [F.EssSurj]
    (h : SpectBound t.src p.src D K K' r) :
    SpectBound t.tgt p.tgt ((t*p).cut D)
      (fun j => t.cut (K j)) (fun j => t.cut (K' j)) r := by
  refine ⟨(t*p).cut_le_full _, fun _ => t.cut_le_full _, fun _ => t.cut_le_full _, fun Y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : F.Link, x.tgt = Y := EssSurj.ess_surj Y
  intro M' Z' m' z'
  obtain ⟨M, m, rfl⟩ := (p*x).cut_surj m'
  choose Z z eq using fun j => (p*x).cut_surj (z' j)
  rw [← funext eq, len_spect_map t p x h.d_le h.k_le m z,
      len_spect_map t p x h.d_le h.k'_le m z, x.rk_tgt]
  exact h.bound x.src M Z m z

end

variable {T P : C.Ob}

section
variable (F) [F.StrictMul] [F.Total]

-- Spell links in canonical case (strict).
omit [C.Rectangle] [C.Length] [F.Rect] [F.LengthPreserving] in
private theorem spect_map_link_iff (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full)
    (k' : ∀ j, K' j ≤ T.full) :
    SpectBound (F.ob T) (F.ob P) (F.cut D)
      (fun j => F.cut (K j)) (fun j => F.cut (K' j)) r ↔
    SpectBound (F.link T).tgt (F.link P).tgt ((F.link T * F.link P).cut D)
      (fun j => (F.link T).cut (K j)) (fun j => (F.link T).cut (K' j)) r := by
  rwₒ [tgt_link, tgt_link, ← link_mul, F.link_cut _ d]
  rw [funext (fun j => F.link_cut (by wt) (k j)), funext (fun j => F.link_cut (by wt) (k' j))]

theorem SpectBound.reflect (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full) (k' : ∀ j, K' j ≤ T.full)
    (h : SpectBound (F.ob T) (F.ob P) (F.cut D)
      (fun j => F.cut (K j)) (fun j => F.cut (K' j)) r) :
    SpectBound T P D K K' r := by
  rw [spect_map_link_iff F d k k'] at h
  rwₒ [← F.src_link (X := T), ← F.src_link (X := P)]
  apply h.reflectLink
  · rwₒ [src_link, src_link]; assumption
  · rwₒ [src_link]; assumption
  · rwₒ [src_link]; assumption

theorem SpectBound.push [F.CutSurj] [F.EssSurj] (h : SpectBound T P D K K' r) :
    SpectBound (F.ob T) (F.ob P) (F.cut D) (fun j => F.cut (K j)) (fun j => F.cut (K' j)) r := by
  rw [spect_map_link_iff F h.d_le h.k_le h.k'_le]
  apply SpectBound.pushLink
  rwₒ [src_link, src_link]; assumption

end

theorem SpectBound.iso (h : SpectBound T P D K K' r) {T' P' : C.Ob} {f g : C.Arr}
    (hf : f :ₒ T ⟶ T') (i : f.Iso) (hg : g :ₒ P ⟶ P') (j : g.Iso) :
    SpectBound T' P' ((f*g).map D) (fun j => f.map (K j)) (fun j => f.map (K' j)) r := by
  let t : C.idMap.Link := ⟨T,T',trivial,f,hf,i⟩
  let p : C.idMap.Link := ⟨P,P',trivial,g,hg,j⟩
  have m : (t*p).iso = f*g := by
    rwₒ [Link.iso_mul, split_id, comp_id]
  have d : (t*p).cut D = (f*g).map D := by
    rw [(t*p).cut_eq h.d_le, m]
    rfl
  have e (U : C.Cut) (u : U ≤ T.full) : t.cut U = f.map U := t.cut_eq u
  rw [← d, ← funext (fun j => e _ (h.k_le j)), ← funext (fun j => e _ (h.k'_le j))]
  exact h.pushLink t p

end OAI.NumberTheory.BSD.RADCOM.Sheet
