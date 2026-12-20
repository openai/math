module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! Transfer catalysis through tensor equivalences (forward direction). -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open OAI.NumberTheory.HeckeWeil.AR Arr Link

variable {C D : Sheet} [C.Length] [D.Length] (F : C.Map D)
    [F.PP] [F.LengthPreserving] [F.EssSurj]

include F in
theorem lift_small (h : ∃ X : D.Ob, 0 < X.rk ∧ X.rk < 1) :
    ∃ X : C.Ob, 0 < X.rk ∧ X.rk < 1 := by
  obtain ⟨X,h⟩ := h
  obtain ⟨p, rfl⟩ := EssSurj.ess_surj (F := F) X
  exact ⟨p.src, by rwa [← p.rk_tgt]⟩

variable [C.Tensor] [D.Tensor] [F.Total] [F.Sym] [F.Full]

include F in
theorem catalytic (cat : C.Catalytic) : D.Catalytic where
  match_equal a b h := by
    obtain ⟨p, hp⟩ := EssSurj.ess_surj (F := F) a.src
    obtain ⟨q, hq⟩ := EssSurj.ess_surj (F := F) a.tgt
    obtain ⟨r, hr⟩ := EssSurj.ess_surj (F := F) b.src
    obtain ⟨s, hs⟩ := EssSurj.ess_surj (F := F) b.tgt

    obtain ⟨x,hx,ex⟩ := p.arr_surj q (show a :ₒ p.tgt ⟶ q.tgt from ⟨hp.symm,hq.symm⟩)
    obtain ⟨y,hy,ey⟩ := r.arr_surj s (show b :ₒ r.tgt ⟶ s.tgt from ⟨hr.symm,hs.symm⟩)
    have e : len x = len y := by
      rw [← p.len_arr q hx, ← r.len_arr s hy, ex, ey, h]
    obtain ⟨W,hw,f,hf,k⟩ := Catalytic.match_equal x y e
    obtain ⟨w,rfl⟩ : ∃ w : F.Link, w.src = W :=
      ⟨_, F.src_link (F.dom_all W)⟩
    refine ⟨w.tgt, by rwa [w.rk_tgt], (q*w).arr (r*w) f, by wt, ?_⟩
    rwₒ [← (p*w).len_arr (s*w), Link.arr_comp _ (r*w), Link.arr_comp _ (q*w),
      Link.arr_mul, Link.arr_mul, Link.arr_id, ex, ey] at k
    rw [k, w.rk_tgt, ← p.len_arr q hx, ex]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
