module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Pack
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Basic

-- Carrying the spare-coordinate stability.
public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
namespace ProdStep
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Step

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
  {P : Program C} {J : Deck} (s : Step P J)

variable {β : Beta} {G : Guard C} (hP : P.Valid β G)


omit [C.Length] [C.Complete] in
private lemma stable {f} (hf : s.p.Stable f) {g : (group P.D J.snoc).W.End}
    (rel : g.arr ⊚ (P.D.W.wordSplit J.e).inv =
      (P.D.W.wordSplit J.e).inv ⊚ f.arr * P.D.W.id) : s.next.Stable g := by
  rintro ⟨i,j⟩
  have h (X : P.D.W.Lat) :
      let U := (P.D.W.wordSplit J.e).inv.map
        ((s.p.c.lo i).val * P.D.W.full ⊔ (s.p.c.hi i).val * X.val)
      g.arr.map U ≤ U := by
    dsimp only
    have le (x : (group P.D J).W.Lat) : x.val ≤ f.arr.src.full := by
      simp
      exact x.property
    rw [← Arr.map_comp, rel, Arr.map_comp, Arr.map_sup (f.arr * _),
      Arr.map_mul_id (le _) le_rfl, Arr.map_mul_id (le _) X.property]
    exact Arr.map_mono _ (sup_le_sup
      (mul_le_mul' (hf i).1 le_rfl) (mul_le_mul' (hf i).2 le_rfl))
  exact ⟨h ((s.chains i).lo j), h ((s.chains i).hi j)⟩

include hP

lemma ready (r : s.p.Ready) : s.next.Ready := by
  have prod := hP.desk.grid.append J.e
  let t := (J.start,P.D.spare)
  let e := Word.appendCoord J.e P.D.J
  constructor
  · intro f
    apply s.stable (r.touch f)
    have h := prod.B (fun w => f (w.2 t)) 1
    simp only [Pi.one_apply, mul_one, map_one] at h
    exact h
  · intro x
    apply s.stable (r.move x)
    let a : _ → C11EC.Γ := Pi.single (e (.inl t)) x
    have l : (fun i => a (e (.inl i))) = Pi.single t x := by
      funext i
      simp [a, Pi.single_apply]
    have r : (fun i => a (e (.inr i))) = 0 := by
      funext i
      simp [a]
    have h := prod.σ a
    rw [l, r, Grid.σ_zero] at h
    exact h

end Step

end ProdStep
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
