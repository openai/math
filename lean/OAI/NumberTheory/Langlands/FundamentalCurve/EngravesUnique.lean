module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Engraves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagRates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Small

/-! # Uniqueness from tags -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory Forms Filter

variable {k : Type} [Field k] [Points k] [HaveOmega k]
  {B : CommAlgCat.{0} k} {d : Deco B}

theorem Forms.Symbol.zero_of_tail {c : Budget B} (hc : c.Valid d)
    {x : Symbol d} (h : ∀ i, c.Tail (𝟙 _) x (tol i)) :
    Symbol.realize x = 0 := by
  obtain ⟨N,ha⟩ := exists_nat_gt ‖(1 : Reals B)‖
  have hn : 1 ≤ N := Nat.cast_pos.mp ((norm_nonneg _).trans_lt ha)
  rw [Symbol.realize_eq]
  apply Deco.tiny_realize_eq_zero
  refine Deco.tiny_iff.mpr ⟨c,hc,N,tol,tendsto_tol, fun i => ?_⟩
  apply Budget.On.affords _ hn
  exact ⟨_,rfl,Short.weaken (.of ⟨_,_,ha.le,h i,rfl⟩) hn⟩

namespace Pairing.Panel

variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {F : Panel K b B} {m : Metering K}

theorem Engraves.unique (rates : F.Rates (m.marking b) d) (hne : (F.folds d).NeBot)
    {v} {s t : d.O} (hs : F.Engraves m v s) (ht : F.Engraves m v t) : s = t := by
  obtain ⟨x,hx,px,rfl⟩ := hs
  obtain ⟨y,hy,py,rfl⟩ := ht
  have h₀ := hx.sub hy
  rw [sub_self] at h₀
  obtain ⟨r,ex,ey,c,hc,h⟩ := (px.eventually.and (py.eventually.and
    (rates _ _ tol (fun _ => h₀) (by intro; rw [norm_zero]; unfold tol; positivity)))).exists
  simp only [map_sub,ex,ey] at h
  rw [← sub_eq_zero, ← map_sub]
  exact Symbol.zero_of_tail hc h

end Pairing.Panel
end OAI.NumberTheory.Langlands.FundamentalCurve
