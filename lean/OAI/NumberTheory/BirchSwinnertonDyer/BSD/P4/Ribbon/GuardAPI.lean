module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RaysPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Reverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Mosaic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Assembly

/-!
# Support, mosaic and beyond
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon


open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic G Rays Log


namespace Valid

variable {X Y Z : Ribbon} {s t : Times} (hx : X.Valid C) (hy : Y.Valid C)
variable {R S : Raw C.R.A}

lemma prism_pure (hs : IsSector X.star.face s) :
    hx.Pure s (hx.prism.cut s) where
  yes hy h _ e := hx.prism_trim_of_times hy h hs e
  no hy h _ e := by
    rw [hx.prism_trim hy h hs, hy.prism_supported (h.face ▸ hs), Limits.comp_zero]
    exact Set.disjoint_right.mpr e

lemma prism_eq {f} (hs : IsSector X.star.face s) (p : hx.Pure s f) :
    hx.prism.cut s = f :=
  (hx.prism_pure hs).unique p hs

lemma prism_guarded (s) : hx.Guarded (hx.prism.cut s) := by
  exact hx.guard_pure (hx.prism_pure) (hx.prism_junk)

lemma prismAt_over (s : Times) (v : Place ℚ) (y x : ℤ) :
    (((hx.prism.cut s).localMap v) y x).over (C.inBlock (X.axes C)) :=
  (hx.prism_guarded s).entry v y x

end Valid

namespace Speed

variable {v : I → ℝ} {X Y : I → Ribbon} {s : I → Times}
  (hx : Speed C u v X) (hy : Speed C u v Y)

lemma prism_interval (hs : ∀ i, IntervalSector (X i).star.face (s i)) :
    Pressure u v 0 (fun i => (hx.valid i).prism.cut (s i)) := by
  exact hx.quick_pressure hs (fun i => (hx.valid i).prism_pure (hs i).isSector)

/-- Pressure, even at the moderately many tests threshold. -/
lemma prism_mosaic (b : Mosaic X u s) :
    Pressure u v 0 (fun i => (hx.valid i).prism.cut (s i)) :=
  hx.mosaic (fun i => (hx.valid i).prism) (fun w _ => (hx.comp w).prism_interval) b


lemma unclip_mosaic (g : ∀ i, (X i).Clip (Y i) (s i)) (b : Mosaic X u s) :
    Pressure u v 0 (fun i => (hx.valid i).unclip (hy.valid i) (g i)) :=
  hx.reel_pressure hy _ (fun _ => Valid.trim_unclip ..) (hx.prism_mosaic b)

/-- Common finite-place fee, even for Boolean combinations of
arbitrary complexity. -/
lemma prism_fee_all :
    ∃ K : I → ℝ, ExpLin v K ∧ (∀ i, 0 ≤ K i) ∧ ∀ i s p k,
      (atFinite ((hx.valid i).prism.cut s) p).Allows k (k - K i) := by
  let J := Σ i, {s // IsSector (X i).star.face s}
  let h := hx.comp (Sigma.fst : J → I)
  obtain ⟨w,e,b⟩ := mosaic_larger (u:=fun j : J => u j.1) (X:=fun j => X j.1)
    (fun j => j.2.property)
  obtain ⟨c,g⟩ := (h.mono e).prism_mosaic b
  refine ⟨_,rate_expLin v c,fun _ => (rate_pos ..).le,fun i s p k => ?_⟩
  by_cases hs : IsSector (X i).star.face s
  · exact g.allows ⟨i,s,hs⟩ _ _ _
  rw [(hx.valid i).prism_junk hs, atFinite, Hom.finiteMap_zero]
  exact .zero ..

end Speed

namespace Valid

variable {X Y Z : Ribbon} {s t : Times} (hx : X.Valid C) (hy : Y.Valid C)
variable {R S : Raw C.R.A}


lemma prismFinite_over (s : Times) (p : Nat.Primes) :
    (atFinite (hx.prism.cut s) p).Over (C.inBlock (X.axes C)) := by
  obtain ⟨K,_,_,k⟩ := (Speed.fixed (I:=Unit) hx).prism_fee_all
  refine (hx.prism_guarded s).band (.finite p) (by simp) (d:=K () + 1) ?_
  rw [(hx.prism.cut s).match_local _ (by simp)]
  intro y x h
  have a := Band.Hom.laurent_bound _ _ _ (k () s p x) h
  linarith

end Valid
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
