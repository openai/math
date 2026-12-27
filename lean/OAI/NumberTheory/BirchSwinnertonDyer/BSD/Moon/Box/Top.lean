module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedTrunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact

/-!
# Top-degree universal property
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Box

variable {p : Nat.Primes} {X Y : Land}

variable {f : X ⟶ Y} {A : Box X} {B : Box Y} {i j k : ℤ}

private theorem exists_top {D : Box X} (a : A.LE i) (d : D.GE 0)
    (u : (A.Hi i).raw (D.Hi 0)) :
    ∃ t : A ⟶ D, Deg (-i) t ∧ HiMap i 0 t = u :=
  let cu : u.Closed 0 := (A.rawSingle_Hi i).closed_raw (D.rawSingle_Hi 0) u
  ⟨_, a.deg_toHi.compR (cu.deg_dcl.compR d.deg_fromHi), HiMap_extreme a d u⟩

namespace Cocart

variable {e : A ⟶ pull f B}

private theorem top_aux (h : Cocart f e k) (a : A.LE i) (ij : i+k=j)
    {D : Box Y} (d : D.GE 0) :
    Function.Bijective (fun u : (B.Hi j).raw (D.Hi 0) =>
      (rp f u).comp (HiMap i j e)) := by
  have b : B.LE j := ij ▸ h.le a
  have key (t : B ⟶ D) :
      (rp f (HiMap j 0 t)).comp (HiMap i j e) = HiMap i 0 (e ≫ pb f t) := by
    rw [HiMap_comp h.deg ij, HiMap_pb]
  constructor
  · intro u v huv
    obtain ⟨s,ds,rfl⟩ := exists_top b d u
    obtain ⟨t,dt,rfl⟩ := exists_top b d v
    dsimp only at huv
    rw [key, key] at huv
    apply congrArg
    apply h.ext
    exact (h.deg.comp (ds.pb f)).ext_HiMap (h.deg.comp (dt.pb f)) a (d.pull f) (by omega) huv
  · intro v
    obtain ⟨t,-,ht⟩ := exists_top a (d.pull f) v
    obtain ⟨s,rfl⟩ := (h.bij D).surjective t
    exact ⟨HiMap j 0 s, (key s).trans ht⟩

/-- The top cohomology arrow is universal against plain sheaves.
This applies for example to the ambidextrous adjunction for a chart,
or to its base change. -/
theorem topHi (h : Cocart f e k) (a : A.LE i) (ij : i+k=j)
    {D : Box Y} (d : D.RawSingle 0) :
    Function.Bijective (fun u : (B.Hi j).raw D =>
      (rp f u).comp (HiMap i j e)) := by
  let s : D.raw (D.Hi 0) := (D.H.sliceProj 0).comp d.zeroD.classIso
  let t : (D.Hi 0).raw D := d.zeroD.unclass.comp (D.H.sliceIn 0)
  have ts : t.comp s = rid D := by
    unfold t s
    rw [raw.comp_assoc, ← raw.comp_assoc (D.H.sliceIn _), sliceIn_sliceProj,
      singlepart_rid.mpr d.derived.raw, raw.rid_comp, d.zeroD.unclass_comp_classIso]
  have m := h.top_aux a ij d.derived.ge
  constructor
  · intro u v huv
    dsimp only at huv
    have hh : s.comp u = s.comp v := by
      apply m.injective
      exact congrArg ((rp f s).comp ·) huv
    have hh' := congrArg (t.comp ·) hh
    simpa only [← raw.comp_assoc, ts, raw.rid_comp] using hh'
  · intro v
    obtain ⟨u,hu⟩ := m.surjective ((rp f s).comp v)
    refine ⟨t.comp u, ?_⟩
    dsimp only at *
    rw [raw.rp_comp, raw.comp_assoc, hu, ← raw.comp_assoc, ← raw.rp_comp, ts]
    rfl

end Cocart

/-- The compact pushforward on a `d`-chart has amplitude at most `2 * d`
on primary complexes, if the prime is invertible. -/
theorem le_K_chart {d : ℕ} (v : Y.Inv p) (h : Chart d f)
    (a : Primary p A) (l : A.LE i) :
    (K! f A).LE (i + 2 * d) :=
  (le_twist v d (a.K f)).mp ((bieye_cocart v h a).le l)

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
