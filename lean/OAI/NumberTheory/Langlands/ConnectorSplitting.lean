module

public import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.Meter.Pull
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Transport of splitting across a connector

Suppose r connects p to q, over wires X and Y respectively, in an attained
independent system. If v splits q, the product r v has identical replicas by
triangles, thus descends to X as a splitting u for p. Hence r is the mixed
edge from u to v.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {G : Type*} [MeasurableSpace G]

theorem Meter.descend [S.Attained] {m : S.Label (X ⊗ₒ Y) G}
    (hY : 0 < S.mass Y) (h : m.cyl12 Y = m.cyl13 Y) :
    ∃ u : S.Label X G, u.cyl Y = m :=
  exists_push (f := S.rankCyl Y) hY fun D _ ↦
    S.descend_eq hY (congrArg (fun p ↦ p.cell D) h)

namespace WireSys

open Meter

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
  [S.Independent] [S.Attained]
  {p : S.Label (X ⊗ₒ X) G} {q : S.Label (Y ⊗ₒ Y) G} {r : S.Label (X ⊗ₒ Y) G}
  {u : S.Label X G} {v : S.Label Y G}

/-- Develop an endpoint of a connector by descending its product with a splitting. -/
theorem develop (hr : S.Triangle X Y Y r v.edge r) (hY : 0 < S.mass Y) :
    ∃ u : S.Label X G, r = u.cross v := by
  change HasMul .. at hr
  have hv : (v.edge.lcyl X).HasMul ((v.lcyl Y).lcyl X) ((v.cyl Y).lcyl X) :=
    (v.cross_hasMul v).push _
  have h := hr.append (r.commute_cyl12_lcyl v) hv.joint.commute
  rw [hv.eq, ← cyl12_lcyl, ← cyl13_lcyl] at h
  have hc : r.Commute (v.lcyl X) :=
    (commute_push_iff (f := S.rankCyl12 Y) (by simpa)).mp h.joint.commute
  let m := r * v.lcyl X
  have hm : m.cyl12 Y = m.cyl13 Y :=
    (hc.joint.push_mul _).trans (h.eq.trans (hc.joint.push_mul _).symm)
  obtain ⟨u, hu⟩ := Meter.descend hY hm
  refine ⟨u, ?_⟩
  rw [cross, hu]
  exact hc.mul_inv_cancel_right.symm

namespace Connects

/-- Transport a splitting along a connector. -/
theorem transport (h : S.Connects X Y p q r) (hv : S.Splits Y q v) (hY : 0 < S.mass Y) :
    ∃ u, S.Splits X p u ∧ r = u.cross v := by
  obtain ⟨u, rfl⟩ := develop (v := v) ((show q = v.edge from hv) ▸ h.right) hY
  refine ⟨u, ?_, rfl⟩
  exact push_injective (f := S.rankCyl12 Y) (by simpa)
    (HasMul.cancel_right h.left (u.triangle_cross u v))

theorem canSplit (h : S.Connects X Y p q r) (hq : S.CanSplit Y q) (hY : 0 < S.mass Y) :
    S.CanSplit X p :=
  let ⟨_, hv⟩ := hq
  let ⟨_, hu, _⟩ := h.transport hv hY
  ⟨_, hu⟩

theorem existsUnique_shift (h : S.Connects X Y p q r)
    (hu : S.Splits X p u) (hv : S.Splits Y q v)
    (hX : 0 < S.mass X) (hY : 0 < S.mass Y) :
    ∃! g, r = (u.shift g).cross v := by
  obtain ⟨w, hw, rfl⟩ := h.transport hv hY
  obtain ⟨g, rfl⟩ := hu.exists_shift hw hX
  have := WireSys.mass_pos_iff.mp hX
  refine ⟨g, rfl, fun k hk ↦ u.shift_injective (push_injective (f := S.rankCyl Y) hY ?_)⟩
  change (u.shift k).cyl Y = (u.shift g).cyl Y
  rw [← ((u.shift k).cross_hasMul v).eq, ← hk]
  exact ((u.shift g).cross_hasMul v).eq

end Connects

end WireSys

namespace WireSys.Sub
open Meter

variable {U : S.Sub} [U.sys.Attained]

theorem hasLabel_of_cyl {a : S.Label X G} (h : U.HasLabel (a.cyl Y)) (hY : 0 < S.mass Y) :
    U.HasLabel a := by
  obtain ⟨m, hm⟩ := h.exists_lift
  have he : m.cyl12 Y = m.cyl13 Y := by
    apply U.incl.label_injective
    rw [Emb.label_cyl12, Emb.label_cyl13, hm, cyl12_cyl, cyl13_cyl]
  obtain ⟨u, rfl⟩ := Meter.descend (by rwa [U.incl.mass_eq]) he
  exact hasLabel_iff.mpr ⟨u, push_injective (f := S.rankCyl Y) hY
    ((U.incl.label_cyl u Y).symm.trans hm)⟩

theorem hasLabel_of_lcyl {a : S.Label X G} (h : U.HasLabel (a.lcyl Y)) (hY : 0 < S.mass Y) :
    U.HasLabel a :=
  hasLabel_of_cyl (a.iso_braid_lcyl Y ▸ h.iso _) hY

omit [U.sys.Attained] in
theorem hasLabel_iso {a : S.Label X G} (e : IsoA X Y) :
    U.HasLabel (a.iso e) ↔ U.HasLabel a := by
  have he : (a.iso e).iso e.symm = a := Meter.ext fun _ _ ↦ S.toPP.map_inv_hom e _
  exact ⟨fun h ↦ he ▸ h.iso e.symm, fun h ↦ h.iso e⟩

theorem hasLabel_cyl12 {a : S.Label (X ⊗ₒ Y) G} (hZ : 0 < S.mass Z) :
    U.HasLabel (a.cyl12 Z) ↔ U.HasLabel a := by
  rw [cyl12_eq, hasLabel_iso]
  exact ⟨fun h ↦ hasLabel_of_cyl h hZ, fun h ↦ h.cyl Z⟩

theorem hasLabel_cyl13 {a : S.Label (X ⊗ₒ Y) G} (hZ : 0 < S.mass Z) :
    U.HasLabel (a.cyl13 Z) ↔ U.HasLabel a := by
  rw [cyl13_eq, hasLabel_iso, hasLabel_cyl12 hZ]

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
  [S.Independent] [S.Complete]
  {u : S.Label X G} {v : S.Label Y G}

theorem hasLabel_of_cross_left (h : U.HasLabel (u.cross v)) (hv : U.HasLabel v)
    (hY : 0 < S.mass Y) : U.HasLabel u :=
  hasLabel_of_cyl (h.hasMul (hv.lcyl X) (u.cross_hasMul v)) hY

theorem hasLabel_of_cross_right (h : U.HasLabel (u.cross v)) (hu : U.HasLabel u)
    (hX : 0 < S.mass X) : U.HasLabel v :=
  hasLabel_of_lcyl (h.inv.hasMul (hu.cyl Y) (u.cross_hasMul v).inv_left) hX

theorem HasLabel.chain {w : S.Label Z G} (huv : U.HasLabel (u.cross v))
    (hvw : U.HasLabel (v.cross w)) (hY : 0 < S.mass Y) : U.HasLabel (u.cross w) := by
  have h' : U.HasLabel ((u.cross v).cyl12 Z) := by
    rw [cyl12_eq]
    exact (huv.cyl Z).iso _
  exact (hasLabel_cyl13 hY).mp (h'.hasMul (hvw.lcyl X) (u.triangle_cross v w))

end WireSys.Sub
end OAI.NumberTheory.Langlands
