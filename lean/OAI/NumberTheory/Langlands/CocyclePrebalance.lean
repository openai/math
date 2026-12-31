module

public import OAI.NumberTheory.Langlands.AmplificationAndReversal
public import OAI.NumberTheory.Langlands.CocycleBalance

/-!
# Pre-balancing a cocycle

Amplify from X to X ⊗ Y, and change gauge by a Haar label on Y.
This makes the cocycle balanced and doesn't change the splitting problem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands
open scoped Ac
open _root_.MeasureTheory Ctx

universe u
variable {C : Ac.{u}} [Tensor C] {S : WireSys C}
  {G : Type*} [Group G] [MeasurableSpace G]

section
variable {α : Type*} {X Y Z : Ctx α}

namespace WireSys
open Meter

theorem IsCocycle.bundleEquiv_place [MeasurableMul₂ G] [MeasurableInv G]
    [StandardBorelSpace G]
    (L : α → C) {p : S.Label (X.eval L ⊗ₒ X.eval L) G}
    (e : X.Emb Y) (hY : 0 < S.mass (Y.eval L))
    (h : S.IsCocycle _ p) :
    S.BundleEquiv _ p _ (p.place (e.pair e) L) := by
  intro T _ _ f
  rw [f.label_place]
  exact ((h.emb f).canSplit_place L e ((f.mass_eq _) ▸ hY)).symm

end WireSys

namespace Meter
attribute [local instance 90] polishSpace_of_lc
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [SecondCountableTopology G] [T2Space G] [CompactSpace G]
  [S.Complete] [S.Independent]

theorem law_place_mul_haar
    (L : α → C) {u : S.Label (X.eval L) G} (hu : u.law = haarProb G)
    (v : S.Label (Y.eval L) G) (hY : 0 < S.mass (Y.eval L))
    {e : X.Emb Z} {f : Y.Emb Z} (h : e.Disjoint f) (hZ : 0 < S.mass (Z.eval L)) :
    (u.place e L * v.place f L).law = haarProb G := by
  rw [← place_join_left L u h, ← place_join_right L v h]
  have hj := u.joint_cyl_lcyl v
  let w := u.cyl (Y.eval L) * v.lcyl (X.eval L)
  have hr : (u.pair v).Read w (fun p ↦ p.1 * p.2) := hj.left.mul hj.right
  have : (u.cyl (Y.eval L)).place (e.join f h) L * (v.lcyl (X.eval L)).place (e.join f h) L =
      w.place (e.join f h) L := (hj.push_mul _).symm
  rw [this, law_place _ _ _ hZ, hr.law_eq, law_pair, hu]
  have := v.law_prob hY
  exact haarProb_prod_map _ measurable_id

end Meter
end

namespace Meter
variable {X Y : C}

/-- Amplify an edge on X to an edge on X ⊗ Y. -/
abbrev amplify (p : S.Label (X ⊗ₒ X) G) (Y : C) :
    S.Label ((X ⊗ₒ Y) ⊗ₒ X ⊗ₒ Y) G :=
  let l := Emb.inl (.leaf X) (.leaf Y)
  p.place (l.pair l) id

variable (p : S.Label (X ⊗ₒ X) G) (v : S.Label Y G)

/-- Amplify and gauge by a spectator label. -/
abbrev prebalance [MeasurableMul₂ G] [MeasurableInv G] :
    S.Label ((X ⊗ₒ Y) ⊗ₒ X ⊗ₒ Y) G :=
  (p.amplify Y).gauge (v.lcyl X) (v.lcyl X)

end Meter

namespace PB
open Meter
variable {α : Type*} {X Y : Ctx α} (L : α → C)
  (p : S.Label ((X.pair X).eval L) G) (v : S.Label (Y.eval L) G)
  [S.Independent]

omit [Group G] in
theorem compat :
    (p.place (.pair (.inl X Y) (.inl X Y)) L).Gaugeable
      (X := (X.pair Y).eval L) (Y := (X.pair Y).eval L)
      (v.lcyl (X.eval L)) (v.lcyl (X.eval L)) := by
  rw [← place_inr]
  constructor
  · rw [← place_inl, place_place]
    exact commute_place _ _ _ (by rintro i (_|_) h <;> cases h)
  · rw [← place_inr, place_place]
    exact commute_place _ _ _ (by rintro i (_|_) h <;> cases h)

variable [S.Complete] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [SecondCountableTopology G] [T2Space G] [CompactSpace G]
attribute [local instance 90] polishSpace_of_lc

theorem law (hX : 0 < S.mass (X.eval L)) (hY : 0 < S.mass (Y.eval L))
    (hv : v.law = haarProb G) :
    ((p.place (.pair (.inl X Y) (.inl X Y)) L).gauge
      (X := (X.pair Y).eval L) (Y := (X.pair Y).eval L)
      (v.lcyl (X.eval L)) (v.lcyl (X.eval L))).law = haarProb G := by
  let Z := X.pair Y
  let B := X.pair Z
  let l := Emb.inl X Y
  let r := Emb.inr X Y
  let a := v.lcyl (X.eval L)
  let p' := p.place (l.pair l) L
  let q := p.place (.pair (.refl X) l) L
  let t := l.pair (.refl Z)
  let s := r.trans (.inl Z Z)
  have hc : Meter.Gaugeable (X := Z.eval L) (Y := Z.eval L) p' a a := compat ..
  have hz : 0 < S.mass (Z.eval L) := by
    rw [show Z.eval L = _ from eval_pair .., S.mass_tensor]; exact mul_pos hX hY
  have hb : 0 < S.mass (B.eval L) := by
    rw [show B.eval L = _ from eval_pair .., S.mass_tensor]; exact mul_pos hX hz
  have hzz : 0 < S.mass ((Z.pair Z).eval L) := by
    rw [eval_pair, S.mass_tensor]; exact mul_pos hz hz
  have eq : q.place t L = p' := by
    unfold q p'
    rw [place_place]
    exact congrArg (fun e ↦ p.place e L) (Emb.ext (by rintro (_|_) <;> rfl))
  have ea : a = v.place r L := (place_inr ..).symm
  have es : v.place s L = a.cyl (Z.eval L) := by
    rw [ea, ← place_inl, place_place]
  have et : ((a.lcyl (X.eval L))⁻¹).place t L = (a.lcyl (Z.eval L))⁻¹ := by
    have hx := place_lcyl L a (.refl Z) l
    rw [place_refl] at hx
    rw [place, push_inv]
    exact congrArg Inv.inv hx
  have cr := hc.right.symm.inv_right
  have hq : q.Commute (a.lcyl (X.eval L))⁻¹ := by
    rw [← eq, ← et] at cr
    exact (commute_push_iff (S.rankPlace_pos t hzz)).mp cr
  let w := q * (a.lcyl (X.eval L))⁻¹
  have ew : w.place t L = p' * (a.lcyl (Z.eval L))⁻¹ := by
    rw [← eq, ← et]
    exact hq.joint.push_mul _
  have dis : s.Disjoint t := by rintro i (_|_) h <;> cases h
  have hh := law_place_mul_haar L hv w hb dis hzz
  rw [es, ew, ← hc.left.assoc cr (a.commute_cyl_lcyl a).inv_right] at hh
  exact hh

end PB

variable {X Y : C} {p : S.Label (X ⊗ₒ X) G} {v : S.Label Y G}

omit [Group G] in
theorem Meter.gaugeable_amplify [S.Independent] (p : S.Label (X ⊗ₒ X) G) (v : S.Label Y G) :
    (p.amplify Y).Gaugeable (v.lcyl X) (v.lcyl X) :=
  PB.compat (X := leaf X) (Y := leaf Y) id p v

theorem Meter.mass_pos_of_law {A : Type*} [MeasurableSpace A]
    (m : S.Label X A) (h : IsProbabilityMeasure m.law) : 0 < S.mass X := by
  rw [WireSys.mass_pos_iff]
  cases subsingleton_or_nontrivial (S.pred X)
  · exact (NeZero.ne m.law m.law_zero).elim
  · assumption

namespace WireSys.IsCocycle

theorem bundleEquiv_prebalance [S.Complete] [S.Independent]
    [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
    (h : S.IsCocycle X p) (v : S.Label Y G) (hY : 0 < S.mass Y) :
    S.BundleEquiv X p (X ⊗ₒ Y) (p.prebalance v) := by
  have hz : 0 < S.mass (X ⊗ₒ Y) := by rw [mass_tensor]; exact mul_pos h.pos hY
  have ha : S.BundleEquiv X p (X ⊗ₒ Y) (p.amplify Y) :=
    h.bundleEquiv_place id (.inl (.leaf X) (.leaf Y)) hz
  intro T _ _ f
  exact (ha f).trans (BundleEquiv.gauge hz (p.gaugeable_amplify v) f)

attribute [local instance 90] polishSpace_of_lc

theorem prebalance [S.Independent] [S.Complete]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G] [CompactSpace G]
    (h : S.IsCocycle X p) (hv : v.law = haarProb G) :
    S.Balanced (X ⊗ₒ Y) (p.prebalance v) := by
  have hY := v.mass_pos_of_law (by rw [hv]; infer_instance)
  have hz : 0 < S.mass (X ⊗ₒ Y) := by rw [mass_tensor]; exact mul_pos h.pos hY
  have ha : S.IsCocycle _ (p.amplify Y) := h.place id (.inl (.leaf X) (.leaf Y)) hz
  exact ⟨ha.gauge (p.gaugeable_amplify v),
    PB.law (X := Ctx.leaf X) (Y := Ctx.leaf Y) id p v h.pos hY hv⟩

theorem effective [S.Independent] [S.Attained]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {p : S.Label (X ⊗ₒ X) G} {v : S.Label Y G}
    (h : S.IsCocycle X p) (he : EffectiveTheorem.{u}) (hv : v.law = haarProb G) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsCompactLie H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (q : S.Label ((X ⊗ₒ Y) ⊗ₒ X ⊗ₒ Y) H),
      S.Effective _ q ∧ S.BundleEquiv X p _ q := by
  obtain ⟨H, _, _, _, _, _, q, hq, eq⟩ := he (h.prebalance hv)
  refine ⟨H, _, _, inferInstance, _, inferInstance, q, hq, ?_⟩
  have hY := v.mass_pos_of_law (by rw [hv]; infer_instance)
  intro T _ _ f
  exact (h.bundleEquiv_prebalance v hY f).trans (eq f)

end WireSys.IsCocycle
end OAI.NumberTheory.Langlands
