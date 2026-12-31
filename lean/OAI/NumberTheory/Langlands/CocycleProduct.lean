module

public import OAI.NumberTheory.Langlands.AmplificationAndReversal
public import OAI.NumberTheory.Langlands.CocycleMap
public import OAI.NumberTheory.Langlands.WireSys.Compact

/-!
# Product of two cocycles

A product on the tensor of the two wires represents the conjunction of
the two splitting problems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open Meter

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableMul₂ G] [MeasurableMul₂ H] [MeasurableMul₂ (G × H)]

theorem Meter.law_prod_place {C : Ac} [Tensor C] {S : WireSys C} [S.Independent] [S.Complete]
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]
    {α : Type*} {x y z : Ctx α} (L : α → C)
    (m : S.Label (x.eval L) A) (n : S.Label (y.eval L) B)
    {e : x.Emb z} {f : y.Emb z} (h : e.Disjoint f) (hz : 0 < S.mass (z.eval L)) :
    ((m.place e L).prod (n.place f L)).law = m.law.prod n.law := by
  rw [← place_join_left L m h, ← place_join_right L n h]
  have he : ((m.cyl _).place (e.join f h) L).prod ((n.lcyl _).place (e.join f h) L) =
      (m.pair n).place (e.join f h) L := ((m.joint_cyl_lcyl n).push_prod _).symm
  rw [he, law_place _ _ _ hz, law_pair]

theorem Meter.hasMul_of_proj
    [StandardBorelSpace G] [StandardBorelSpace H]
    {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α] [RankCC α]
    {x y z : Meter α (G × H)}
    (hl : x.fst.HasMul y.fst z.fst) (hr : x.snd.HasMul y.snd z.snd)
    (hlr : x.fst.Commute y.snd) (hrl : x.snd.Commute y.fst) :
    x.HasMul y z := by
  have hj : x.Joint y := by
    rw [← prod_fst_snd x, ← prod_fst_snd y]
    exact ((hl.joint.commute.prod_right hlr y.joint_fst_snd).prod_left
      (hrl.prod_right hr.joint.commute y.joint_fst_snd) x.joint_fst_snd).joint
  exact ⟨hj, ext_prod
    ((hj.map_mul Prod.fst measurable_fst (fun _ _ ↦ rfl)).trans hl.eq)
    ((hj.map_mul Prod.snd measurable_snd (fun _ _ ↦ rfl)).trans hr.eq)⟩

variable {C : Ac} [Tensor C] {S T : WireSys C} {X Y : C}
  [StandardBorelSpace G] [StandardBorelSpace H]

theorem WireSys.isCocycle_of_proj [S.Complete] {p : S.Label (X ⊗ₒ X) (G × H)}
    (hl : S.IsCocycle X p.fst) (hr : S.IsCocycle X p.snd)
    (hlr : (p.fst.cyl12 X).Commute (p.snd.lcyl X))
    (hrl : (p.snd.cyl12 X).Commute (p.fst.lcyl X)) :
    S.IsCocycle X p := by
  refine ⟨hl.pos, hasMul_of_proj ?_ ?_ ?_ ?_⟩
  · simp only [fst_push, cyl12, lcyl, cyl13]; exact hl.triangle
  · simp only [snd_push, cyl12, lcyl, cyl13]; exact hr.triangle
  · simpa only [fst_push, snd_push, cyl12, lcyl]
  · simpa only [fst_push, snd_push, cyl12, lcyl]

namespace Combine
open Ctx

variable {α : Type*} {x y : Ctx α} (L : α → C)
  [S.Independent] [S.Complete]

theorem positioned
    {p : S.Label ((x.pair x).eval L) G}
    {q : S.Label ((y.pair y).eval L) H}
    (hp : S.IsCocycle (x.eval L) p)
    (hq : S.IsCocycle (y.eval L) q) :
    let l := Emb.inl x y
    let r := Emb.inr x y
    let a := p.place (l.pair l) L
    let b := q.place (r.pair r) L
    a.Joint b ∧ S.IsCocycle ((x.pair y).eval L) (a.prod b) := by
  intro l r a b
  have hj : a.Joint b := (commute_place _ _ _
    (by rintro (_|_) (_|_) h <;> cases h)).joint
  have hz : 0 < S.mass ((x.pair y).eval L) := by
    rw [eval_pair, S.mass_tensor]; exact mul_pos hp.pos hq.pos
  refine ⟨hj, S.isCocycle_of_proj ?_ ?_ ?_ ?_⟩
  · rw [hj.fst_prod]; exact hp.place L l hz
  · rw [hj.snd_prod]; exact hq.place L r hz
  · rw [hj.fst_prod, hj.snd_prod]
    unfold a b
    rw [← place_12, ← place_inr, place_place, place_place]
    exact commute_place _ _ _ (by rintro (_|_) (_|_) h <;> cases h)
  · rw [hj.fst_prod, hj.snd_prod]
    unfold a b
    rw [← place_12, ← place_inr, place_place, place_place]
    exact commute_place _ _ _ (by rintro (_|_) (_|_) h <;> cases h)

end Combine

variable [MeasurableInv G] [MeasurableInv H] [MeasurableInv (G × H)]

theorem WireSys.splits_of_proj [S.Complete] [S.Independent]
    {p : S.Label (X ⊗ₒ X) (G × H)} {u : S.Label X (G × H)}
    (hl : S.Splits X p.fst u.fst)
    (hr : S.Splits X p.snd u.snd) :
    S.Splits X p u :=
  ext_prod
    (hl.trans (u.map_edge (MonoidHom.fst G H) measurable_fst).symm)
    (hr.trans (u.map_edge (MonoidHom.snd G H) measurable_snd).symm)

namespace Combine
open Ctx
variable {α : Type*} {x y : Ctx α} (L : α → C)

theorem canSplit [S.Independent] [S.Attained]
    {p : S.Label ((x.pair x).eval L) G}
    {q : S.Label ((y.pair y).eval L) H}
    {w : S.Label (((x.pair y).pair (x.pair y)).eval L) (G × H)}
    (hp : S.IsCocycle (x.eval L) p)
    (hq : S.IsCocycle (y.eval L) q)
    (hl : w.fst = p.place ((Emb.inl x y).pair (.inl x y)) L)
    (hr : w.snd = q.place ((Emb.inr x y).pair (.inr x y)) L) :
    S.CanSplit ((x.pair y).eval L) w ↔
      S.CanSplit (x.eval L) p ∧ S.CanSplit (y.eval L) q := by
  let l := Emb.inl x y
  let r := Emb.inr x y
  constructor
  · intro h
    have hz : 0 < S.mass ((x.pair y).eval L) := by
      rw [eval_pair, S.mass_tensor]; exact mul_pos hp.pos hq.pos
    exact ⟨(hp.canSplit_place L l hz).mp (hl ▸
      (show S.CanSplit _ w.fst from h.map (MonoidHom.fst G H) measurable_fst)),
      (hq.canSplit_place L r hz).mp (hr ▸
      (show S.CanSplit _ w.snd from h.map (MonoidHom.snd G H) measurable_snd))⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hj : (u.place l L).Joint (v.place r L) :=
      (commute_place _ _ _ (Emb.disjoint_inl_inr x y)).joint
    exact ⟨(u.place l L).prod (v.place r L), WireSys.splits_of_proj
      (by rw [hl, hj.fst_prod]; exact hu.place L l)
      (by rw [hr, hj.snd_prod]; exact hv.place L r)⟩

theorem exists_bundle [S.Independent] [S.Complete]
    {p : S.Label ((x.pair x).eval L) G}
    {q : S.Label ((y.pair y).eval L) H}
    (hp : S.IsCocycle (x.eval L) p)
    (hq : S.IsCocycle (y.eval L) q) :
    ∃ w : S.Label (((x.pair y).pair (x.pair y)).eval L) (G × H),
      S.IsCocycle ((x.pair y).eval L) w ∧ w.law = p.law.prod q.law ∧
      ∀ {E : WireSys C} [E.Independent] [E.Attained] (f : S.Emb E),
        E.CanSplit ((x.pair y).eval L) (f.label w) ↔
        E.CanSplit (x.eval L) (f.label p) ∧ E.CanSplit (y.eval L) (f.label q) := by
  obtain ⟨hj, hw⟩ := positioned L hp hq
  refine ⟨_, hw, law_prod_place _ _ _ (by rintro (_|_) (_|_) h <;> cases h) ?_, ?_⟩
  · rw [eval_pair, S.mass_tensor]
    exact mul_pos hw.pos hw.pos
  intro E _ _ f
  apply canSplit L (hp.emb f) (hq.emb f)
  · rw [← f.label_place, WireSys.Emb.label, fst_push, hj.fst_prod]
  · rw [← f.label_place, WireSys.Emb.label, snd_push, hj.snd_prod]

end Combine

/-- Package two cocycles as one: an attained extension splits it if and only if
it splits each of the original two. -/
theorem WireSys.IsCocycle.exists_product [S.Independent] [S.Complete]
    {p : S.Label (X ⊗ₒ X) G} {q : S.Label (Y ⊗ₒ Y) H}
    (hp : S.IsCocycle X p) (hq : S.IsCocycle Y q) :
    ∃ w : S.Label ((X ⊗ₒ Y) ⊗ₒ X ⊗ₒ Y) (G × H),
      S.IsCocycle (X ⊗ₒ Y) w ∧ w.law = p.law.prod q.law ∧
      ∀ {E : WireSys C} [E.Independent] [E.Attained] (f : S.Emb E),
        E.CanSplit (X ⊗ₒ Y) (f.label w) ↔
        E.CanSplit X (f.label p) ∧ E.CanSplit Y (f.label q) :=
  Combine.exists_bundle (x := .leaf X) (y := .leaf Y) id hp hq

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac

theorem Balanced.exists_product {C : Ac} [Tensor C] {S : WireSys C}
    [S.Independent] [S.Complete] {X Y : C}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [PolishSpace H] [MeasurableSpace H] [BorelSpace H]
    {p : S.Label (X ⊗ₒ X) G} {q : S.Label (Y ⊗ₒ Y) H}
    (hp : S.Balanced X p) (hq : S.Balanced Y q) :
    ∃ w : S.Label ((X ⊗ₒ Y) ⊗ₒ X ⊗ₒ Y) (G × H),
      S.Balanced (X ⊗ₒ Y) w ∧
      ∀ {E : WireSys C} [E.Independent] [E.Attained] (f : S.Emb E),
        E.CanSplit (X ⊗ₒ Y) (f.label w) ↔
        E.CanSplit X (f.label p) ∧ E.CanSplit Y (f.label q) := by
  obtain ⟨w, hw, hl, hs⟩ := hp.toIsCocycle.exists_product hq.toIsCocycle
  exact ⟨w, ⟨hw, by rw [hl, hp.law, hq.law, haarProb_prod]⟩, hs⟩

end OAI.NumberTheory.Langlands.WireSys
