module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Test
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street.Compare

/-!
# Either exit rail

Changing the exit rail in the P2 edge test. A priori this may
change the operator. The domain convention can stay as before:
twist at the end by the coefficient-only isomorphism between
the two choices of rail, via identification with Tδ. Exit
maps preserve cylinders outside that test position; preimages
of cylinder inputs won't see the change.

Supplement for `fc:contact:test`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_bot map_top map_sup map_inf

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {I : Type}

namespace Rack

open Stage

variable {T : Tray K I} {w : Shape I} (R : Rack T w)

/-- `false`: shared (first prime for both entry and exit).
`true`: usual. -/
@[expose] public def exitRail (d : T.D) (b : Bool) : Proj R.L :=
  (R.basic.proj (T.deck.j d) (T.fitF d) b).flip

/-- Identification of this rail by the opposite δ-projection. -/
public theorem exit_compl (d b) :
    IsCompl (R.exitRail d b).A (R.rail (T.c d) (!b) (T.deck.A d).mass) := by
  cases b
  · exact R.basic.compl_rail _ _ _ (T.nonneg d) (T.well.pos d).le
      ((add_comm ..).trans (T.well.width d))
  · exact (R.basic.compl_rail _ _ _ (T.well.pos d).le (T.nonneg d) (T.well.width d)).symm

/-- A lattice term cylinder: very specifically, built away from d. -/
@[expose] public def Outside (d : T.D) :=
  R.toStage.Built Set.univ ({T.c d} : Set _)ᶜ

variable {d : T.D}

public theorem outside_split {Y} (h : R.Outside d Y)
    {p} (hp : p = (R.pair d).entry ∨ ∃ b, p = R.exitRail d b) :
    Y = (p.A ⊓ Y) ⊔ (p.K ⊓ Y) := by
  apply p.splits_iff.mp
  rcases hp with rfl|⟨b,rfl⟩
  · exact (R.splits (d := d) (by simp) h).1
  · apply (Proj.flip_splits _).mpr
    exact R.basic.splits (by simp) h _ _ b

lemma exit_pre {Y} (h : R.Outside d Y) (b) :
    (R.exitRail d b).op.pre Y = (R.pair d).ret.K ⊔ Y := by
  let p := R.exitRail d b
  change p.K ⊔ (p.A ⊓ Y) = p.K ⊔ Y
  apply le_antisymm (sup_le_sup_left inf_le_right _)
  refine sup_le le_sup_left ?_
  exact (R.outside_split h (.inr ⟨b,rfl⟩)).le.trans
    (sup_le le_sup_right (inf_le_left.trans le_sup_left))

/-- Preimage of Y-on-domain under the d-th test with exit b.
For outside Y, the final twist (chip-only identification)
carries the Y cylinder identically, so thick stage
computation is ordinary preimage through the two projections. -/
@[expose] public def crossed (d : T.D) (b : Bool) (Y : R.L) :=
  R.circuit.sys.dom ⊓ (R.pair d).entry.op.pre ((R.exitRail d b).op.pre Y)

lemma crossed_eq {Y} (h : R.Outside d Y) (x : R.Out)
    (hx : x.val = R.circuit.sys.dom ⊓ Y) (b) :
    ((R.test d).pre x).val = R.crossed d b Y := by
  let S := R.circuit.sys
  have hh : S.dom ≤ (S.op d).pre S.dom :=
    ((S.op d).gc _ _).mp (S.fix_dom d)
  change S.dom ⊓ (S.op d).pre x.val = _
  rw [hx, End.pre_inf]
  erw [← inf_assoc, inf_eq_left.mpr hh]
  change R.crossed d true Y = _
  rw [crossed, crossed, exit_pre R h, exit_pre R h]

end Rack

namespace Film

variable [Fintype I] {ι : Type} {U : UFrame ι} {T : ι → Tray K I} {w : Shape I}
    {R : ∀ n, Rack (T n) w} (X : Film U R)

/-- Certificate of y being the preimage of x through the test with
exit choice b. Note in particular we require x be represented by
cylinders built away from the test position! -/
@[expose] public def Crosses (d : ∀ n, Option (T n).D) (b : Bool) (x y : X.L) : Prop :=
  ∃ x' y', X.cls x' = x ∧ X.cls y' = y ∧
    ∀ᶠ n in U.f, ∃ e Y, d n = some e ∧ (R n).Outside e Y ∧
      (x' n).val = (R n).circuit.sys.dom ⊓ Y ∧
      (y' n).val = (R n).crossed e b Y

variable (d : ∀ n, Option (T n).D)

lemma crosses_eq {b x y} (h : X.Crosses d b x y) :
    y = (X.step d).pre x := by
  obtain ⟨x', y', rfl, rfl, h⟩ := h
  rw [Film.step, Roll.pre]
  apply X.cong
  filter_upwards [h] with n hn
  obtain ⟨e,Y,en,hy,hx,eq⟩ := hn
  rw [en]
  exact System.Stable.ext (eq.trans ((R n).crossed_eq hy (x' n) hx b).symm)

lemma pad_crosses
    {B : ι → Tray K I} {R' : ∀ n, Rack (B n) w} (Y : Film U R')
    {r : ∀ n, (B n).Route (T n) (.refl _) 1}
    (p : ∀ n, (R' n).Placement (R n) (r n))
    (he : ∀ᶠ n in U.f, ∃ e, d n = some e ∧ (T n).c e ∉ Set.range (r n).g)
    (u : Y.L) (b : Bool) :
    X.Crosses d b (Y.pad X p u) ((X.step d).pre (Y.pad X p u)) := by
  obtain ⟨u,rfl⟩ := Y.onto u
  rw [pad_cls,Film.step,Roll.pre]
  refine ⟨_, _, rfl, rfl, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨e,en,miss⟩ := hn
  let Z := (p n).map (u n).val
  have hZ : (R n).Outside e Z :=
    ((p n).built _).mono (Set.subset_univ _) (Set.subset_compl_singleton_iff.mpr miss)
  refine ⟨e,Z,en,hZ,(p n).lift_inf _,?_⟩
  rw [en]
  exact (R n).crossed_eq hZ _ ((p n).lift_inf _) b

end Film

namespace Tray

variable (T : Tray K I)

open Classical in
def keep (p : T.C → Prop) : Tray K I where
  C := {c // p c}
  D := {d // p (T.c d)}
  v := ⟨fun c => T.v.label c, fun c => T.v.pos c⟩
  deck := {
    i := fun d => T.deck.i d
    j := fun d => T.deck.j d
    A := fun d => T.deck.A d
    F := fun d => T.deck.F d
    c := ⟨fun d => ⟨_, d.2⟩, fun _ _ e => Subtype.ext (T.c.injective (Subtype.ext_iff.mp e))⟩ }
  well := ⟨fun d => T.well.pos d, fun d => T.well.width d⟩

def keepRoute (p : T.C → Prop) : (T.keep p).Route T (.refl _) 1 where
  g := ⟨Subtype.val, Subtype.val_injective⟩
  step := Subtype.val
  cartridge _ := rfl
  chip _ := rfl
  src _ := rfl
  tgt _ := rfl
  entry _ := (Light.right_one _).symm
  exit _ := (Light.right_one _).symm
  fresh d hd := by
    rintro ⟨⟨c,h⟩,he⟩
    change c = T.c d at he
    exact hd ⟨⟨d, he ▸ h⟩, rfl⟩

end Tray

variable {ι : Type} {U : UFrame ι} {T : ι → Tray K I}
variable {i j k l : I} {r s : Ray K}

omit [CompactSpace K] in
theorem Ray.move_foot (r s : Ray K) : ∃ t : Ray K, t.val = r.val ∧ t.foot ≠ s.foot := by
  obtain ⟨z,hz⟩ := exists_ne s.foot
  refine ⟨⟨z,r.val.turned z⁻¹⟩, ?_, hz⟩
  change (r.val.turned z⁻¹).turned z = _
  ext
  simp [← mul_assoc,(TimeGroup.scale_pos z).ne']

variable [T2Space K]

theorem Signal.idx_ne (a : Signal U T i j r) (b : Signal U T k l s) (ne : r.foot ≠ s.foot) :
    ∀ᶠ n in U.f, a.idx n ≠ b.idx n := by
  obtain ⟨u,v,ou,ov,x,y,h⟩ := t2_separation ne
  filter_upwards [a.entries,b.entries,
    a.thin.eventually (eventually_thin _ (ou.mem_nhds x) one_pos),
    b.thin.eventually (eventually_thin _ (ov.mem_nhds y) one_pos)] with n hn gn au bv he
  obtain ⟨d,an⟩ := hn
  obtain ⟨e,bn⟩ := gn
  obtain rfl := Option.some.inj (an.val.symm.trans (he.trans bn.val))
  rw [← an.A] at au
  rw [← bn.A] at bv
  have z : (T n).deck.A d = 0 := by
    ext t
    by_contra nt
    have ht := subset_tsupport _ (Function.mem_support.mpr nt)
    exact Set.disjoint_left.mp h (au.1 ht) (bv.1 ht)
  have := (T n).well.pos d
  rw [z] at this
  change 0 < (0 : Profile K).mass at this
  simp at this

namespace Engine

variable [SecondCountableTopology K] [Fintype I] {w : Shape I} [HasRoll] [U.CI]
  {S : Site K} (E : Engine S)

/-- Observable subobjects. Old-test-word preimages of downsets. -/
public inductive Reflection : ((E.street U T).b w).L → Prop where
  | cut {s : _} (hs : UpperEvent s) : Reflection (((E.street U T).b w).cube.cut s)
  | through {i j : I} {r : Ray K} (a : Signal U T i j r) (h : i = j → r.val.Away)
      {x : _} (hx : Reflection x) : Reflection (((E.test a).act w).pre x)

variable {E} {x y : ((E.street U T).b w).L}

omit [T2Space K] in
lemma Reflection.agree (hx : E.Reflection x)
    (a : Signal U T i j r) (b : Signal U T k l s)
    (h : (E.test a).kerMark = (E.test b).kerMark) :
    ((E.test a).act w).pre x = ((E.test b).act w).pre x := by
  induction hx with
  | cut _ => exact Street.Action.pre_eq h ⟨_,rfl⟩
  | through c _ _ ih =>
    rw [← LocalLaw.RMap.mul_pre,← LocalLaw.RMap.mul_pre,
      ← Street.Action.mul_act,← Street.Action.mul_act,
      (E.tests_commute c a).eq,(E.tests_commute c b).eq,
      Street.Action.mul_act,Street.Action.mul_act,LocalLaw.RMap.mul_pre,LocalLaw.RMap.mul_pre,ih]

-- Erase the queried position.
def avoid (q : Signal U T k l s) (n : ι) (c : (T n).C) :=
  ∀ d, q.idx n = some d → c ≠ (T n).c d

omit [SecondCountableTopology K] [Fintype I] [HasRoll] [U.CI] in
lemma avoid_step {q : Signal U T k l s} {a : Signal U T i j r}
    (ne : r.foot ≠ s.foot) :
    ∃ e : ∀ n, Option ((T n).keep (avoid q n)).D, ∀ᶠ n in U.f, a.idx n =
      Option.map ((T n).keepRoute (avoid q n)).step (e n) := by
  classical
  have he (n) (h : a.idx n ≠ q.idx n) :
      ∃ o, a.idx n = Option.map ((T n).keepRoute (avoid q n)).step o := by
    cases hk : a.idx n with
    | none => exact ⟨none,rfl⟩
    | some d =>
      have hd : avoid q n ((T n).c d) := by
        intro d' he e
        obtain rfl := (T n).c.injective e
        exact h (hk.trans he.symm)
      exact ⟨some ⟨d,hd⟩,rfl⟩
  choose! e he using he
  exact ⟨e, (a.idx_ne q ne).mono he⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Observable input lies in range even after erasing one position:
replace every old test occurring with a clone (chosen by foot) avoiding that
position. Then realize by padding from the erasure. -/
lemma Reflection.removed (hx : E.Reflection x) (c : Catalog U T)
    (q : Signal U T k l s) :
    x ∈ Set.range
      ((E.film U (fun n => (T n).keep (avoid q n)) w).pad (E.film U T w)
        (E.placeOne (fun n => (T n).keepRoute (avoid q n)) (fun _ => rfl))) := by
  let p := E.placeOne (w := w) (v := w)
    (fun n => (T n).keepRoute (avoid q n)) (fun _ => rfl)
  induction hx with
  | cut hs =>
    exact ⟨_, (E.pad_cube U p hs).trans (by simp)⟩
  | @through i j r a away x hx ih =>
    obtain ⟨t,v,ne⟩ := Ray.move_foot r s
    let b := c i j t
    have ha : E.Play i j r.val (E.test a) := .test _ _ _ a away
    have hb : E.Play i j r.val (E.test b) :=
      v ▸ Play.test i j t b (by rw [v]; exact away)
    rw [hx.agree a b ((ha.kernel c).trans (hb.kernel c).symm)]
    obtain ⟨e,he⟩ := avoid_step (q := q) (a := b) ne
    obtain ⟨u,rfl⟩ := ih
    exact ⟨_, Film.pad_pre _ _ p he u⟩

/-- One step of the transfer: on every old-word preimage of a downset,
evaluation through the new test is possible and gives the same result. -/
theorem Reflection.crosses (hx : E.Reflection x) (c : Catalog U T)
    (q : Signal U T k l s) (b) :
    (E.film U T w).Crosses q.idx b x y ↔
      y = ((E.test q).act w).pre x := by
  refine ⟨(E.film U T w).crosses_eq _, ?_⟩
  rintro rfl
  obtain ⟨u,rfl⟩ := hx.removed c q
  apply Film.pad_crosses
  filter_upwards [q.entries] with n hn
  obtain ⟨d,hd⟩ := hn
  refine ⟨d,hd.val,?_⟩
  rintro ⟨⟨c,hc⟩,e⟩
  exact hc d hd.val e

variable (E)

omit [T2Space K] in
public lemma reflected_bot :
    E.Reflection (⊥ : ((E.street U T).b w).L) := by
  rw [← ((E.street U T).b w).cube.cut_empty]
  exact .cut .empty

public lemma reflected_slit (c : Catalog U T) (ne : i ≠ j)
    {F A} (h : E.IsSlit (U := U) (V := T) i j F A) :
    E.Reflection (A.val w) := by
  have z := E.test_isSlit (c i j F.ray)
  rw [Light.ray_val] at z
  rw [h.unique z ne]
  exact .through _ (fun g => (ne g).elim) E.reflected_bot

/-- A product and the relation certifying its new preimage calculations;
generated by tests each with either of the two exit rails. -/
public inductive Replica : (E.street U T).Action →
    (((E.street U T).b w).L → ((E.street U T).b w).L → Prop) → Prop where
  | one : Replica 1 Eq
  | single {i j : I} {r : Ray K} (a : Signal U T i j r) (h : i = j → r.val.Away) (b : Bool) :
      Replica (E.test a) ((E.film U T w).Crosses a.idx b)
  | mul {A B : _} {P Q : _} : Replica A P → Replica B Q →
      Replica (A * B) (fun x z => ∃ y, P x y ∧ Q y z)

variable {E}

omit [T2Space K] in
lemma Replica.reflect {A P} (h : E.Replica (w := w) A P) (hx : E.Reflection x) :
    E.Reflection ((A.act w).pre x) := by
  induction h generalizing x with
  | one => exact hx
  | single a h _ => exact .through a h hx
  | mul _ _ ha hb => exact hb (ha hx)

public theorem Replica.pre {A P} (h : E.Replica A P) (c : Catalog U T) (hx : E.Reflection x) :
    P x y ↔ y = (A.act w).pre x := by
  induction h generalizing x y with
  | one => exact eq_comm
  | single a _ b => exact hx.crosses c a b
  | mul ha _ aa bb =>
    simp_rw [aa hx, exists_eq_left]
    exact bb (ha.reflect hx)

public theorem Replica.bounds {A P} (h : E.Replica A P) (c : Catalog U T)
    (hx : E.Reflection x) (hp : P x y) (z) :
    x ≤ y ∧ ((A.act w).img z ≤ x ↔ z ≤ y) ∧ gap ((A.act w).img z) x = gap z y := by
  rw [(h.pre c hx).mp hp]
  exact ⟨(A.act w).le_pre x, (A.act w).gc z x, (A.act w).gap_img z x⟩

end Engine
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
