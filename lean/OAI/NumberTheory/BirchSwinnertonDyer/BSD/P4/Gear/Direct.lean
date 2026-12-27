module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hdr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RotorPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.TameE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelRes

/-!
# Direct leg quote for literal single-root steps

The aim is a particular map from E (high at some cap) to our hot slot
at relative pole zero. We want both it and a section priced. It's
"direct" in that there's no horizontal splitting involved; just
restriction and inverting a pole increase.

* At a fixed unary bearing, both the wide E value (high) and the hot
  slot are under strict capture. So it's enough to buy the quote once,
  on-window. To produce it we want a pin isomorphism and an epimorphic
  projection at high pole (`has_of_capture` through `smooth_eventually`).
* Extend by spectator factors (`direct`). `Has.extend` does the
  pricing work: no peeling estimates needed on Z (the high slot),
  only on X (high E) and Y (hot slot).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear

open _root_.CategoryTheory CategoryTheory Log SharedCat P2 LegTwist Rect Filter

variable {C : Context} {I : Type} {u : I → ℝ}

namespace Direct

abbrev Q (X : Dress C) := X.rawG (.rat _)
abbrev res (X Y : Dress C) : Q X ⟶ Q Y :=
  (Glass.rat C.R).push.map (X.res Y)
abbrev spread (C : Context) (s : Set ℝ) :=
  C.R.paletteAQ.live (C.model.spread s)
abbrev knot (X S X' : Dress C) := X.peelG S X' (.rat _)

/-- A leg quote (on rational representatives) goes from X (E at the
cap) directly to Y (hot at zero). Z is the common target
(the hot slot at the cap). It asks for a triangle through Z and a section. -/
structure Quote (X Y Z : Dress C) where
  f : Q X ⟶ Q Y
  g : Q Y ⟶ Q X
  sec : g ≫ f = 𝟙 _
  triangle : f ≫ res Y Z = res X Z

structure Local {X Y Z : Dress C} (q : Quote X Y Z) : Prop where
  xz : X.cell.Refines Z.cell
  yz : Y.cell.Refines Z.cell
  overF : q.f.over (spread C Y.support)
  overG : q.g.over (spread C Y.support)

structure Paid (u : I → ℝ) {X Y Z : I → Dress C}
    (q : ∀ i, Quote (X i) (Y i) (Z i)) : Prop where
  goodF : (cold C).Good (.basic u) (VP.matrices fun i => (q i).f)
  goodG : (cold C).Good (.basic u) (VP.matrices fun i => (q i).g)

/-- Unary quote, priced and local. -/
def Has (u : I → ℝ) (X Y Z : I → Dress C) : Prop :=
  ∃ q : ∀ i, Quote (X i) (Y i) (Z i), Paid u q ∧ ∀ i, Local (q i)

theorem Has.cover {X Y Z : I → Dress C} {α : Type} [Finite α] (k : I → α)
    (h : ∀ a, Has (fun i : {i // k i = a} => u i)
      (X ∘ Subtype.val) (Y ∘ Subtype.val) (Z ∘ Subtype.val)) :
    Has u X Y Z := by
  choose q g l using h
  let z (i : I) : Quote (X i) (Y i) (Z i) := q _ ⟨i, rfl⟩
  have e (a) : (fun i : {i // k i = a} => z i) = q a := by
    funext ⟨i, h⟩
    subst a; rfl
  refine ⟨z, ⟨?_, ?_⟩, fun _ => l _ _⟩
  all_goals
    apply Plot.Good.cover (fun a => {i | k i = a}) (fun _ => ⟨_, rfl⟩)
    intro a
    have this := g a
    rw [← e] at this
  · exact this.goodF
  · exact this.goodG

theorem res_peel {X S Z X' Z' : Dress C} (x : Dress.Peel X S X') (z : Dress.Peel Z S Z')
    (r : X.cell.Refines Z.cell) :
    res X' Z' = (knot X S X').map (knot Z S Z') (res X Z) (𝟙 _) := by
  rw [res, x.res_left z r]
  erw [Knot.push_map, CategoryTheory.Functor.map_id]

section

variable {X Y Z S X' Y' Z' : Dress C} {q : Quote X Y Z}

private theorem over (y : Dress.Peel Y S Y') : (Q S).over (spread C S.support) :=
  fun _ _ => C.R.aAQ_mem_aqSupport.mpr (y.y.over ..)

private theorem cross (y : Dress.Peel Y S Y') :
    Cross (spread C Y.support) (spread C S.support)
      (C.R.paletteAQ.live (C.model.spread Y.support ∪ C.model.spread S.support)) :=
  C.R.paletteAQ.live.crossUnion
    (C.model.spread_disjoint y.x.block.subset y.y.block.subset y.disjoint)

def Local.extend (h : Local q)
    (x : Dress.Peel X S X') (y : Dress.Peel Y S Y') (z : Dress.Peel Z S Z') :
    Quote X' Y' Z' where
  f := (knot X S X').map (knot Y S Y') q.f (𝟙 _)
  g := (knot Y S Y').map (knot X S X') q.g (𝟙 _)
  sec := by
    erw [(x.tightG _).map_comp' _ _ (cross y) (over y) h.overG (over y).id]
    rw [q.sec, Category.comp_id]
    exact (y.tightG _).map_id
  triangle := by
    rw [res_peel y z h.yz, res_peel x z h.xz]
    erw [(y.tightG _).map_comp' _ _ (cross y) (over y) h.overF (over y).id]
    rw [q.triangle, Category.comp_id]

end

theorem Has.extend {X Y Z S X' Y' Z' : I → Dress C} (h : Has u X Y Z)
    (x : ∀ i, Dress.Peel (X i) (S i) (X' i))
    (y : ∀ i, Dress.Peel (Y i) (S i) (Y' i))
    (z : ∀ i, Dress.Peel (Z i) (S i) (Z' i))
    (tx : Knot.Tame (cold C) (.basic u) (fun i => knot (X i) (S i) (X' i)))
    (ty : Knot.Tame (cold C) (.basic u) (fun i => knot (Y i) (S i) (Y' i)))
    (gs : (cold C).Good (.basic u) (VP.pmatrix fun i => Q (S i))) :
    ∃ q : ∀ i, Quote (X' i) (Y' i) (Z' i), Paid u q :=
  let ⟨_, g, l⟩ := h
  ⟨fun i => (l i).extend (x i) (y i) (z i),
    tx.map ty g.goodF gs, ty.map tx g.goodG gs⟩

end Direct

namespace Rotor

open Direct

variable (r : Rotor C I)

theorem has_of_capture (u : I → ℝ)
    {x y z : r.W.Box} {X Y Z : I → Dress C}
    (cx : x.CapturesG (.rat _) X) (cy : y.CapturesG (.rat _) Y) (cz : z.CapturesG (.rat _) Z)
    (sx : cx.Strict) (sy : cy.Strict) (foot : ∀ i, (Y i).support = r.aux i)
    (xz : x.Refines z) (yz : y.Refines z)
    (epi : Epi (xz.sendsG (.rat _)).hom)
    (iso : IsIso (yz.sendsG (.rat _)).hom) :
    Has u X Y Z := by
  have a := cx.lifts_resG cz xz
  have b := cy.lifts_resG cz yz
  have ea := a.epi.mp epi
  have eb := b.epi.mp inferInstance
  have mb := b.mono.mp inferInstance
  let f := a.hom ≫ section_ b.hom
  have t : f ≫ b.hom = a.hom := by simp [f]
  let g := b.hom ≫ section_ a.hom
  have s : g ≫ f = 𝟙 _ := by
    rw [← cancel_mono b.hom, Category.assoc, t]
    simp [g]
  refine ⟨fun i => ⟨f.raw i, g.raw i, congrArg (VP.eval i).map s, congrArg (VP.eval i).map t⟩,
    ⟨cold_good_of_zero C u ((VP.good_iff_concrete sx sy _).mp f.good),
      cold_good_of_zero C u ((VP.good_iff_concrete sy sx _).mp g.good)⟩, fun i => ?_⟩
  refine ⟨(cx.sees i).refines (cz.sees i) xz, (cy.sees i).refines (cz.sees i) yz, ?_, ?_⟩
  · rw [foot]; exact f.over i
  · rw [foot]; exact g.over i

structure Bearing (C : Context) (x : ℝ) (d : Pole) (w : Wrd Unit) (R : Ribbon) : Prop where
  valid : R.Valid C
  root : R.star.root = x
  base : R.base x = d
  scale : R.scale = 1
  coeff : R.coeff = w
  axes : R.axes C ⊆ {x}

theorem Bearing.axis {x d w R} (h : Bearing C x d w R) :
    x ∈ C.model.axes :=
  h.root ▸ h.valid.subset (R.root_live _)

theorem Bearing.off {x d w R} (h : Bearing C x d w R) {y} (n : y ≠ x) :
    R.base y = C.R.ref :=
  not_not.mp (fun m => n (h.axes (Or.inr m)))

theorem Bearing.empty {x d w R} (h : Bearing C x d w R) :
    R.leaves = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y m
  obtain ⟨a, b⟩ := R.mem_leaves.mp m
  exact b ((show y = x from h.axes (Or.inl a)).trans h.root.symm)

def pose : r.W.Pose := ⟨(), [], by simp⟩

variable {d : Pole} {w : Wrd Unit} {R : I → Ribbon}

theorem lays (h : ∀ i, Bearing C (r.x i) d w (R i)) : r.pose.Lays R := by
  refine ⟨.make ⟨?_, ?_, ?_, ?_, ?_⟩ (fun i => (h i).valid) (.inl r.bounded.light)
    (fun i => (h i).axes.trans (r.range i).ge),
    fun i => (h i).root.symm, fun i => ((h i).empty).symm⟩
  · refine ((Controlled.const _ d).ite (.const _ C.R.ref)
      (fun j => j.2 = r.x j.1)).congr ?_
    rintro ⟨i, y⟩
    by_cases e : y = r.x i
    · simpa [e] using (h i).base.symm
    · simpa [e] using ((h i).off e).symm
  · exact (Spoke.Ctrl.zero _).congr
      (fun _ => (Ribbon.edge_of_notMem _ (by simp [(h _).empty])).symm)
  · erw [funext fun i => (h i).coeff]; exact .const ..
  · simp_rw [fun i => (h i).scale]; exact .const ..
  · simp_rw [fun i => (h i).scale]; exact .const ..

abbrev ambient (d : Pole) (w : Wrd Unit) : r.W.Box :=
  ⟨⟨fun _ => w, []⟩, r.twist d⟩

abbrev Cap := Wide.Pole (Place ℚ)
abbrev raised (d : Pole) (a : Cap) : Pole := d + Pole.uniform a
abbrev smooth (C : Context) (X : Ribbon) (a : Cap) : Dress C :=
  (X.wire C).dressE a
abbrev High (C : Context) (X : Ribbon) (a : Cap) : Prop :=
  (X.wide C).High a

theorem strict_ambient (h : ∀ i, Bearing C (r.x i) d w (R i)) {a : Cap}
    (ha : ∀ i, High C (R i) a) :
    ∃ c : (r.ambient (raised d a) w).CapturesG (.rat _) (fun i => smooth C (R i) a),
      c.Strict := by
  have k := r.lays h
  let A : r.W.Cap := Ctrl.const _ a
  have H : k.wireBox.High A := (k.records.high _).mpr ha
  have e : k.wireBox.boxE A = r.ambient (raised d a) w := by
    refine WX.Box.ext (funext fun i => ?_) rfl ?_
    · exact (WW.reaxis_id _).trans (h i).coeff
    · have b : k.base = fun _ => r.pole d :=
        funext fun _ => Ctrl.ext (funext fun i => (h i).base)
      change LegTwist.rectangle k.base + LegTwist.unary () (r.pole (Pole.uniform a)) =
        r.twist (d + Pole.uniform a)
      rw [b, r.twist_add, r.twist_unary (Pole.uniform a)]; rfl
  rw [← e]
  exact ⟨_, (k.records.capturesE A H).strict_push ((k.strict r.bounded.light).strictE A H) _⟩

/-- Pins at a fixed place eventually clear the smooth-ceiling bound. -/
theorem high_eventually (h : ∀ i, Bearing C (r.x i) d w (R i)) (v : Place ℚ) :
    ∀ᶠ t in atTop, ∀ i, High C (R i) (Finsupp.single v t) := by
  obtain ⟨t, b⟩ := r.bounded.expLin_bound (r.lays h).ctrl.ceil
  filter_upwards [eventually_ge_atTop t] with s hs i
  rw [High, Ribbon.wide_high, Wide.deg_single]
  exact (le_abs_self _).trans ((b i).trans hs)

theorem add_leg (d : Pole) (w : Wrd Unit) (p : Cut Leg) :
    (r.ambient d w).Refines (r.tooth d w p) :=
  ⟨rfl, le_rfl, fun _ h => by cases h⟩

abbrev arm (d : Pole) (l : Unit → r.W.L) : r.W.T :=
  ⟨Twist.unary () (r.pole d), l⟩

theorem conc_eventually (d : Pole) (w : Wrd Unit) (l : Unit → r.W.L) (v : Place ℚ) :
    ∀ᶠ t in atTop, Concentrated (r.W.XG (.rat _) (fun _ => w))
      (r.arm (raised d (Finsupp.single v t)) l) := by
  obtain ⟨b, hb⟩ := r.bounded.expLin_bound (r.W.margins (r.valid w) l ()).controlled
  filter_upwards [eventually_ge_atTop (b - d.width)] with t ht
  have hf := (r.W.frameG (.rat _) (r.valid w) l).toInertia
  apply hf.inZero (D := Twist.unary () (r.pole _))
  apply (Twist.Null.unary _ _).wideWith_iff.mpr
  rintro ⟨⟩
  rw [Twist.width_unary, ite_eq_left rfl]
  intro i
  apply (le_abs_self _).trans ((hb i).trans _)
  change b ≤ (d + Pole.uniform (Finsupp.single v t)).width
  rw [Pole.width_add, Pole.width_uniform]
  simpa using sub_le_iff_le_add'.mp ht

theorem epi_eventually (d : Pole) (w : Wrd Unit) (p : Cut Leg) (v : Place ℚ) :
    ∀ᶠ t in atTop, Epi ((r.add_leg (raised d (Finsupp.single v t)) w p).sendsG (.rat _)).hom := by
  let q : Cut r.W.T := legCut () (r.cut p)
  filter_upwards [r.conc_eventually d w 0 v, r.conc_eventually d w (-q.val.leg) v]
    with t h k
  rw [WX.Box.SendsG.hom_nil_proj]
  let a := raised d (Finsupp.single v t)
  have e : r.arm a 0 - q.val = r.arm a (-q.val.leg) :=
    LegTwist.ext (sub_zero _) (zero_sub _)
  have b := ((r.captures a w p).push (.rat _)).sound.blank
  refine (b.regular.isProjection ?_).epi
  change Corners [q] (r.twist a) _
  rw [Corners.cons, Corners.nil, Corners.nil, twist_unary]
  exact ⟨h, e.symm ▸ k⟩

theorem smooth_eventually (u : I → ℝ)
    (h : ∀ i, Bearing C (r.x i) d w (R i))
    (foot : ∀ i, {r.x i} = r.aux i)
    (v : Place ℚ) (p : Cut Leg) :
    ∀ᶠ t in atTop,
      let a := Finsupp.single v t
      (∀ i, High C (R i) a) ∧
      Has u (fun i => smooth C (R i) a)
        (fun i => slot C (r.x i) d w p)
        (fun i => slot C (r.x i) (raised d a) w p) := by
  filter_upwards [r.high_eventually h v, r.epi_eventually d w p v, eventually_ge_atTop 0]
    with t high epi ht
  have le : d ≤ raised d (Finsupp.single v t) :=
    le_add_of_nonneg_right (by
      rw [← Pole.uniform_zero, Pole.uniform_le]
      exact Finsupp.single_nonneg.mpr ht)
  obtain ⟨cx, sx⟩ := r.strict_ambient h high
  exact ⟨high, r.has_of_capture u cx ((r.captures d w p).push _)
    ((r.captures ..).push _) sx ((r.captures ..).strict_push (r.strict ..) _) foot
    (r.add_leg ..) (r.refines w le le_rfl) epi
    (r.iso_pin w p le (by rw [raised, add_sub_cancel_left]; exact Pole.isPin_uniform _))⟩

theorem unary (u : I → ℝ) {x : I → ℝ} {D : I → Pole}
    (h : ∀ i, Bearing C (x i) (D i) w (R i))
    (fd : (Set.range D).Finite)
    (v : Place ℚ) (p : Cut Leg) :
    ∀ᶠ t in atTop,
      let a := Finsupp.single v t
      (∀ i, High C (R i) a) ∧
      Has u (fun i => smooth C (R i) a)
        (fun i => slot C (x i) (D i) w p)
        (fun i => slot C (x i) (raised (D i) a) w p) := by
  let k : I → Set.range D := fun i => ⟨_, i, rfl⟩
  let J (a) := {i // k i = a}
  have e (a) : (fun i : J a => D i) = fun _ => a.val :=
    funext fun i => congrArg Subtype.val i.prop
  have H (a) : ∀ i : J a, Bearing C (x i) a w (R i) :=
    fun i => congrFun (e a) i ▸ h i
  have := fd.fintype
  have g (a) := (core _ (fun i => (H a i).axis)).smooth_eventually
    (u ∘ Subtype.val) (H a) (fun _ => rfl) v p
  filter_upwards [eventually_all.mpr g] with t ok
  refine ⟨fun i => (ok _).1 ⟨i, rfl⟩, Has.cover k ?_⟩
  intro a
  change Has _ _
    (fun i : J a => slot C (x i) ((fun i : J a => D i) i) w p)
    (fun i : J a => slot C (x i) (raised ((fun i : J a => D i) i) _) w p)
  rw [e]
  exact (ok a).2

theorem direct {x : I → ℝ} {D : I → Pole}
    (h : ∀ i, Bearing C (x i) (D i) w (R i)) (fd : (Set.range D).Finite)
    {L : I → Ribbon} {F : I → C.R.Rect}
    (m : ∀ i, Ribbon.More C (R i) (F i) (L i)) (ctrl : Ribbon.Ctrl C u L)
    (v : Place ℚ) (p : Cut Leg) :
    ∀ᶠ t in atTop,
      let a := Finsupp.single v t
      (∀ i, High C (L i) a) ∧ ∀ (Y Z : I → Dress C),
        (∀ i, Dress.Split (slot C (x i) (D i) w p) (C.plain (F i)) (Y i)) →
        (∀ i, Dress.Peel (slot C (x i) (raised (D i) a) w p) (C.plain (F i)) (Z i)) →
        ∃ q : ∀ i, Quote (smooth C (L i) a) (Y i) (Z i), Paid u q := by
  filter_upwards [unary u h fd v p] with t hx
  obtain ⟨high, has⟩ := hx
  refine ⟨fun i => (m i).high (high i), ?_⟩
  intro Y Z sp z
  have gs : C.R.plot.Good (.basic u) (VP.pmatrix fun i => (C.plain (F i)).raw) :=
    ctrl.good_specs m
  refine has.extend (fun i => (m i).PeelE (high i)) (fun i => (sp i).toPeel) z ?_
    (tame_peel sp (good_slot u (fun i => (h i).axis) w p fd) gs)
    ((aCold C).map_good gs)
  have tx := ctrl.peelE m (.const ..) high
  exact ⟨(aCold C).map_good tx.hom, (aCold C).map_good tx.inv⟩

end Rotor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear
