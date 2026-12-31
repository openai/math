module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Suit
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Cursor
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Float
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# A course: tours from a horizontal year

Over a family of target views and passive specializations.
Lifting, with functoriality and variation. Cursor unconditionally;
Permit needs crystallinity, tailor keys and seed support compatibility.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open Filter
open scoped _root_.Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} {M : PackOn B K}
  {P C Q D R E : WireSys K}
  {a : P.Amplifier M C} (ha : a.Full)
  {b : Q.Amplifier M D} (hb : b.Full)
  (c : R.Amplifier M E)
  {X : K}

theorem liftSpec_id :
    ha.liftSpec a (.id _) = .id _ := by
  ext _ p
  obtain ⟨i,z,rfl⟩ := ha p
  rw [liftSpec_close]
  rfl

theorem liftSpec_comp (p : P.Spec Q) (q : Q.Spec R) :
    ha.liftSpec c (q.comp p) = (hb.liftSpec c q).comp (ha.liftSpec b p) := by
  ext _ z
  obtain ⟨i,w,rfl⟩ := ha z
  rw [liftSpec_close, Spec.comp_sp, Spec.comp_sp, liftSpec_close, liftSpec_close]

private theorem dist_close (i : B.Chart) (z w : R.pred (M.bat i ⊗ₒ X)) :
    dist (c.close i z) (c.close i w) = dist z w := by
  simp only [RankMetric.dist_eq_rdist, rdist_eq, ← close_inf, ← close_sup, rk_close]

theorem liftSpec_dist (p q : P.Spec R) (i : B.Chart) (z w : P.pred (M.bat i ⊗ₒ X)) :
    dist ((ha.liftSpec c p).sp (a.close i z)) ((ha.liftSpec c q).sp (a.close i w))
      = dist (c.base (p.sp z)) (c.base (q.sp w)) := by
  rw [liftSpec_close, liftSpec_close, Emb.dist_app, dist_close]

variable {I : Type} {U : UFrame I} {T F : I → WireSys K}
  (d : ∀ i, (T i).Amplifier M (F i))
  {p q : ∀ i, P.Spec (T i)}

theorem crystal_liftSpec
    (h : Crystal U (fun i => (d i).base.spec.comp (p i))) :
    Crystal U (fun i => ha.liftSpec (d i) (p i)) := by
  intro X z w
  obtain ⟨j, ⟨x,rfl⟩,y,rfl⟩ := ((ha.eventually_close z).and (ha.eventually_close w)).exists
  simp only [liftSpec_dist, dist_close]
  exact h x y

theorem near_liftSpec
    (h : ∀ X (x : P.pred X), Tendsto
      (fun i => dist ((d i).base ((p i).sp x)) ((d i).base ((q i).sp x))) U.f (𝓝 0))
    (z : C.pred X) :
    Tendsto (fun i => dist ((ha.liftSpec (d i) (p i)).sp z)
      ((ha.liftSpec (d i) (q i)).sp z)) U.f (𝓝 0) := by
  obtain ⟨j,x,rfl⟩ := ha z
  simp only [liftSpec_dist]
  exact h _ x

end OAI.NumberTheory.Langlands.WireSys.Amplifier

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open WireSys Filter
open scoped _root_.Topology

variable {B : Backdrop} {R : Store.{0}} {b : ChartBook R}
  {M : PackOn b B.N.op} [Reamp.{0}]
  {W : WireSys B.N} (d : RankDress W.op M)

section Point
variable {Y : WireSys B.N} (y : Tailor Y) (w : y.a.View)
  (k : Shine M (y.special w)) (p : W.Spec Y)

/-- Lift a specialization, from a horizontal year. -/
def climb : d.port.sys.Spec (y.port w).sys :=
  d.direct_full.liftSpec k.amp (k.step.comp p.op)

theorem climb_special {X} (x : W.op.pred X) :
    (d.climb y w k p).sp (d.special.sp x) =
      (y.special w).sp (p.op.sp x) :=
  (Amplifier.liftSpec_base ..).trans (k.path (p.op.sp x))

theorem climb_support {u : R.Region} {X} {x : d.port.sys.pred X}
    (hx : (d.armor.ctrl ()).Supports u x) :
    (y.a.ctrl w).Supports (k.ρ.region u) ((d.climb y w k p).sp x) :=
  Amplifier.liftSpec_support _ _ d.direct_dances k.dance hx

theorem climb_move (m : R.Move) {X} (x : d.port.sys.pred X) :
    (d.climb y w k p).sp (((d.armor.ctrl ()).storage _).move m x) =
      ((y.a.ctrl w).storage _).move (k.ρ.move m) ((d.climb y w k p).sp x) :=
  Amplifier.liftSpec_move _ _ d.direct_dances k.dance _ _

theorem climb_id (r t : R.Region) :
    d.climb (d.tailor r t) () d.shine (.id W) = .id d.port.sys :=
  Amplifier.liftSpec_id _

theorem climb_comp {Z : WireSys B.N} (e : RankDress Z.op M)
    (r t : R.Region) (a : W.Spec Z) (q : Z.Spec Y) :
    d.climb y w k (q.comp a) = (e.climb y w k q).comp
      (d.climb (e.tailor r t) () e.shine a) :=
  Amplifier.liftSpec_comp _ e.direct_full _ a.op (k.step.comp q.op)

end Point

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
  (r t : R.Region) (s : g.Shop)
  {I : Type} (U : UFrame I) {Y : I → WireSys B.N}
  (y : ∀ i, Tailor (Y i)) (w : ∀ i, (y i).a.View)
  (k : ∀ i, Shine M ((y i).special (w i)))
  (p : ∀ i, W.Spec (Y i))


abbrev ascent := fun i => d.climb (y i) (w i) (k i) (p i)

/-- From a family of passive specs to a tour, using Shine at each target. -/
@[instance_reducible]
def course : Tailor.Tour s (d.tailor r t) () y w where
  s := Costume.spine _ d.expand_bijective
  t _ := Costume.deck _
  wind := Costume.float d.expand_bijective U (d.ascent y w k p)
  reel := Tender.reel S (facet U p)

theorem course_tracks {X : B.N.op} {x z} :
    (d.course r t s U y w k p).wind.Tracks X x z ↔
      (facet U (d.ascent y w k p)).rel x z :=
  Costume.float_tracks (x := (d.tailor r t).actor s)
    (y := fun i => (y i).actor s) _ _ _ _ _ _

theorem course_cursor :
    Tailor.Cursor s _ _ _ _ (d.course r t s U y w k p) (facet U p) where
  reel := rfl
  tracks {X x z} hx := by
    apply (d.course_tracks ..).mpr
    rw [← facet_op] at hx
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hx
    intro i
    change dist ((d.climb _ _ (k i) (p i)).sp (d.special.sp x)) _ ≤ _
    rw [climb_special]
    exact ((y i).special (w i)).dist_sp_le ..

/-- Sufficient crystal condition, independent of the rank dresses and amplifiers. -/
abbrev Lustre :=
  Crystal U (fun i => ((y i).special (w i)).comp (p i).op)

omit [Reamp.{0}] in
theorem course_passive (hc : Lustre U y w p) : Crystal U p :=
  Crystal.of_op (Crystal.of_comp hc)

theorem crystal_ascent (hc : Lustre U y w p) :
    Crystal U (d.ascent y w k p) := by
  apply Amplifier.crystal_liftSpec
  intro X a h
  apply (hc a h).congr
  intro i
  change dist (((y i).special (w i)).sp _) (((y i).special (w i)).sp _) = _
  rw [← (k i).path, ← (k i).path]
  rfl

theorem course_guards {u : R.Region} {v : ∀ i, (y i).a.B.S.Region}
    (h : ∀ᶠ i in U.f, (k i).ρ.region u ≤ v i) :
    (d.course r t s U y w k p).wind.Guards U u v := by
  apply Costume.float_guards
  intro X x hx
  filter_upwards [h] with i hi
  exact (d.climb_support _ _ (k i) (p i) hx).mono hi

theorem course_permit [RankQuotients.{0}]
    (hx : (d.tailor r t).Key s)
    (hy : ∀ᶠ i in U.f, (y i).Key s)
    (h : ∀ᶠ i in U.f, (k i).ρ.region r ≤ (y i).seed)
    (hc : Lustre U y w p)
    (hr : (Tender.reel S (facet U p)).Works U) :
    (d.course r t s U y w k p).Permit U := by
  have hk := Crystal.valid (course_passive U y w p hc)
  have hw : (d.course r t s U y w k p).wind.Valid U := by
    apply Costume.float_valid
    exact d.crystal_ascent _ _ _ _ _ hc
  have m := d.course_cursor r t s U y w k p
  exact ⟨hw, d.course_guards _ _ _ _ _ _ _ _ (.of_forall fun i => le_of_eq (k i).ρ.bot),
    d.course_guards _ _ _ _ _ _ _ _ h, hr,
    fun ha => (m.reads_signs U hk hw hx hy ha).1, fun ha => (m.reads_signs U hk hw hx hy ha).2⟩

theorem ascent_near (q : ∀ i, W.Spec (Y i))
    (h : ∀ X (x : W.pred X), Tendsto
      (fun i => dist ((p i).sp x) ((q i).sp x)) U.f (𝓝 0))
    {X} (x : d.port.sys.pred X) :
    Tendsto (fun i =>
      dist ((d.ascent y w k p i).sp x) ((d.ascent y w k q i).sp x)) U.f (𝓝 0) := by
  apply Amplifier.near_liftSpec
  intro Z z
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (h Z.unop z)
  intro i
  rw [Emb.dist_app, Spec.comp_sp, Spec.comp_sp, ← (Y i).dist_toOp]
  exact (k i).step.dist_sp_le ..

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
