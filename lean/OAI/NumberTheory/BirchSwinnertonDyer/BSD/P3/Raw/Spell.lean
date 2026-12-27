module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Chroma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Passes

/-!
# Splitting by finite colors

Zipping a wheel at a leaf into two pieces. We can induct from pure stars
via these binary splittings. All admissibility conditions are preserved
if the palette is suitable. On raw scalar sections we have an actual
product by subdivision.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open P4 Stars

variable {C : Context} {n : Node} {F : Glass}

lemma Node.Ok.setWind {a : Spokes} {live} (h : n.Ok live a) {i}
    (hi : a.Leaf i) {w} (hw : n.Hue w) (e : w ≤ a.wind i) :
    n.Ok live (a.setWind i w) := by
  cases n with
  | laur => exact h.valid.setWind _ hw
  | glob | disc =>
    exact Base.Short.setWind h i hw ((h.2 i hi).of_le e)

/-- A splitting. -/
structure Zipper (F : Glass) (a : Wheel C n) where
  suit : Suitable n F
  i : ℝ
  leaf : a.val.Leaf i
  swatch : Set F.Color

namespace Zipper

variable {a : Wheel C n} (z : Zipper F a)

open Classical in
def wind (s : Set F.Color) (g : G) : Window :=
  if F.quotient g ∈ s then a.val.wind z.i g else 0

def piece (s : Set F.Color) : Wheel C n := by
  classical
  refine ⟨a.val.setWind z.i (z.wind s),a.property.setWind z.leaf
    (z.suit.hue.zip (a.property.hue z.i) (fun c w => if c ∈ s then w else 0)) ?_⟩
  intro g
  change (if _ then _ else _) ≤ _
  split
  · exact le_rfl
  · exact Window.zero_le _

lemma piece_wind (s) :
    (z.piece s).val.wind z.i = z.wind s :=
  a.val.setWind_wind_self ..

lemma piece_ne (s) {j} (ne : j ≠ z.i) :
    (z.piece s).val.wind j = a.val.wind j :=
  a.val.setWind_wind_of_ne ne _

abbrev left := z.piece z.swatch
abbrev right := z.piece z.swatchᶜ

def cut : BinaryCut ℝ G where
  parent := a.val
  i := z.i
  leaf := z.leaf
  u := z.wind z.swatch
  v := z.wind z.swatchᶜ
  both := fun _ => 0
  hi g t := by
    by_cases h : F.quotient g ∈ z.swatch <;> simp [wind,h,Window.nonneg]
  lo g t := by
    by_cases h : F.quotient g ∈ z.swatch <;> simp [wind,h,Window.nonneg]
  sep := by
    refine ⟨1,one_pos,fun g t s => ?_⟩
    by_cases h : F.quotient g ∈ z.swatch <;>
      simp [wind,h,not_lt.mpr (Window.nonneg _ _)]

lemma within : z.cut.Within (n.Ok C.model.axes) :=
  ⟨a.property,z.left.property,z.right.property,
    a.property.setWind z.leaf (.const _) (fun _ => Window.zero_le _)⟩

lemma le_left : a.val ≤ z.left.val := z.cut.toLeft
lemma le_right : a.val ≤ z.right.val := z.cut.toRight

lemma refill (s) : Refill z.i a.val (z.piece s).val :=
  ⟨z.leaf,rfl,rfl,fun _ _ ne => (z.piece_ne s ne).symm⟩

lemma burst : Burst z.i a.val z.left.val z.right.val := by
  refine ⟨z.refill _,z.refill _,?_,?_⟩ <;>
    intro g t <;> rw [piece_wind,piece_wind] <;>
    by_cases h : F.quotient g ∈ z.swatch <;> simp [wind,h]

lemma through {b : Spokes} {x} (u : a.val ≤ b)
    (hp : Pure F b) (hx : Good b x) :
    z.left.val ≤ b ∨ z.right.val ≤ b := by
  have h (s) (hs : F.quotient (x z.i * (x a.val.root)⁻¹) ∈ s) : (z.piece s).val ≤ b := by
    refine ⟨u.1,fun y hy => ⟨(u.2 hy).1, ?_⟩⟩
    intro j hj
    obtain rfl|ne := eq_or_ne j z.i
    · have hg := Good.of_mask hy
      have he := hp.pair hg hx (u.1 z.leaf.1) (u.1 a.val.root_mem)
      rw [← he] at hs
      rw [piece_wind,wind,(z.refill s).root.symm,ite_eq_left hs]
      exact (u.2 hy).2 _ hj
    · rw [piece_ne _ _ ne]
      exact (u.2 hy).2 _ hj
  exact (em _).imp (h _) (h _)

lemma empty : z.cut.meet.mask = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  apply Good.of_mask hx z.i z.leaf
  exact congrFun (a.val.setWind_wind_self ..) _

variable (D : Sheet C) (M : FAb)

abbrev l := move (le_refl D) le_rfl z.le_left
abbrev r := move (le_refl D) le_rfl z.le_right

set_option backward.isDefEq.respectTransparency false in
private lemma pb_zero {A : Type*} [Category* A] [Abelian A]
    {B L R Z : A} {l : B ⟶ L} {r : B ⟶ R} {f : L ⟶ Z} {g : R ⟶ Z}
    (h : IsPullback l r f g) (hz : IsZero Z) : IsIso (prod.lift l r) := by
  refine ⟨h.lift prod.fst prod.snd (hz.eq_of_tgt ..),?_,?_⟩
  · apply h.hom_ext <;> simp
  · apply prod.hom_ext <;> simp

lemma split : IsIso (prod.lift ((z.l D).app M) ((z.r D).app M)) := by
  have sub := D.subdivisionV n M
  have h := pb_zero (sub.pullback z.cut z.within)
    (sub.empty ⟨_,z.within.meet⟩ z.empty)
  unfold arrow at h
  rw [D.systemV_map,D.systemV_map] at h
  exact h

lemma ext_sol {X} {p q : X ⟶ (D.V a).obj M}
    (hl : p ≫ (z.l D).app M = q ≫ (z.l D).app M)
    (hr : p ≫ (z.r D).app M = q ≫ (z.r D).app M) : p = q := by
  have := z.split D M
  rw [← cancel_mono (prod.lift ((z.l D).app M) ((z.r D).app M)),
    prod.comp_lift,prod.comp_lift,hl,hr]

set_option backward.isDefEq.respectTransparency false in
lemma lift_sol {X} (p : X ⟶ (D.V z.left).obj M) (q : X ⟶ (D.V z.right).obj M) :
    ∃ u : X ⟶ (D.V a).obj M, u ≫ (z.l D).app M = p ∧ u ≫ (z.r D).app M = q := by
  have := z.split D M
  let k := prod.lift ((z.l D).app M) ((z.r D).app M)
  let u := prod.lift p q ≫ inv k
  have e : u ≫ k = prod.lift p q :=
    by rw [show u = _ ≫ inv k from rfl,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  refine ⟨u, ?_, ?_⟩
  · simpa only [k,Category.assoc,prod.lift_fst] using e =≫ prod.fst
  · simpa only [k,Category.assoc,prod.lift_snd] using e =≫ prod.snd

open Classical

def colors (F : Glass) (a : Spokes) : Set (ℝ × F.Color) :=
  { p | a.Leaf p.1 ∧ ∃ g, a.wind p.1 g ≠ 0 ∧ F.quotient g = p.2 }

lemma finite_colors (F : Glass) (a : Spokes) : (colors F a).Finite :=
  (a.face.finite_toSet.prod (Set.finite_univ (α := F.Color))).subset
    fun _ h => ⟨h.1.1,trivial⟩

lemma colors_less {g} {s} (hg : a.val.wind z.i g ≠ 0) (hs : F.quotient g ∉ s) :
    (colors F (z.piece s).val).ncard < (colors F a.val).ncard := by
  apply Set.ncard_lt_ncard _ (finite_colors ..)
  constructor
  · rintro ⟨j,c⟩ ⟨hj,k,hk,e⟩
    change (z.piece s).val.wind j k ≠ 0 at hk
    refine ⟨hj,k,?_,e⟩
    obtain rfl|ne := eq_or_ne j z.i
    · rw [piece_wind,wind] at hk
      split at hk
      · exact hk
      · exact (hk rfl).elim
    · rwa [piece_ne _ _ ne] at hk
  · intro h
    obtain ⟨_,k,hk,e⟩ := h (show (z.i,F.quotient g) ∈ _ from ⟨z.leaf,g,hg,rfl⟩)
    change _ = F.quotient g at e
    apply hk
    change (z.piece s).val.wind z.i k = _
    rw [piece_wind,wind,e,ite_eq_right hs]

end Zipper

lemma zip_induction (h : Suitable n F) {P : Wheel C n → Prop}
    (base : ∀ a, Pure F a.val → P a)
    (step : ∀ a (z : Zipper F a), P z.left → P z.right → P a) (a) : P a := by
  induction a using (measure fun a : Wheel C n => (Zipper.colors F a.val).ncard).wf.induction with
  | h a ih =>
    by_cases p : Pure F a.val
    · exact base _ p
    unfold Pure at p; push Not at p
    obtain ⟨i,hi,g,k,hg,hk,e⟩ := p
    let z : Zipper F a := ⟨h,i,hi,{F.quotient g}⟩
    apply step a z
    · exact ih _ (z.colors_less hk (show F.quotient k ∉ z.swatch from Ne.symm e))
    · exact ih _ (z.colors_less hg (show F.quotient g ∉ z.swatchᶜ from fun h => h rfl))

lemma Wheel.zero_of_empty (D : Sheet C) (a : Wheel C n)
    (h : ¬∃ x, Good a.val x) (M) :
    IsZero ((D.V a).obj M) :=
  (D.subdivisionV n M).empty a (Set.eq_empty_iff_forall_notMem.mpr
    fun _ hx => h ⟨_,Good.of_mask hx⟩)

end BSD.P3.Raw

end

/-!
# Label actions specified by finite readings

We work with a strong normal form. At sufficiently fine palette F, after
any raw restriction to Laurent sections on a star monochromatic for F,
and another projection to an F-cell of the root places there, the action
looks just like acting by the single coefficient-map value at any good
label there in that cell.

This file sets up the specification (spelling) and shows that it takes
care of all functoriality, including across stations.
-/

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open P4

variable {C : Context} {D E D' : Sheet C} {n n' n'' : Node} {v : Place ℚ}
    {U V : Zones v} {M N P : FAb}

@[reassoc] lemma mv_mv {a : Wheel C n} {b : Wheel C n'} {c : Wheel C n''}
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val)
    (d' : E ≤ D') (e' : n' ≤ n'') (h' : b.val ≤ c.val) (M : FAb) :
    (move d e h).app M ≫ (move d' e' h').app M =
      (move (d.trans d') (e.trans e') (h.trans h')).app M :=
  NatTrans.congr_app (move_move d e h d' e' h') M

namespace Sheet

variable (D) (b : Wheel C (.laur v)) (M : FAb)

def gaze (U : Zones v) : (D.V b).obj M ⟶ (D.V b).obj M :=
  (D.eye b.val M v U).mapL

open Wide.Band.Hom

@[reassoc] lemma gaze_mul (U V : Zones v) :
    D.gaze b M U ≫ D.gaze b M V = D.gaze b M (U ⊓ V) := by
  unfold gaze; rw [← mapL_comp,D.eye_mul b.valid]

lemma gaze_top : D.gaze b M ⊤ = 𝟙 _ := by
  rw [gaze,D.eye_top b.valid,mapL_id]

lemma gaze_bot : D.gaze b M ⊥ = 0 := by
  rw [gaze,D.eye_bot b.valid,mapL_zero]

@[reassoc] lemma gaze_sub (e : V ≤ U) :
    D.gaze b M U ≫ D.gaze b M V = D.gaze b M V := by
  rw [gaze_mul,inf_eq_right.mpr e]

@[reassoc] lemma gaze_disjoint (e : Disjoint U V) :
    D.gaze b M U ≫ D.gaze b M V = 0 := by
  rw [gaze_mul,e.eq_bot,gaze_bot]

lemma gaze_sum (F : Glass) :
    ∑ c, D.gaze b M (F.zone c) = 𝟙 _ := by
  classical
  rw [← D.gaze_top b M,← F.sup_zone v]
  induction Finset.univ (α := F.Cell v) using Finset.induction_on with
  | empty => simp [gaze_bot]
  | @insert c s hn ih =>
    rw [Finset.sum_insert hn,Finset.sup_insert,ih]
    have sep : Disjoint (F.zone c) (s.sup F.zone) := by
      rw [disjoint_comm,← le_compl_iff_disjoint_right]
      exact Finset.sup_le fun j hj =>
        (Glass.disjoint (show j ≠ c by rintro rfl; contradiction)).le_compl_right
    unfold gaze
    rw [D.eye_sup b.valid _ _ _ _ sep,mapL_add]

lemma gaze_ext (F : Glass) {Z} {f g : Z ⟶ (D.V b).obj M}
    (h : ∀ x, Good b.val x →
      f ≫ D.gaze b M (F.tile v b.val x) = g ≫ D.gaze b M (F.tile v b.val x)) :
    f = g := by
  by_cases ne : ∃ x, Good b.val x
  · rw [← Category.comp_id f, ← Category.comp_id g, ← D.gaze_sum b M F,
      Preadditive.comp_sum,Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨y,hy,rfl⟩ := reaches_print F ne.choose_spec c
    exact h y hy
  · exact (b.zero_of_empty D ne M).eq_of_tgt ..

@[reassoc] lemma coeff_gaze {M N : FAb} (f : M ⟶ N) (U : Zones v) :
    (D.V b).map f ≫ D.gaze b N U = D.gaze b M U ≫ (D.V b).map f := by
  have h := congrArg (fun u => mapL u) (D.eye_coeff b.valid v U f)
  rw [mapL_comp,mapL_comp] at h
  exact h.symm

variable {D b}

@[reassoc] lemma gaze_carries {c : Wheel C (.laur v)}
    (d : D ≤ E) (u : b.val ≤ c.val) (t : Carries c.val b.val.root V U) :
    D.gaze b M U ≫ (move d le_rfl u).app M ≫ E.gaze c M V =
      (move d le_rfl u).app M ≫ E.gaze c M V := by
  rw [move_app]
  have h := congrArg (fun u => mapL u) ((Pass.ofWheel d u).eye_carries M t)
  rw [mapL_comp,mapL_comp] at h
  exact h

end Sheet

-- A reading with data bundled.
structure Scope (F : Glass) (D : Sheet C) (a : Wheel C n) where
  E : Sheet C
  d : D ≤ E
  v : Place ℚ
  e : n ≤ .laur v
  b : Wheel C (.laur v)
  u : a.val ≤ b.val
  pure : Pure F b.val
  x : Paint
  good : Good b.val x

variable {F F' : Glass} {a : Wheel C n} {a' : Wheel C n'}

namespace Scope

variable (s : Scope F D a)

abbrev cell := F.tile s.v s.b.val s.x
abbrev go := move s.d s.e s.u

def see (M : FAb) : (D.V a).obj M ⟶ (s.E.V s.b).obj M :=
  s.go.app M ≫ s.E.gaze s.b M s.cell

@[reassoc] lemma natural (f : M ⟶ N) :
    (D.V a).map f ≫ s.see N = s.see M ≫ (s.E.V s.b).map f := by
  rw [see,NatTrans.naturality_assoc,Sheet.coeff_gaze,see,Category.assoc]

lemma src_good : Good a.val s.x := s.good.of_le s.u

abbrev refocus (d : E ≤ s.E) (e : n' ≤ .laur s.v) (u : a'.val ≤ s.b.val) :
    Scope F E a' :=
  ⟨s.E,d,s.v,e,s.b,u,s.pure,s.x,s.good⟩

abbrev back (d : E ≤ D) (e : n' ≤ n) (u : a'.val ≤ a.val) :=
  s.refocus (d.trans s.d) (e.trans s.e) (u.trans s.u)

@[reassoc] lemma move_see (d : E ≤ D) (e : n' ≤ n) (u : a'.val ≤ a.val) (M : FAb) :
    (move d e u).app M ≫ s.see M = (s.back d e u).see M :=
  mv_mv_assoc ..

@[reassoc] lemma move_refocus (d : D ≤ E) (e : n ≤ n') (u : a.val ≤ a'.val)
    (ds : E ≤ s.E) (es : n' ≤ .laur s.v) (us : a'.val ≤ s.b.val) (M : FAb) :
    (move d e u).app M ≫ (s.refocus ds es us).see M = s.see M :=
  (s.refocus ds es us).move_see d e u M

abbrev blur (le : F ≤ F') : Scope F' D a :=
  ⟨s.E,s.d,s.v,s.e,s.b,s.u,s.pure.mono le,s.x,s.good⟩

@[reassoc] lemma blur_gaze (le : F ≤ F') (M : FAb) :
    (s.blur le).see M ≫ s.E.gaze s.b M s.cell = s.see M := by
  change (s.go.app M ≫ s.E.gaze s.b M _) ≫ _ = _
  rw [Category.assoc,s.E.gaze_sub s.b M (Glass.zone_mono le _)]
  rfl

end Scope

open Common

lemma scope_ext (F : Glass) {Z} {f g : Z ⟶ (D.V a).obj M}
    (h : ∀ s : Scope F D a, f ≫ s.see M = g ≫ s.see M) :
    f = g := by
  obtain ⟨w,e⟩ : ∃ w, n ≤ Node.laur w := by
    cases n with
    | glob S => exact ⟨.infinite ratInf,.toLaur ..⟩
    | disc => exact ⟨_,.incl ..⟩
    | laur => exact ⟨_, le_rfl⟩
  suffices he : ∀ (b : Wheel C (.laur w)) (u : a.val ≤ b.val),
      f ≫ (move (le_refl D) e u).app M =
        g ≫ (move (le_refl D) e u).app M by
    have hh := he (a.up e) le_rfl
    rw [move_up] at hh
    exact (cancel_mono (Node.jump _ e)).mp hh
  refine zip_induction (suitable_laur w F) ?_ ?_
  · intro b hb u
    apply D.gaze_ext b M F
    intro x hx
    rw [Category.assoc,Category.assoc]
    exact h ⟨D,le_rfl,w,e,b,u,hb,x,hx⟩
  · intro b z hl hr u
    apply z.ext_sol D M
    · rw [Category.assoc,Category.assoc,mv_mv]
      exact hl _
    · rw [Category.assoc,Category.assoc,mv_mv]
      exact hr _

/-- Spelling out a label action at a finite palette. -/
structure Spells (F : Glass) (D : Sheet C) (a : Wheel C n)
    (f : Paint → (M ⟶ N)) (u : (D.V a).obj M ⟶ (D.V a).obj N) : Prop where
  read (s : Scope F D a) : u ≫ s.see N = (D.V a).map (f s.x) ≫ s.see N

variable {f g : Paint → (M ⟶ N)}
  {u u' : (D.V a).obj M ⟶ (D.V a).obj N}

lemma Spells.finer (h : Spells F D a f u) (le : F' ≤ F) :
    Spells F' D a f u := by
  constructor
  intro s
  rw [← s.blur_gaze le,← Category.assoc,h.read,Category.assoc]

open Filter

def Says (D : Sheet C) (a : Wheel C n)
    (f : Paint → (M ⟶ N)) (u : (D.V a).obj M ⟶ (D.V a).obj N) : Prop :=
  ∀ᶠ F in atBot, Spells F D a f u

lemma Spells.says (h : Spells F D a f u) : Says D a f u :=
  (eventually_le_atBot F).mono fun _ le => h.finer le

namespace Says

lemma ext (h : Says D a f u) (k : Says D a g u')
    (e : ∀ x, Good a.val x → f x = g x) : u = u' := by
  obtain ⟨F,h,k⟩ := (Eventually.and h k).exists
  apply scope_ext F
  intro s
  rw [h.read,k.read,e _ s.src_good]

lemma unique (h : Says D a f u) (k : Says D a f u') : u = u' :=
  h.ext k fun _ _ => rfl

lemma const (f : M ⟶ N) : Says D a (fun _ => f) ((D.V a).map f) :=
  Eventually.of_forall fun _ => ⟨fun _ => rfl⟩

lemma add (h : Says D a f u) (k : Says D a g u') :
    Says D a (fun x => f x + g x) (u + u') := by
  refine (Eventually.and h k).mono fun F ⟨h,k⟩ => ⟨fun s => ?_⟩
  rw [Preadditive.add_comp,h.read,k.read,Functor.map_add,Preadditive.add_comp]

lemma comp (h : Says D a f u) {g : Paint → (N ⟶ P)}
    {w} (k : Says D a g w) :
    Says D a (fun x => f x ≫ g x) (u ≫ w) := by
  refine (Eventually.and h k).mono fun F ⟨h,k⟩ => ⟨fun s => ?_⟩
  rw [Category.assoc,k.read,s.natural,← Category.assoc,h.read,Category.assoc,
    ← s.natural,Functor.map_comp,Category.assoc]

lemma travel (h : Says D a f u)
    {w} (k : Says E a' f w)
    (d : D ≤ E) (e : n ≤ n') (r : a.val ≤ a'.val) :
    u ≫ (move d e r).app N = (move d e r).app M ≫ w := by
  obtain ⟨F,h,k⟩ := (Eventually.and h k).exists
  apply scope_ext F
  intro s
  rw [Category.assoc,s.move_see,h.read,← s.move_see,NatTrans.naturality_assoc,
    Category.assoc,k.read]

end Says
end BSD.P3.Raw

end

/-!
# Constructing the spellings

We implement label actions with the strong specification above. On a
pure star use constant action (global) or a sum of actions with
projectors according to root cells (local). The projector calculation
for observations potentially across a root change is where we use
Chroma; geometrically we appeal to the purity of the observing star.

For an arbitrary star split into pure stars. Again, observations of the
resulting action are computed by purity of the observing star: any
observation factors through the branch it indexes, even with root change.
-/

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw

open P4

variable {C : Context} {D : Sheet C} {n : Node} {a : Wheel C n} {v : Place ℚ}
   {F : Glass} {M N : FAb} {f : Paint → (M ⟶ N)}

namespace Scope

/-- Across a Laurent observation the gaze of the source root tile has
no effect. -/
@[reassoc] lemma gaze_see {a : Wheel C (.laur v)}
    (s : Scope F D a) (M : FAb) :
    D.gaze a M (F.tile v a.val s.x) ≫ s.see M = s.see M := by
  obtain ⟨E,d,w,e,b,u,p,x,g⟩ := s
  cases e
  exact Sheet.gaze_carries M d u (p.carries g v (u.1 a.val.root_mem))

@[reassoc] lemma gaze_on {a : Wheel C (.laur v)}
    (s : Scope F D a) (M : FAb) {U : Zones v}
    (h : F.tile v a.val s.x ≤ U) :
    D.gaze a M U ≫ s.see M = s.see M := by
  rw [← s.gaze_see,D.gaze_sub_assoc a M h]

@[reassoc] lemma gaze_off {a : Wheel C (.laur v)}
    (s : Scope F D a) (M : FAb) {U : Zones v}
    (h : Disjoint U (F.tile v a.val s.x)) :
    D.gaze a M U ≫ s.see M = 0 := by
  rw [← s.gaze_see,D.gaze_disjoint_assoc a M h,zero_comp]

end Scope

namespace Spells

lemma of_laur_cells {a : Wheel C (.laur v)}
    (r : F.Cell v → (M ⟶ N))
    (h : ∀ x, Good a.val x → f x = r (F.printAt v a.val.root x)) :
    Spells F D a f (∑ c, (D.V a).map (r c) ≫ D.gaze a N (F.zone c)) where
  read s := by
    rw [h s.x s.src_good,Preadditive.sum_comp,
      Finset.sum_eq_single (F.printAt v a.val.root s.x)]
    · rw [Category.assoc,s.gaze_see]
    · intro c _ ne
      rw [Category.assoc,s.gaze_off N (Glass.disjoint ne),comp_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim

lemma of_jump (e : n ≤ .laur v) (uniq : ∀ w, n ≤ .laur w → v = w)
    {g} (h : Spells F D (a.up e) f g)
    {u : (D.V a).obj M ⟶ (D.V a).obj N}
    (eq : u ≫ (move (a := a) (b := a.up e) (le_refl D) e le_rfl).app N =
      (move (a := a) (b := a.up e) (le_refl D) e le_rfl).app M ≫ g) :
    Spells F D a f u where
  read s := by
    have ee := uniq s.v s.e
    subst v
    rw [← s.move_refocus (a' := a.up e) (le_refl D) e le_rfl s.d le_rfl s.u,
      ← Category.assoc,eq,Category.assoc,h.read,NatTrans.naturality_assoc]

open Common

lemma of_disc_cells {p} {a : Wheel C (.disc p)}
    (r : F.Cell (.finite (ratPlace p)) → (M ⟶ N))
    (h : ∀ x, Good a.val x → f x = r (F.printAt _ a.val.root x)) :
    ∃ u, Spells F D a f u := by
  let g (U : Zones (.finite (ratPlace p))) : (D.V a).obj N ⟶ (D.V a).obj N :=
    (D.eye a.val N _ U).mapJ ((D.eye_fits a.val N _ U).refl 0)
  refine ⟨∑ c, (D.V a).map (r c) ≫ g (F.zone c),
    of_jump (.incl p) (fun _ e => by cases e; rfl) (of_laur_cells r h) ?_⟩
  rw [Preadditive.sum_comp,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← NatTrans.naturality_assoc,Category.assoc,move_up]
  congr 1
  have w : (D.jump a.val (.incl p)).app N =
      ((D.wide a.val N).band _).jetι 0 := Node.jump_incl _ _
  rw [w]
  exact (Wide.Band.Hom.jetι_mapL (D.eye a.val N _ (F.zone c)) ((D.eye_fits _ _ _ _).refl 0)).symm

end Spells

lemma Pure.exists_cells (hp : Pure F a.val)
    (hf : F.Seen n a.val.face f) (e : n ≤ .laur v) :
    ∃ r : F.Cell v → (M ⟶ N), ∀ x, Good a.val x → f x = r (F.printAt v a.val.root x) := by
  by_cases ne : ∃ x, Good a.val x
  · choose y hy hr using reaches_print (v := v) F ne.choose_spec
    exact ⟨fun c => f (y c),fun _ hx => hp.atCell hf hx (hy _) e (hr _).symm⟩
  · exact ⟨0,by grind⟩

lemma Pure.spells (hp : Pure F a.val) (hf : F.Seen n a.val.face f) :
    ∃ u, Spells F D a f u := by
  cases n with
  | glob S =>
    obtain ⟨r,hr⟩ : ∃ r, ∀ x, Good a.val x → f x = r := by
      by_cases ne : ∃ x, Good a.val x
      · exact ⟨_,fun _ hx => hp.global hf hx ne.choose_spec⟩
      · exact ⟨0,fun x hx => (ne ⟨x,hx⟩).elim⟩
    exact ⟨(D.V a).map r,⟨fun s => by rw [hr _ s.src_good]⟩⟩
  | disc p =>
    obtain ⟨r,h⟩ := hp.exists_cells hf (.incl p)
    exact Spells.of_disc_cells r h
  | laur v =>
    obtain ⟨r,h⟩ := hp.exists_cells hf (.laur v)
    exact ⟨_,Spells.of_laur_cells r h⟩

private lemma branch {b : Wheel C n} (le : a.val ≤ b.val)
    {w} (h : Spells F D b f w)
    {u : (D.V a).obj M ⟶ (D.V a).obj N}
    (eq : u ≫ (move (le_refl D) le_rfl le).app N =
      (move (le_refl D) le_rfl le).app M ≫ w)
    (s : Scope F D a) (t : b.val ≤ s.b.val) :
    u ≫ s.see N = (D.V a).map (f s.x) ≫ s.see N := by
  rw [← s.move_refocus (le_refl D) le_rfl le s.d s.e t,← Category.assoc,eq,
    Category.assoc,h.read,NatTrans.naturality_assoc]

lemma Zipper.spells (z : Zipper F a)
    (hl : ∃ u, Spells F D z.left f u)
    (hr : ∃ u, Spells F D z.right f u) :
    ∃ u, Spells F D a f u := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  obtain ⟨u,el,er⟩ := z.lift_sol D N ((z.l D).app M ≫ l) ((z.r D).app M ≫ r)
  refine ⟨u,⟨fun s => ?_⟩⟩
  rcases z.through s.u s.pure s.good with h|h
  · exact branch z.le_left hl el s h
  · exact branch z.le_right hr er s h

lemma exists_spells (hF : Suitable n F) (hf : F.Seen n a.val.face f) :
    ∃ u, Spells F D a f u := by
  refine zip_induction hF (P := fun a : Wheel C n =>
    F.Seen n a.val.face f → ∃ u, Spells F D a f u) ?_ ?_ a hf
  · exact fun _ hp hf => hp.spells hf
  · exact fun _ z hl hr hf => z.spells (hl hf) (hr hf)

namespace Sheet

variable (D) (a)

lemma exists_says (hf : n.Label a.val.face f) :
    ∃ u, Says D a f u := by
  obtain ⟨_,h,k⟩ := hf.seen
  obtain ⟨_,s⟩ := exists_spells (D := D) h k
  exact ⟨_,s.says⟩

open Classical in
def words (f : Paint → (M ⟶ N)) : (D.V a).obj M ⟶ (D.V a).obj N :=
  @Classical.epsilon _ ⟨0⟩ (Says D a f)

lemma says_words (hf : n.Label a.val.face f) :
    Says D a f (D.words a f) :=
  Classical.epsilon_spec (D.exists_says a hf)

open P2

lemma says_gaze (a : Wheel C (.laur v)) (M) (U : Zones v) :
    Says D a (spot M v U a.val.root) (D.gaze a M U) := by
  obtain ⟨F,h⟩ := seen_zone U
  apply Spells.says (F := F)
  constructor
  intro s
  by_cases hx : s.x a.val.root • PlaceOver.origin v ∈ U
  · have sub : F.tile v a.val s.x ≤ U := fun _ e => (h e).mpr hx
    rw [spot,ite_eq_left hx,(D.V a).map_id,Category.id_comp,s.gaze_on M sub]
  · have sub : F.tile v a.val s.x ≤ Uᶜ := fun _ e z => hx ((h e).mp z)
    rw [spot,ite_eq_right hx,Functor.map_zero,zero_comp,
      s.gaze_off M (disjoint_compl_right.mono_right sub)]

end Sheet
end BSD.P3.Raw

end
end OAI.NumberTheory.BirchSwinnertonDyer
