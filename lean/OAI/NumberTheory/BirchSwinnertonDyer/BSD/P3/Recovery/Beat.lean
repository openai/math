module
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Stabilize
import OAI.NumberTheory.BirchSwinnertonDyer.Limits

/-!
# Near-center detection in degree one

On a finite block, given a rectangle and a palette level for colours, there
is a single window near time zero that suffices to detect cohomology (by
evaluating a one-cocycle on each edge at this window, in monochrome).
Moreover it can have the richness needed for triangle tests.

Here the same window works for any of the raw nodes whose palette allows
the given level, and any coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P4 Stars Raw

/-- At least three live vertices. -/
structure Block (C : Context) where
  J : Finset ℝ
  live : (J : Set ℝ) ⊆ C.model.axes
  size : 3 ≤ J.card

variable {C : Context} (B : Block C) {n n' : Node}
variable {F : Level} {γ : F.G} {w p q : Window} {x y : Spoke} {L : ℝ}

namespace Block

def bound (D : Sheet C) : ℝ :=
  Finset.sup' B.J (Finset.card_pos.mp (lt_of_lt_of_le (by decide) B.size)) D.width

theorem le_bound (D : Sheet C) (i : B.J) : D.width i ≤ B.bound D :=
  Finset.le_sup' _ i.prop

theorem natCard : 3 ≤ Nat.card B.J := by simpa using B.size

theorem nonempty : Nonempty B.J :=
  (Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide) B.natCard)).1

theorem fresh (i j : B.J) : ∃ k, i ≠ k ∧ j ≠ k := by
  have : ({i,j} : Finset B.J).card < (Finset.univ : Finset B.J).card := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    apply lt_of_lt_of_le _ B.natCard
    apply lt_of_le_of_lt (Finset.card_insert_le ..)
    simp
  obtain ⟨k,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  exact ⟨k,by simpa [ne_comm] using h⟩

theorem vertex_ok (i : B.J) : n.Ok C.model.axes (Aster.single i) := by
  apply Node.ok_short
  refine ⟨⟨?_,fun _ => Node.Hue.const _⟩, ?_⟩
  · simpa [Aster.single] using B.live i.prop
  · simp [Aster.single,Aster.Leaf]

end Block

def Span (L : ℝ) (w : Window) :=
  ShortWind L (fun _ : G => w)

theorem Span.of_le (h : Span L w) (le : p ≤ w) : Span L p :=
  ShortWind.of_le h (fun _ => le)

theorem Span.mono {L'} (h : Span L w) (le : L ≤ L') : Span L' w :=
  ShortWind.mono h le

theorem Span.single (h : Span L w) : ShortWind L (Spoke.single F γ w) := by
  apply ShortWind.of_le h
  intro g
  simp only [Spoke.single]; split <;> simp

theorem span_single (h : ShortWind L (Spoke.single F γ w)) : Span L w := by
  obtain ⟨a,b,e,h⟩ := h
  obtain ⟨g,hg⟩ := F.surjective_res γ
  exact ⟨a,b,e,fun _ => by simpa [Spoke.single_eq hg] using h g⟩

theorem Near.span {d : ℝ} (h : Near d w) (e : 2*d < L) : Span L w :=
  ⟨-d,d,by linarith,fun _ _ hp => abs_le.mp (h _ hp)⟩

def Brief : Node → Spoke → Prop
  | .glob S => ShortWind (Node.reach S)
  | .disc p => ShortWind (Real.log (p:ℕ))
  | .laur _ => fun _ => True

structure Fine (n : Node) (x : Spoke) : Prop where
  hue : n.Hue x
  brief : Brief n x

def Short (n : Node) (w : Window) : Prop := Brief n (fun _ => w)
abbrev Sees (n : Node) (F : Level) : Prop := n.Hue F.res

theorem Brief.of_le (h : Brief n x) (le : y ≤ x) : Brief n y := by
  cases n; exact ShortWind.of_le h le; trivial; exact ShortWind.of_le h le

theorem Short.of_le (h : Short n w) (le : p ≤ w) : Short n p :=
  Brief.of_le h fun _ => le

theorem Brief.mono (h : Brief n x) (e : n ≤ n') : Brief n' x := by
  cases e with
  | enlarge g => exact ShortWind.mono h (Node.reach_mono g)
  | toDisc g => exact ShortWind.mono h (Node.reach_le g)
  | _ => first | exact h | trivial

theorem Short.mono (h : Short n w) (e : n ≤ n') : Short n' w :=
  Brief.mono h e

theorem Fine.mono (h : Fine n x) (e : n ≤ n') : Fine n' x :=
  ⟨h.hue.mono e,h.brief.mono e⟩

theorem Span.short (h : Span (Real.log 2) w) : Short n w := by
  cases n with
  | glob => exact h.mono (Node.le_reach fun p _ => Node.log_two_le p)
  | disc => exact h.mono (Node.log_two_le _)
  | laur => trivial

theorem Short.plain (h : Short n w) : Fine n (fun _ => w) :=
  ⟨.const _,h⟩

theorem Short.single (h : Short n w) (c : Sees n F) : Fine n (Spoke.single F γ w) := by
  classical
  refine ⟨c.map (fun g => if g = γ then w else 0), Brief.of_le h ?_⟩
  intro g; simp only [Spoke.single]; split <;> simp

theorem sees_local {v} : Sees (.laur v) F :=
  .laur ((IsLocallyConstant.iff_continuous _).mpr F.continuous_res)

theorem short_local {v} : Short (.laur v) w := trivial

theorem good_single {z} {i j : ℝ} (ij : i ≠ j) (h : Good (edge i j (Spoke.single F γ w)) z) :
    F.res (z j * (z i)⁻¹) = γ :=
  of_not_not (fun e => h _ (edge_leaf.mpr ⟨rfl,ij⟩) (Spoke.single_ne e))

theorem ok_fine {a : Spokes} (l : ↑a.face ⊆ C.model.axes)
    (h : ∀ i, Fine n (a.wind i)) : n.Ok C.model.axes a := by
  have k : (n.base C.model.axes).Valid a := ⟨l,fun _ => (h _).hue⟩
  cases n with
  | laur => exact k
  | _ => exact ⟨k,fun _ _ => (h _).brief⟩

namespace Block
variable (i j k : B.J)

theorem edge_ok (hx : Fine n x) : n.Ok C.model.axes (edge i j x) :=
  ok_fine (by simpa [Set.insert_subset_iff] using And.intro (B.live i.prop) (B.live j.prop)) (fun _ => hx)

theorem triangle_ok (hx : Fine n x) (hy : Fine n y) :
    n.Ok C.model.axes (triangle i j k x y) :=
  ok_fine (by simpa [Set.insert_subset_iff] using And.intro (B.live i.prop) (And.intro (B.live j.prop) (B.live k.prop)))
    (by intro _; rw [triangle_wind]; split <;> assumption)

abbrev vertex : Wheel C n :=
  ⟨_, B.vertex_ok i⟩

abbrev path (hx : Fine n x) : Wheel C n :=
  ⟨_, B.edge_ok i j hx⟩

abbrev arc (c : Sees n F) (γ : F.G) (s : Short n w) :=
  B.path i j (s.single (γ := γ) c)

abbrev localArc {v : Place ℚ} (γ : F.G) (w : Window) : Wheel C (.laur v) :=
  B.arc i j sees_local γ (w:=w) short_local

abbrev tri (hx : Fine n x) (hy : Fine n y) : Wheel C n :=
  ⟨_, B.triangle_ok i j k hx hy⟩

end Block

structure Beat (D : Sheet C) (F : Level) (w : Window) : Prop where
  rich : Rich F (B.bound D) w
  span : Span (Real.log 2) w
  beat : ∃ S : Stencil,
    S.width B.J.card < Real.log 2 ∧ B.bound D < S.bar.area ∧
    (S.up (B.J.card-2)).canopy.window ≤ w

theorem exists_beat (D : Sheet C) (F : Level) {d : ℝ} (hd : 0 < d) :
    ∃ w : Window, Beat B D F w ∧ Near d w := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let δ := min d (Real.log 2 / 3)
  have pos : 0 < δ := by positivity
  have lt : δ ≤ Real.log 2 / 3 := min_le_right ..
  obtain ⟨S,SW,SA⟩ := Stencil.exists_small B.J.card pos (B.bound D)
  obtain ⟨w,N,R,h⟩ := exists_rich_ge pos F (B.bound D)
    (Near.mono (S.window_bound _ 2) SW.le)
  exact ⟨w, ⟨R, N.span (by linarith), S, by linarith, SA,h⟩, N.mono (min_le_left ..)⟩

variable {B} {D : Sheet C}
theorem Beat.short (h : Beat B D F w) : Short n w := h.span.short

/-! ## Recombining colours -/

open Classical in
noncomputable def sector (w : Window) (t : Finset F.G) : Spoke :=
  fun g => if F.res g ∈ t then w else 0

theorem fine_sector (c : Sees n F) (s : Short n w) (t : Finset F.G) :
    Fine n (sector w t) := by
  classical
  refine ⟨c.map (fun g => if g ∈ t then w else 0), Brief.of_le s ?_⟩
  intro g; simp only [sector]; split <;> simp

open Classical in
noncomputable def addHue {i j : ℝ} (ij : i ≠ j) {t : Finset F.G} (fresh : γ ∉ t)
    (w : Window) : BinaryCut ℝ G where
  parent := edge i j (sector w (insert γ t))
  i := j
  leaf := edge_leaf.mpr ⟨rfl,ij⟩
  u := sector w t
  v := Spoke.single F γ w
  both := sector w (∅ : Finset F.G)
  hi g u := by
    by_cases e : F.res g = γ
    · simp [sector, e, fresh, Spoke.single, w.nonneg]
    · simp [sector, e, Spoke.single, Window.nonneg]
  lo g u := by
    by_cases e : F.res g = γ
    · simp [sector, e, fresh, Spoke.single, w.nonneg]
    · simp [sector, e, Spoke.single, Window.nonneg]
  sep := by
    refine ⟨1,zero_lt_one,fun g => ?_⟩
    by_cases e : F.res g = γ
    · simp [sector, e, fresh, Spoke.single, not_lt.mpr (w.nonneg _)]
    · simp [e, Spoke.single, not_lt.mpr (Window.nonneg ..)]

private theorem ok_setWind (i j : B.J) (hx : Fine n x) (hy : Fine n y) :
    n.Ok C.model.axes ((edge i j x).setWind j y) := by
  refine ok_fine (B.edge_ok i j hx).valid.1 ?_
  intro l
  obtain rfl | e := eq_or_ne l j
  · simpa
  rw [Aster.setWind_wind_of_ne _ e]; exact hx

theorem le_setWind {i j : ℝ} : edge i j y ≤ (edge i j x).setWind j y := by
  refine Aster.le_root Finset.Subset.rfl rfl (fun _ h => ?_)
  rw [(edge_leaf.mp h).1, Aster.setWind_wind_self]; exact le_rfl

theorem hue_within (c : Sees n F) (s : Short n w)
    (i j : B.J) (ij : i.val ≠ j.val) {t : Finset F.G} (fresh : γ ∉ t) :
    (addHue ij fresh w).Within (n.Ok C.model.axes) :=
  ⟨B.edge_ok i j (fine_sector c s _),
    ok_setWind i j (fine_sector c s _) (fine_sector c s _),
    ok_setWind i j (fine_sector c s _) (s.single c),
    ok_setWind i j (fine_sector c s _) (fine_sector c s ∅)⟩

open _root_.CategoryTheory CategoryTheory Limits SharedCat FM

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {E : Type*} [Category* E] [Abelian E] {X : Wheel C n ⥤ E}
variable (U : FaceLimit X)

def Quiet {B : Block C} (z : El ((U.low B.J).X 1)) (i j : B.J) (A : Wheel C n) : Prop :=
  ∃ hi hj, ap (U.side A i j hi hj) z = 0

variable {U} {z : El ((U.low B.J).X 1)} {i j : B.J}

theorem Quiet.eq {A} (h : Quiet U z i j A) {hi hj} :
    ap (U.side A i j hi hj) z = 0 := let ⟨_,_,e⟩ := h; e

theorem Quiet.mono {A A'} (h : Quiet U z i j A) (le : A ≤ A') : Quiet U z i j A' := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨le.1 a,le.1 b,?_⟩
  rw [← U.side_map (homOfLE le) _ _ a b, ap_comp,h,map_zero]

theorem quiet_cut (sub : Subdivision X) {u : BinaryCut ℝ G} (t : u.Within (n.Ok C.model.axes))
    (hl : Quiet U z i j ⟨_,t.left⟩)
    (hr : Quiet U z i j ⟨_,t.right⟩) : Quiet U z i j ⟨_,t.parent⟩ := by
  obtain ⟨a,b,hl⟩ := hl
  refine ⟨a,b,(sub.pullback u t).el_ext ?_ ?_⟩
  · rw [map_zero,arrow,← ap_comp, U.side_map]; exact hl
  · rw [map_zero,arrow,← ap_comp, U.side_map]; exact hr.eq

theorem quiet_plain (sub : Subdivision X) (c : Sees n F) (s : Short n w) (ij : i ≠ j)
    (h : ∀ γ, Quiet U z i j (B.arc i j c γ s)) :
    Quiet U z i j (B.path i j s.plain) := by
  classical
  suffices ∀ t : Finset F.G, Quiet U z i j (B.path i j (fine_sector c s t)) by
    apply (this .univ).mono
    exact edge_anti (fun _ => by simp [sector])
  intro t
  induction t using Finset.induction_on with
  | empty =>
    apply (h 1).mono
    exact edge_anti (fun _ => by simp [sector])
  | @insert γ t fresh ih =>
    exact quiet_cut sub (hue_within c s i j (fun e => ij (Subtype.ext e)) fresh)
      (ih.mono le_setWind) ((h γ).mono le_setWind)

variable [HasLimitsOfSize.{0,0} E] [AB5StarOfSize.{0,0} E]

/-- If all readings at that single window vanish (descending orientation),
the cohomology class vanishes. -/
theorem Beat.detect (c : Sees n F) (hX : Stable X (n.base C.model.axes) (Real.log 2) D.width)
    (b : Beat B D F w) (hz : IsCycle (U.low B.J) 1 z)
    (h : ∀ i j : B.J, j < i → ∀ γ, Quiet U z i j (B.arc i j c γ b.short)) :
    IsBoundary (U.low B.J) 1 z := by
  obtain ⟨S,SW,SA,p⟩ := b.beat
  let root (s : FaceIx B.J) : s.val := ⟨_, s.val.max'_mem s.prop.2⟩
  let m := S.mesh G le_rfl root
  let u : Sample (n.Ok C.model.axes) := ⟨B.J,m,fun s =>
    Node.ok_short _ (S.mesh_short _ root B.live SW s)⟩
  have firm : m.Firm (Real.log 2) D.width :=
    ⟨_, S.mesh_tile _ root ((S.le_width _).trans_lt SW)
      (fun i hi => (B.le_bound D ⟨i,hi⟩).trans_lt SA)⟩
  have size : (1 : ℤ) - (-1) + 1 ≤ B.J.card := by have := B.size; omega
  refine (mono_homologyMap_iff _ _).mp (U.mono_eval hX u firm _ _ size) z hz ?_
  suffices ap ((U.eval (-1) u).f 1) z = 0 by rw [this]; exact isBoundary_zero ..
  refine U.eval_edge_zero u z ?_
  intro (i : B.J) (j : B.J) lt hi hj
  have hp := quiet_plain hX.regular.subdiv c b.short lt.ne' (h i j lt)
  refine (hp.mono ?_).eq
  change edge i.val j.val (fun _ => w) ≤ m.star (FaceLimit.pair i j)
  refine Aster.le_root Finset.Subset.rfl ?_ (fun _ _ _ => ?_)
  · change i.val = ({i.val,j.val} : Finset ℝ).max' (by simp)
    rw [Finset.max'_insert _ _ (by simp), Finset.max'_singleton]
    exact (max_eq_left (show j.val ≤ i.val from lt.le)).symm
  · change (S.up (B.J.card-(FaceLimit.pair i j).val.card)).canopy.window ≤ w
    rwa [FaceLimit.pair_card lt]

lemma Block.bound_mono (B : Block C) : Monotone B.bound :=
  fun _ _ le => Finset.sup'_le _ _ (fun i hi =>
    (Sheet.width_mono le i).trans (B.le_bound _ ⟨i,hi⟩))


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
