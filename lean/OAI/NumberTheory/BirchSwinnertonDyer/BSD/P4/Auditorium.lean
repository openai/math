module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Orchestra.Expo

/-!
# Screening the physical orchestra

For a player, take all viewers with a reader. This salon
can record the player in its actor room.

We realize the scenery on the physical Čech complexes. Use the
lens at compatible formal pitches for the four products. The
compatibilities (see [Scenic](Dawn/Scenic.lean)) follow from the compatibilities
of stacks; the joins divide up the axes definitionally, so pixels
for associativity match exactly atop a shared chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P2 BSD.P4.Maneuver BSD.P4.Dawn

namespace BSD.P4.Dawn.Salon
variable {P : Type*} [Category.{0} P] [Preadditive P]

lemma lift_view (s : Salon P) {X Y A B}
    (a : s.room.see.obj X ≅ A) (b : s.room.see.obj Y ≅ B)
    (f : A ⟶ B)
    (x : ∀ i, (s.tests i).ch.Label A) (y : ∀ i, (s.tests i).ch.Label B)
    (ka : ∀ i, (s.tests i).ch.Keeps (s.plate i X) (x i) a.hom)
    (kb : ∀ i, (s.tests i).ch.Keeps (s.plate i Y) (y i) b.hom)
    (k : ∀ i, (s.tests i).ch.Keeps (x i) (y i) f) :
    ∃ g, s.room.see.map g ≫ b.hom = a.hom ≫ f := by
  obtain ⟨g,w⟩ := s.booth.lifts ((a.hom ≫ f) ≫ b.inv)
    (fun i => ((ka i).comp (k i)).comp (kb i).inv)
  exact ⟨g,(Iso.eq_comp_inv _).mp w⟩

end BSD.P4.Dawn.Salon
namespace BSD.P4.Snake.Perf

universe k

variable {C : Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
    {X : Perf C T v u}

namespace Player

variable {o : Voice} (D : X.Player o)

abbrev salon : Salon D.P where
  ι := Σ v : Viewer.{k} D.P, D.Reader v
  v i := i.1

/-- The physical cell at a formal pitch, for any slot list. -/
abbrev actual (σ : State T (o.axes T)) (F : List (Edge ℝ)) (d : Form) : D.View :=
  film (D.stave σ F) (X.pitch σ d)

variable {D} in
abbrev glance (i : D.salon.{k}.ι) (σ F d) :
    i.1.Look ((D.stave σ F).obj (X.pitch σ d)) :=
  i.2.act σ F d

abbrev subtitle (i : D.salon.{k}.ι) (σ F d) :
    (D.salon.tests i).ch.Label (D.actual σ F d) :=
  i.1.mark (glance i σ F d)

abbrev formal (σ) := (X.pitch σ).functor ⋙ RΓ (D.model σ)

def Captures (R : D.Album D.salon.{k}.room.see) : Prop :=
  ∀ σ i d, (D.salon.tests i).ch.Keeps
    (D.salon.plate i ((R.bundle σ).obj.obj d))
    (D.subtitle i σ [] d) (R.see σ d).hom

lemma exists_capture :
    ∃ R : D.Album D.salon.{k}.room.see, D.Captures R := by
  choose Y e h using (fun σ =>
    D.salon.{k}.booth.tracks (D.formal σ) (fun d i => D.subtitle i σ [] d)
      (fun f i => (i.2.inc σ f.le).keeps))
  exact ⟨⟨Y,fun σ => ⟨e σ⟩⟩,h⟩

variable {D} {R : D.Album D.salon.{k}.room.see}
    {F : List (Edge ℝ)}
set_option backward.isDefEq.respectTransparency false

lemma Captures.view (h : D.Captures R) (σ) (i : D.salon.ι)
    (l : Lit (o.axes T) F) (fr : Forest F) (d) :
    (D.salon.tests i).ch.Keeps
      (D.salon.plate i (((R.bundle σ).slot F).obj d))
      (D.subtitle i σ F d) (R.view σ F d).hom := by
  refine (D.salon.keeps_plate i (((R.bundle σ).π F).app d)).epi ?_
  erw [R.view_π σ F d]
  exact (h σ i d).comp (i.2.π σ l fr d).keeps

lemma glance_π (i : D.salon.{k}.ι) (σ) (l : Lit (o.axes T) F) (fr : Forest F) (d) :
    i.1.Follows (glance i σ [] d) (glance i σ F d) ((D.π σ F).app _) :=
  i.2.π σ l fr d

lemma glance_wire (i : D.salon.{k}.ι) {e σ τ} (r : Run e σ τ) (d) :
    i.1.Follows (glance i σ [e] d) (glance i τ [e] d)
      ((D.play r).app _ _ (X.pitch_step o r d).le) :=
  i.2.wire r d

def Captures.record (h : D.Captures R) : D.Record D.salon.{k}.room.see where
  toAlbum := R
  write {e σ τ} r d := by
    have l : Lit (o.axes T) [e] := by simpa [Lit] using r.live
    have fr : Forest [e] := by simp [Forest]
    refine D.salon.lift_view (R.see σ d) (R.view τ [e] d) (D.press r d)
      (fun i => D.subtitle i σ [] d) (fun i => D.subtitle i τ [e] d)
      (fun i => h σ i d) (fun i => h.view τ i l fr d) (fun i => ?_)
    exact (without_expected_type (glance_π i σ l fr d).keeps.comp (glance_wire i r d).keeps)

variable (D)

def record : D.Record D.salon.{k}.room.see :=
  Captures.record D.exists_capture.choose_spec

lemma captures : D.Captures D.record.{k}.toAlbum :=
  D.exists_capture.choose_spec
end Player

namespace Orchestra
variable (M : X.Orchestra)

abbrev salon (o : Voice) := (M.player o).salon.{k}

abbrev pit : Pit where
  room o := (M.salon.{k} o).room
  pair p := Salon.chord _ _ _ (M.K p)
  σ := M.σ
  rot := M.σ.day
  coh := M.σ.day_reps

abbrev recd (o : Voice) : (M.player o).Record (M.pit.{k}.room o).see :=
  (M.player o).record

abbrev concert : Show T M.pit.{k} where
  deck o := (M.recd o).deck

end Orchestra
end BSD.P4.Snake.Perf

namespace BSD.P4.Dawn.Lens

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K]
    {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {W : Type} [AddCommGroup W] [PartialOrder W]
    (r : RayData I W T) (s : RayData J W U) (t : RayData K W V)
    (τ : TMap₂ T U V) (p : Partition I J K)

private lemma sum_split {A : Type*} [AddCommMonoid A] (f : K → A) :
    (∑ i, f (p.l i)) + ∑ j, f (p.r j) = ∑ k, f k := by
  change (∑ i, f (p.l.toEmbedding i)) + ∑ j, f (p.r.toEmbedding j) = _
  rw [← Finset.sum_map _ p.l.toEmbedding, ← Finset.sum_map _ p.r.toEmbedding,
      ← Finset.sum_union]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      iff_true]
    exact p.cover k
  · rw [Finset.disjoint_left]
    intro k hi hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,w⟩ := Finset.mem_map.mp hj
    exact p.ne i j w.symm

lemma top_join
    (l : ∀ i b w, τ.lin₁ (r.ray i b w) = t.ray (p.l i) b w)
    (a : ∀ j b w, τ.lin₂ (s.ray j b w) = t.ray (p.r j) b w)
    {x y z} (h : τ x y = z) (c : Chart K) (w) :
    τ (top r x (p.L c) w) (top s y (p.R c) w) = top t z c w := by
  change τ (x+r.bump (p.L c) w) (y+s.bump (p.R c) w) = z+t.bump c w
  rw [τ.add₂,τ.add₁,h,add_assoc,r.bump_eq,s.bump_eq,t.bump_eq]
  simp only [map_sum,l,a]
  exact congrArg (z + ·) (sum_split p (fun k => ∑ b ∈ (c k).toFinset, t.ray k b w))

end BSD.P4.Dawn.Lens

namespace BSD.P4.LegTwist

variable {I J P S L : Type*} {W : Type}
  [AddCommGroup P] [PartialOrder P] [Apart P]
  [AddCommGroup W] [PartialOrder W] [Mass P W]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup L] [PartialOrder L]

lemma inflate_ray (A : Atlas P) (r : P) (e : I ↪ J) (i b w) :
    (inflateTMap r e).lin ((rays (A.rays I S) L).ray i b w) =
      (rays (A.rays J S) L).ray (e i) b w := by
  change (plain (S := S) (L := L) (Twist.unary i (A.ray b w))).extend e =
    plain (Twist.unary (e i) (A.ray b w))
  exact LegTwist.ext (by simp) (map_zero (piExtend (L := L) e))

end BSD.P4.LegTwist

namespace BSD.P4.Snake.Perf
variable {C : Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
    (X : Perf C T v u) (p : Duet)

abbrev partition :
    Partition (X.W p.left).I (X.W p.right).I (X.W p.out).I where
  l := ⟨(X.L p).e,Iff.rfl⟩
  r := ⟨(X.R p).e,Iff.rfl⟩
  ne i j h := (p.ahead T j.property i.property).ne' (congrArg Subtype.val h)
  cover k := by
    have hk : k.val ∈ (p.left.axes T) ∪ (p.right.axes T) := by
      rw [(p.split T).union_eq]
      exact k.property
    rcases Finset.mem_union.mp hk with h|h
    · exact Or.inl ⟨⟨_,h⟩,rfl⟩
    · exact Or.inr ⟨⟨_,h⟩,rfl⟩

abbrev frame :
    Lens.Frame (X.W p.left).rays (X.W p.right).rays (X.W p.out).rays (X.link p) where
  toPartition := X.partition p
  desc j i := p.ahead T j.property i.property
  join := Lens.top_join _ _ _ (X.link p) (X.partition p)
    (LegTwist.inflate_ray (atlas _) (X.W p.out).ref (X.L p).e)
    (LegTwist.inflate_ray (atlas _) (X.W p.out).ref (X.R p).e)

namespace Orchestra
universe k
variable {X p} (M : X.Orchestra)
    {i : State T (p.left.axes T)} {j : State T (p.right.axes T)}
    {o : State T (p.out.axes T)}

@[reducible] def pane (z : p.Join i j o) :
    Lens.StackLit (X.frame p) (M.K p)
      ((M.player _).model i) ((M.player _).model j) ((M.player _).model o) :=
  ⟨Player.pm .., Player.pm .., Player.pm .., M.join z⟩

end Orchestra
end BSD.P4.Snake.Perf

namespace BSD.P4.Snake.Perf

variable {C : Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
    {X : Perf C T v u} {p : Duet}
    {i : State T (p.left.axes T)} {j : State T (p.right.axes T)}
    {o : State T (p.out.axes T)}

variable (X) in
lemma link_spot (z : p.Join i j o)
    {t a b c} (s : (Fork T p).Spot t a b c) :
    X.link p (X.height i a) (X.height j b) = X.height o c := by
  unfold height
  obtain ⟨rfl,rfl,rfl⟩ := s
  rw [X.pitch_link z]
  exact congrArg (X.pitch o) (congrArg₂ (· + ·) (Here.crop' _ _) (Here.crop' _ _))

end BSD.P4.Snake.Perf

namespace BSD.P4.Snake.Perf

universe k

variable {C : Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
    {X : Perf C T v u} {o : Voice}

namespace Player
variable (D : X.Player o)

abbrev scape : Scape T (o.axes T) D.View where
  base σ d := film (D.model σ) (X.height σ d)
  slot σ F d := film (D.stave σ F) (X.height σ d)
  inc σ {_ _} f := castUp (D.model σ) ((X.pitch σ).functor.map f)
  proj σ F d := castMap (D.π σ F) (X.pitch σ d)
  wire r d := castSat (D.play r) (X.pitch_step o r d).le
  face {_} a b d {_ _} f := (D.faces (.single a b) d).map f

abbrev scenery : Scenery T (o.axes T) D.salon.{k}.room where
  toScape := D.scape
  mild σ d := Lens.mild (D.pm σ) (X.pitch σ d)

variable {D}

@[reducible] def Record.mask {A : Type*} [Category* A] [Abelian A]
    {O : A ⥤ D.View} [PreservesFiniteColimits O] [O.Faithful] (R : D.Record O) :
    D.scape.Cast R.deck O where
  see := R.see
  view := R.view
  inc σ {_ _} f := R.see_map σ f
  proj := R.view_π
  wire := R.view_play_edge
  face {_} a b d {_ _} f := R.view_faces (.single a b) d f

@[reducible] def render (D : X.Player o) :
    D.scenery.Render D.record.{k}.deck :=
  D.record.mask

end Player

namespace Orchestra

variable (M : X.Orchestra)

section
variable {p : Duet} {i : State T (p.left.axes T)}
    {j : State T (p.right.axes T)} {k : State T (p.out.axes T)}
    (z : p.Join i j k) {F : List (Edge ℝ)}

@[reducible] def paneL (l : Bright (p.left.axes T) F) :
    Lens.StackLit (X.frame p) (M.K p)
      ((M.player _).stave i F)
      ((M.player _).model j)
      ((M.player _).stave k F) :=
  ⟨Player.stavePM _ _ l.forest, Player.pm .., Player.stavePM _ _ l.forest,
    M.joinL z l.live l.forest⟩

@[reducible] def paneR (l : Bright (p.right.axes T) F) :
    Lens.StackLit (X.frame p) (M.K p)
      ((M.player _).model i)
      ((M.player _).stave j F)
      ((M.player _).stave k F) :=
  ⟨Player.pm .., Player.stavePM _ _ l.forest, Player.stavePM _ _ l.forest,
    M.joinR z l.live l.forest⟩

end

abbrev stage : Scenic T M.pit.{k} where
  part v := (M.player v).scenery
  base z _ _ _ _ h := (M.pane z).wall (X.link_spot z h)
  slot z _ _ _ _ h _ l := (M.paneL z l).wall (X.link_spot z h)
  slot' z _ _ _ _ h _ l := (M.paneR z l).wall (X.link_spot z h)

abbrev render : M.stage.{k}.Render M.concert where
  part v := (M.player v).render

private lemma clear_inc {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Dawn.Fork T p).Spot t a b c)
    {t' a' b' c'} (g : (Dawn.Fork T p).Spot t' a' b' c')
    (x : a ⟶ a') (y : b ⟶ b') (w : c ⟶ c') :
    (M.stage.{k}.base z h).Natural (M.stage.{k}.base z g)
      ((M.stage.{k}.part _).inc i x) ((M.stage.{k}.part _).inc j y) ((M.stage.{k}.part _).inc k w) :=
  (without_expected_type (M.pane z).natural_up (X.link_spot z h) (X.link_spot z g)
    ((X.pitch i).functor.map x) ((X.pitch j).functor.map y) ((X.pitch k).functor.map w))

private lemma clear_proj {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Dawn.Fork T p).Spot t a b c) {F} (l : Bright (p.left.axes T) F) :
    (M.stage.{k}.base z h).Natural (M.stage.{k}.slot z h l)
      ((M.stage.{k}.part _).proj i F a) (𝟙 _) ((M.stage.{k}.part _).proj k F c) :=
  (without_expected_type (M.pane z).natural_mapL (X.link_spot z h) (M.paneL z l)
    (M.joinL_π z l.live l.forest))

private lemma clear_proj' {p : Duet} {i j k} (z : p.Join i j k)
    {t a b c} (h : (Dawn.Fork T p).Spot t a b c) {F} (l : Bright (p.right.axes T) F) :
    (M.stage.{k}.base z h).Natural (M.stage.{k}.slot' z h l)
      (𝟙 _) ((M.stage.{k}.part _).proj j F b) ((M.stage.{k}.part _).proj k F c) :=
  (without_expected_type (M.pane z).natural_mapR (X.link_spot z h) (M.paneR z l)
    (M.joinR_π z l.live l.forest))

private lemma clear_wire {p : Duet} {i j k i' k' e} (z : p.Join i j k) (z' : p.Join i' j k')
    (r : Run e i i') (s : Run e k k') {t a b c} (h : (Dawn.Fork T p).Spot t a b c) :
    (M.stage.{k}.slot z h (.one r.live)).Natural (M.stage.{k}.slot z' h (.one r.live))
      ((M.stage.{k}.part _).wire r a) (𝟙 _) ((M.stage.{k}.part _).wire s c) :=
  (without_expected_type (M.paneL z (.one r.live)).natural_satL (X.link_spot z h)
    (M.paneL z' (.one r.live)) (X.link_spot z' h)
    (M.play_edgeL z z' r s) (X.pitch_step p.left r a).le (X.pitch_step p.out s c).le)

private lemma clear_wire' {p : Duet} {i j k j' k' e} (z : p.Join i j k) (z' : p.Join i j' k')
    (r : Run e j j') (s : Run e k k') {t a b c} (h : (Dawn.Fork T p).Spot t a b c) :
    (M.stage.{k}.slot' z h (.one r.live)).Natural (M.stage.{k}.slot' z' h (.one r.live))
      (𝟙 _) ((M.stage.{k}.part _).wire r b) ((M.stage.{k}.part _).wire s c) :=
  (without_expected_type (M.paneR z (.one r.live)).natural_satR (X.link_spot z h)
    (M.paneR z' (.one r.live)) (X.link_spot z' h)
    (M.play_edgeR z z' r s) (X.pitch_step p.right r b).le (X.pitch_step p.out s c).le)

private def Knot {o : Pit} (S : Scenic T o) {i a x}
    (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L)
    (m : (o.hall T).Meet) :=
  Four o.rot (S.base (.ba hi ha) m.ba) (S.base (.al ha hx) m.ac)
    (S.base (.bal hi ha hx) m.up) (S.base (.bal' hi ha hx) m.dn)

private lemma clear_knot {i a x} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L)
    (m : (M.pit.{k}.hall T).Meet) :
    Knot M.stage hi ha hx m := by
  have w := (Lens.four
    (M.pane (.ba hi ha) : _) (M.pane (.al ha hx) : _)
    (M.pane (.bal hi ha hx) : _) (M.pane (.bal' hi ha hx) : _) M.σ.day
    (X.link_spot (.ba hi ha) m.ba) (X.link_spot (.al ha hx) m.ac)
    (X.link_spot (.bal hi ha hx) m.up) (X.link_spot (.bal' hi ha hx) m.dn)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (M.assoc_join_high hi ha hx))
  exact w

lemma clear : M.stage.{k}.Clear where
  inc := M.clear_inc
  proj := M.clear_proj
  proj' := M.clear_proj'
  wire := M.clear_wire
  wire' := M.clear_wire'
  knot := M.clear_knot

end Orchestra
end BSD.P4.Snake.Perf

end OAI.NumberTheory.BirchSwinnertonDyer
