import OAI.CategoryTheory.DG.WordGrammar
import OAI.Geometry.Skein.Collar.BoundaryLabels
import OAI.Geometry.Skein.SeamGrammar.CollarProfiles

/-!
Ordered intervals schedule the letters of each seam word, subject to its anchored ends.
-/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v

variable {C : Type u} [WordGrammar C]
variable {c d : C}

def endAt {c : C} (e : Edge c) : Bool → Vertex C
  | false => (arc e).src
  | true => (arc e).dst

structure AnchorSystem (C : Type u) [WordGrammar C] where
  flag : Vertex C → Option Bool
  points {c : C} (e : Edge c) {b i : Bool} : flag (endAt e b) = some i → b = i
  single {c : C} {e f : Edge c} {b : Bool} :
    flag (endAt e b) = some b → flag (endAt f b) = some b → e = f

variable (r : AnchorSystem C)

namespace AnchorSystem

abbrev Anchor (e : Edge c) (b : Bool) := r.flag (endAt e b) = some b

def scale (e : Edge c) : ℝ :=
  if r.Anchor e false then
    if r.Anchor e true then 1 else 1/2
  else
    if r.Anchor e true then 1/2 else 1

theorem scale_pos (e : Edge c) : 0 < r.scale e := by
  unfold scale
  split <;> split <;> norm_num

def Keeps (e : Edge c) (f : Edge d) :=
  ∀ b : Bool, r.Anchor e b → endAt e b = endAt f b

theorem keeps_refl (e : Edge c) : r.Keeps e e := fun _ _ => rfl

def LiftsEdges (c d : C) := ∀ e : Edge c, ∃ f : Edge d, r.Keeps e f

def Anchored (c : C) := ∃ (e : Edge c) (b : Bool), r.Anchor e b

def Left (c : C) := ∃ e : Edge c, r.Anchor e false

def Shared (c d : C) := ∃ (e : Edge c) (f : Edge d) (b : Bool),
  r.Anchor e b ∧ endAt e b = endAt f b

variable {r} {b : Bool}

theorem Keeps.anchor {e : Edge c} {f : Edge d} (h : r.Keeps e f)
    (h' : r.Anchor e b) : r.Anchor f b := by
  unfold Anchor
  rwa [← h b h']

theorem LiftsEdges.anchored (h : r.LiftsEdges c d) : r.Anchored c → r.Anchored d := by
  rintro ⟨e, b, hb⟩
  obtain ⟨f, hf⟩ := h e
  exact ⟨_, _, hf.anchor hb⟩

theorem LiftsEdges.left (h : r.LiftsEdges c d) : r.Left c → r.Left d := by
  rintro ⟨e, hb⟩
  obtain ⟨f, hf⟩ := h e
  exact ⟨_, hf.anchor hb⟩

end AnchorSystem

/-- Route each edge of one input. -/
structure EdgeLayout (c d : C) where
  dest : Edge c → Edge d
  profiles : Edge c → CollarProfile
  keeps (e) : r.Keeps e (dest e)
  fixesEnd (e b) : r.Anchor e b → (profiles e).FixesEnd b (r.scale e / r.scale (dest e))
  separated {e e'} : e ≠ e' → dest e = dest e' →
    (profiles e).Before (profiles e') ∨ (profiles e').Before (profiles e)

theorem EdgeLayout.can {r} (p : EdgeLayout r c d) : r.LiftsEdges c d := fun e => ⟨_, p.keeps e⟩

variable {x : TermContext C}

def KeyFree (t : Expr x c) :=
  ∀ f, ∀ L ∈ t.word f, ∃ i e, L.sym = .var i e

structure Schedule (t : Expr x c) where
  keyFree : KeyFree t
  edgeLayout (i : x.Pos) (hi : i ∈ t.support) : EdgeLayout r (x.color i) c
  routed (i hi e f) {L : Letter x} : L ∈ t.word f → L.sym = .var i e →
    (edgeLayout i hi).dest e = f
  order (f) : (t.word f).Pairwise fun L L' => ∀ i hi e i' hi' e',
    L.sym = .var i e → L'.sym = .var i' e' →
    ((edgeLayout i hi).profiles e).Before ((edgeLayout i' hi').profiles e')

structure Port (Y : OpenManifold 2) (W : CollaredRegion) where
  f : Y.X → W.surface.X
  inj : Injective f
  localDiffeo (y) : LocalDiffeoAt Y W.surface f y

def Port.slot {Y : OpenManifold 2} {W : CollaredRegion} (p : Port Y W) :
    Y.X × Band → W.chamber.inside.X :=
  W.slot ∘ Prod.map p.f id

structure Background where
  Y : Manifold.Collars.OrientedManifold 2
  B : OpenManifold 2
  CoreAddress : Type v
  vertexField : Vertex C → Field Y.toOpenManifold
  auxiliaryField : Bool → Field B
  anchorAux : B.X → Bool → Prop

variable {r} {h : PhaseMode}

structure ColorModel (r : AnchorSystem C) (g : SeamGrammar.Background (C := C)) (h : PhaseMode)
    (c : C)
    extends BoundaryColor h where
  port (e : Edge c) : Port g.Y.toOpenManifold region
  aux (l : r.Left c) : Port g.B region

  positive (e : Edge c) : Manifold.Orientation.PreservesOrientation g.Y.cylinder.inside.orientation region.chamber.inside.orientation (port e).slot

  cover (x : region.surface.X) : (∃ e, x ∈ range (port e).f) ∨ (∃ l, x ∈ range (aux l).f)
  disj : Pairwise fun e e' => Disjoint (range (port e).f) (range (port e').f)
  disjAux (e l) : Disjoint (range (port e).f) (range (aux l).f)

  anchor (e y b) : region.anchor ((port e).f y) b ↔ r.Anchor e b
  anchorAux (l y b) : region.anchor ((aux l).f y) b ↔ g.anchorAux y b
  field_port (e y b) : labelField (boundaryData.sideLabels b) ((port e).f y) =
    send ((port e).localDiffeo y) (g.vertexField (endAt e b) y)
  field_aux (l y b) : labelField (boundaryData.sideLabels b) ((aux l).f y) =
    send ((aux l).localDiffeo y) (g.auxiliaryField b y)

  coreAddress : region.core → g.CoreAddress
  inj : Injective coreAddress

variable {g : SeamGrammar.Background (C := C)}

/-- Reference map near core. -/
structure Bridge (s : ColorModel r g h c) (t : ColorModel r g h d) where
  place : Manifold.Collars.OrientedEmbedding s.region.chamber.inside t.region.chamber.inside
  core (x : s.region.core) : ∃ y : t.region.core, s.coreAddress x = t.coreAddress y ∧ place.f x.1 = y.1
  aux (l l' z) : place.f ((s.aux l).slot z) = (t.aux l').slot z
  germ (e f b) : r.Keeps e f → r.Anchor e b →
    ∀ᶠ u in endFilter b, ∀ (v : Band), v.val - endpoint b = (r.scale e / r.scale f)*(u.val - endpoint b) →
      ∀ y, place.f ((s.port e).slot (y, u)) = (t.port f).slot (y, v)

structure Realization (r : AnchorSystem C) (h : PhaseMode) extends SeamGrammar.Background
    (C := C) where
  colorModel (c : C) : ColorModel r toBackground h c
  share {c d : C} {x : _} {y : _} : (colorModel c).coreAddress x = (colorModel d).coreAddress y → r.Shared c d
  hasBridge {c d : C} : r.Anchored c → r.LiftsEdges c d → Nonempty (Bridge (colorModel c) (colorModel d))

abbrev Realization.boundaryColor (G : Realization r h) (c : C) : BoundaryColor h :=
  (G.colorModel c).toBoundaryColor

structure Matches (s : ColorModel r g h c) (t : ColorModel r g h d) (p : EdgeLayout r c d)
    (q : Embedding s.region t.region) : Prop where
  core (x : s.region.core) :
    s.coreAddress x = t.coreAddress ⟨q.ambient.f x.1, q.core x.2⟩
  slot (e y u) : q.ambient.f ((s.port e).slot (y, u)) =
    (t.port (p.dest e)).slot (y, (p.profiles e).bandMap u)
  aux (l z) :
    q.ambient.f ((s.aux l).slot z) = (t.aux (p.can.left l)).slot z

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

section
variable (t : Expr x c)

/-- Location of an edge among the output words. -/
def occurrence (i : x.Pos) (hi : i ∈ t.support) (e : Edge (x.color i)) : t.Occ :=
  (t.unique_occ i hi e).exists.choose

variable {t} {i : x.Pos} {e : Edge (x.color i)} {L : Letter x} {f : Edge c}

theorem used (m : L ∈ t.word f) (eq : L.sym = .var i e) : i ∈ t.support := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp m
  exact t.support_of_occ i e ⟨f, j⟩ eq

theorem occurrence_sym (hi : i ∈ t.support) (e : Edge (x.color i)) :
    (t.letter (occurrence t i hi e)).sym = .var i e :=
  (t.unique_occ i hi e).exists.choose_spec

theorem occurrence_eq {o : t.Occ} (hi : i ∈ t.support)
    (eq : (t.letter o).sym = .var i e) : occurrence t i hi e = o :=
  (t.unique_occ i hi e).unique (occurrence_sym hi e) eq

section
variable {V : Type u} {S : Type v} {p : S → DirectedEdge V} {a b : V}

/-- In a path, rooted endpoint can only be the first/last. -/
theorem root_first (v : V) (l : List S) (hv : ∀ s ∈ l, (p s).dst ≠ v)
    (h : Runs p ⟨a, b⟩ l) (i : Fin l.length) (eq : (p (l.get i)).src = v) :
    a = v ∧ i.val = 0 := by
  induction l generalizing a with
  | nil => exact Fin.elim0 i
  | cons s l ih =>
    cases i using Fin.cases with
    | zero => exact ⟨h.1.trans eq, rfl⟩
    | succ i =>
      exact False.elim (hv s List.mem_cons_self
        (ih (fun _ m => hv _ (List.mem_cons_of_mem _ m)) h.2 i eq).1)

theorem root_last (v : V) (l : List S) (hv : ∀ s ∈ l, (p s).src ≠ v)
    (h : Runs p ⟨a, b⟩ l) (i : Fin l.length) (eq : (p (l.get i)).dst = v) :
    b = v ∧ i.val + 1 = l.length := by
  induction l generalizing a with
  | nil => exact Fin.elim0 i
  | cons s l ih =>
    cases i using Fin.cases with
    | zero =>
      cases l with
      | nil => exact ⟨h.2.symm.trans eq, rfl⟩
      | cons t _ =>
        exact False.elim (hv t (by simp) (h.2.1.symm.trans eq))
    | succ i =>
      obtain ⟨e, k⟩ := ih (fun _ m => hv _ (List.mem_cons_of_mem _ m)) h.2 i eq
      exact ⟨e, congrArg Nat.succ k⟩

end

theorem KeyFree.edge (ht : KeyFree t) (o : t.Occ)
    (eq : (t.letter o).sym = .var i e) (b : Bool) (anchor : r.Anchor e b) :
    endAt e b = endAt o.1 b ∧
      (if b then o.2.val + 1 = (t.word o.1).length else o.2.val = 0) := by
  have h : ((t.word o.1).get o.2).profile = arc e := by
    exact congrArg Symbol.profile eq
  cases b
  · refine And.imp Eq.symm id (root_first (endAt e false) (t.word o.1) ?_
      (t.spans o.1).runs o.2 (congrArg DirectedEdge.src h))
    intro L m k
    obtain ⟨_, d, sym⟩ := ht _ L m
    have E : endAt d true = endAt e false :=
      (congrArg DirectedEdge.dst (congrArg Symbol.profile sym)).symm.trans k
    exact Bool.noConfusion (r.points d ((congrArg r.flag E).trans anchor))
  refine And.imp Eq.symm id (root_last (endAt e true) (t.word o.1) ?_
    (t.spans o.1).runs o.2 (congrArg DirectedEdge.dst h))
  intro L m k
  obtain ⟨_, d, sym⟩ := ht _ L m
  have E : endAt d false = endAt e true :=
    (congrArg DirectedEdge.src (congrArg Symbol.profile sym)).symm.trans k
  exact Bool.noConfusion (r.points d ((congrArg r.flag E).trans anchor))

theorem occurrence_slot (hi : i ∈ t.support) (eq : (occurrence t i hi e).1 = f) :
    ∃ j, ((t.word f).get j).sym = .var i e ∧ occurrence t i hi e = ⟨f, j⟩ := by
  subst f
  exact ⟨_, occurrence_sym hi e, rfl⟩

abbrev EdgeProfiles (t : Expr x c) :=
  (i : x.Pos) → i ∈ t.support → Edge (x.color i) → CollarProfile

namespace EdgeProfiles

def Ordered (T : EdgeProfiles t) :=
  ∀ f, (t.word f).Pairwise fun L L' => ∀ i hi e i' hi' e',
    L.sym = .var i e → L'.sym = .var i' e' →
    (T i hi e).Before (T i' hi' e')

def PreservesEndScales (T : EdgeProfiles t) (r : AnchorSystem C) :=
  ∀ f L, L ∈ t.word f → ∀ i hi e, L.sym = .var i e → ∀ b,
    r.Anchor e b → (T i hi e).FixesEnd b (r.scale e / r.scale f)

end EdgeProfiles

theorem slot_before {i' : x.Pos} {e' : Edge (x.color i')}
    {hi : i ∈ t.support} {hi' : i' ∈ t.support}
    (h : Symbol.var i e ≠ .var i' e') (eq : (occurrence t i hi e).1 = (occurrence t i' hi' e').1) :
    (∀ T : EdgeProfiles t, T.Ordered → (T i hi e).Before (T i' hi' e')) ∨
    (∀ T : EdgeProfiles t, T.Ordered → (T i' hi' e').Before (T i hi e)) := by
  obtain ⟨j, hj, -⟩ := occurrence_slot hi eq
  obtain ⟨k, hk, -⟩ := occurrence_slot (e := e') hi' rfl
  rcases lt_trichotomy j k with lt | rfl | lt
  · exact .inl fun _ H => List.pairwise_iff_get.mp (H _) j k lt i hi e i' hi' e' hj hk
  · exact (h (hj.symm.trans hk)).elim
  · exact .inr fun _ H => List.pairwise_iff_get.mp (H _) k j lt i' hi' e' i hi e hk hj

namespace Schedule

abbrev time (a : Schedule r t) : EdgeProfiles t := fun i hi e => (a.edgeLayout i hi).profiles e

theorem ordered (a : Schedule r t) : a.time.Ordered := a.order

def ofTimetable (ht : KeyFree t) (T : EdgeProfiles t)
    (o : T.Ordered) (s : T.PreservesEndScales r) : Schedule r t where
  keyFree := ht
  edgeLayout i hi := {
    dest e := (occurrence t i hi e).1
    profiles := T i hi
    keeps e b h := (ht.edge _ (occurrence_sym hi e) b h).1
    fixesEnd e := s _ _ (List.get_mem _ (occurrence t i hi e).2) i hi e (occurrence_sym hi e)
    separated ne eq := (slot_before
      (fun h => ne (eq_of_heq (Symbol.var.inj h).2)) eq).imp (· T o) (· T o)
  }
  routed i hi e _ {_} m eq := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp m
    exact congrArg Sigma.fst (occurrence_eq (o := ⟨_, j⟩) hi eq)
  order := o

theorem dest (a : Schedule r t) (hi : i ∈ t.support) (e : Edge (x.color i)) :
    (a.edgeLayout i hi).dest e = (occurrence t i hi e).1 :=
  a.routed i hi e _ (List.get_mem _ (occurrence t i hi e).2) (occurrence_sym hi e)

theorem edgeLayout_ext {p q : EdgeLayout r c d} (dest : p.dest = q.dest)
    (plan : p.profiles = q.profiles) :
    p = q := by
  cases p; cases q; cases dest; cases plan; rfl

theorem ext {a b : Schedule r t} (h : a.edgeLayout = b.edgeLayout) : a = b := by
  cases a; cases b; cases h; rfl

theorem ext_time {a b : Schedule r t} (h : a.time = b.time) : a = b := by
  apply ext
  funext i hi
  exact edgeLayout_ext (funext fun _ => by rw [dest, dest]) (congrFun (congrFun h i) hi)

end Schedule

end

private def cut (n i : ℕ) : ℝ := (2 * i) / n - 1

private theorem cut_lo (n : ℕ) : cut n 0 = -1 := by simp [cut]

private theorem cut_hi {n : ℕ} (h : 0 < n) : cut n n = 1 := by
  rw [cut, mul_div_cancel_right₀]
  · norm_num
  positivity

private theorem cut_strict {n : ℕ} (h : 0 < n) : StrictMono (cut n) := by
  intro i j lt
  unfold cut
  gcongr

private def cutHeight (t : Expr x c) (o : t.Occ) (b : Bool) : ℝ :=
  cut (t.word o.1).length (o.2.val + b.toNat)

private theorem bounds (t : Expr x c) (o : t.Occ) :
    -1 ≤ cutHeight t o false ∧ cutHeight t o false < cutHeight t o true ∧ cutHeight t o true ≤
      1 := by
  have hn := Nat.zero_lt_of_lt o.2.isLt
  exact ⟨(cut_lo (t.word o.1).length).symm.le.trans
      ((cut_strict hn).monotone (Nat.zero_le _)),
    cut_strict hn (Nat.lt_succ_self _),
    ((cut_strict hn).monotone o.2.isLt).trans (cut_hi hn).le⟩

theorem KeyFree.schedule {t : Expr x c} (r : AnchorSystem C) (ht : KeyFree t) :
    Nonempty (Schedule r t) := by
  have ex (i : x.Pos) (hi : i ∈ t.support) (e : Edge (x.color i)) :
      ∃ p : CollarProfile, ∀ b, p.AffineAtEnd b (cutHeight t (occurrence t i hi e) b)
        (r.scale e / r.scale (occurrence t i hi e).1) := by
    have hp := div_pos (r.scale_pos e) (r.scale_pos (occurrence t i hi e).1)
    obtain ⟨low, lt, high⟩ := bounds t (occurrence t i hi e)
    obtain ⟨p, h1, h2⟩ := CollarProfile.exists_affineAtEnd low lt high hp hp
    exact ⟨p, fun b => by cases b; exact h1; exact h2⟩
  choose T hT using ex
  have aux (f : Edge c) (j : Fin (t.word f).length) (i : x.Pos)
      (hi : i ∈ t.support) (e : Edge (x.color i))
      (eq : ((t.word f).get j).sym = .var i e) (b : Bool) :
      (T i hi e).AffineAtEnd b (cut (t.word f).length (j.val + b.toNat)) (r.scale e / r.scale f) := by
    have hh := hT i hi e b
    rw [occurrence_eq (o := ⟨f, j⟩) hi eq] at hh
    exact hh
  refine ⟨.ofTimetable ht T ?_ ?_⟩
  · intro f
    apply List.pairwise_iff_get.mpr
    intro j k lt i hi e i' hi' e' h h'
    exact (aux f j i hi e h true).endpoint_eq.le.trans
      (((cut_strict (Nat.zero_lt_of_lt j.isLt)).monotone
        (show j.val + 1 ≤ k.val from lt)).trans
        (aux f k i' hi' e' h' false).endpoint_eq.ge)
  intro f L m i hi e eq b anchor
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp m
  have hh := aux f j i hi e eq b
  have eg := (ht.edge ⟨f, j⟩ eq b anchor).2
  cases b
  · rw [show j.val + false.toNat = 0 from eg, cut_lo] at hh
    exact hh
  · rw [show j.val + true.toNat = _ from eg, cut_hi (Nat.zero_lt_of_lt j.isLt)] at hh
    exact hh

end

end OAI.Geometry.Skein.SeamGrammar
