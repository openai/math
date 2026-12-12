import OAI.Geometry.Skein.SeparatingCut.RelativeFilling

/-!
Quotient the span of relative fillings by signed exchange, linearity, reparametrization, isotopy and
ball substitution. Gluing along the common boundary descends to these quotients.
-/

/-!
## Relative relations

We impose the ordinary skein relations on the slab rel end collars.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

/-- Exchange sign, in terms of integral h gradings. -/
def koszulSign (i j : ℤ) : ℂ := (-1) ^ (i * j)

variable {S : Ambient}

namespace Slot

def Reparam (s t : Slot S) : Prop := ∃ f : LinkEquiv s.link t.link,
  s.port.Reparametrization t.port f.map ∧
  t = ⟨t.port, t.link, s.deg, S.ballData.reparam f s.deg s.label⟩

lemma reparam_of_same (s : Slot S) (q : EmbeddedBall S.orientation) (h : s.port.SameGerm q) :
    s.Reparam { s with port := q } := by
  refine ⟨LinkEquiv.refl _, EmbeddedBall.Reparametrization.of_same h, ?_⟩
  change _ = mk q s.link s.deg ((S.ballData.reparam (LinkEquiv.refl s.link) _) s.label)
  rw [S.reparam_id]
  rfl

instance : Std.Refl (@Reparam S) := ⟨fun s => reparam_of_same s _ (.refl _)⟩

end Slot

structure Substitution (S : Ambient) where
  port : EmbeddedBall S.orientation
  output : FramedLink
  count : ℕ
  input : Fin count → FramedLink
  ball : BallDiagram input output
  deg : Fin count → Bidegree
  labels : S.ballData.Labels input deg

namespace Substitution
variable (P : Substitution S)

/-- Enclosing slot, with ball evaluation as label. -/
def parent : Slot S :=
  ⟨P.port, P.output, outputDegree P.deg (S.ballData.qShift P.ball),
    S.ballData.enclose P.ball P.deg P.labels⟩

def childPort (i : Fin P.count) : EmbeddedBall S.orientation :=
  (P.ball.ball i).place P.port.chart P.port.preserves_orientation
    (((P.ball.interior i).trans Metric.ball_subset_closedBall).trans P.port.disk_subset_source)

def child (i : Fin P.count) : Slot S :=
  ⟨P.childPort i, P.input i, P.deg i, P.labels i⟩

def children : List (Slot S) := List.ofFn P.child

lemma nests (i) : (P.child i).port.body ⊆ P.port.inside := by
  show (P.childPort i).body ⊆ _
  rw [childPort, EmbeddedBall.place_body]
  exact Set.image_mono (P.ball.interior i)

def insert : FramedSubmanifold AmbientSpace S.X 2 := P.ball.surface.pushforward P.port.chart

end Substitution

namespace RelativeFilling

variable {a b : Boundary S}

structure Reparam (F G : RelativeFilling a b) : Prop where
  slots : List.Forall₂ Slot.Reparam F.slots G.slots
  frame : EqOn F.frame G.frame (exterior a b F.slots)

structure LinearAt (c d : ℂ) (F G K : RelativeFilling a b) where
  l : List (Slot S)
  r : List (Slot S)
  port : EmbeddedBall S.orientation
  link : FramedLink
  deg : Bidegree
  x : S.ballData.Label link deg
  y : S.ballData.Label link deg
  first : F.slots = l ++ Slot.mk port link deg (c • x + d • y) :: r
  second : G.slots = l ++ Slot.mk port link deg x :: r
  third : K.slots = l ++ Slot.mk port link deg y :: r
  fg : EqOn F.frame G.frame (S.slab a.time b.time)
  fk : EqOn F.frame K.frame (S.slab a.time b.time)

structure SwapAt (F G : RelativeFilling a b) where
  l : List (Slot S)
  r : List (Slot S)
  s : Slot S
  t : Slot S
  first : F.slots = l ++ s :: t :: r
  second : G.slots = l ++ t :: s :: r
  fg : EqOn F.frame G.frame (S.slab a.time b.time)

structure PlugAt (F G : RelativeFilling a b) where
  l : List (Slot S)
  r : List (Slot S)
  P : Substitution S
  first : F.slots = l ++ P.parent :: r
  second : G.slots = l ++ (P.children ++ r)
  unchange : EqOn F.frame G.frame (S.slab a.time b.time \ P.port.inside)
  within : EqOn P.insert.frame G.frame P.port.inside

def SwapAt.sign {F G : RelativeFilling a b} (h : SwapAt F G) := koszulSign h.s.h h.t.h

/-- Respect the laws defining relative skeins. -/
structure Respects {A : Type*} [AddCommGroup A] [Module ℂ A] (f : RelativeFilling a b → A) :
    Prop where
  linear {c d F G K} (h : LinearAt c d F G K) : f F = c • f G + d • f K
  swap {F G} (h : SwapAt F G) : f F = h.sign • f G
  reparam {F G} (h : Reparam F G) : f F = f G
  move (F : RelativeFilling a b) (m : PositiveDiffeomorph S) (h : m.IsotopicIn (S.gap a.time b.time)) :
    f F = f (F.push m h.within)
  plug {F G} (h : PlugAt F G) : f F = f G

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

abbrev Words (a b : Boundary S) := RelativeFilling a b →₀ ℂ

def word (F : RelativeFilling a b) : Words a b := Finsupp.single F 1

/-- To define the quotient, impose the above as relations. -/
inductive Law (a b : Boundary S) : Words a b → Prop where
  | linear {c d F G K} (h : LinearAt c d F G K) :
    Law a b (word F - (c • word G + d • word K))
  | swap {F G} (h : SwapAt F G) : Law a b (word F - h.sign • word G)
  | reparam {F G} (h : Reparam F G) : Law a b (word F - word G)
  | move (F : RelativeFilling a b) (m : PositiveDiffeomorph S) (h : m.IsotopicIn (S.gap a.time b.time)) :
    Law a b (word F - word (F.push m h.within))
  | plug {F G} (h : PlugAt F G) : Law a b (word F - word G)

def relations (a b : Boundary S) : Submodule ℂ (Words a b) :=
  Submodule.span ℂ {w | Law a b w}

end RelativeFilling
open RelativeFilling

/-- Ordinary relative module of slab fillings. -/
abbrev RelativeModule (a b : Boundary S) := Words a b ⧸ RelativeFilling.relations a b

namespace RelativeFilling
variable {a b : Boundary S}

/-- Relative class of an ordinary representative. -/
def cls (F : RelativeFilling a b) : RelativeModule a b := (RelativeFilling.relations a b).mkQ F.word

private lemma imposed {w : Words a b} (h : Law a b w) : (RelativeFilling.relations a b).mkQ w = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span h)

lemma respects (a b : Boundary S) : Respects (fun F : RelativeFilling a b => F.cls) where
  linear h := sub_eq_zero.mp (by simpa [cls] using imposed (.linear h))
  swap h := sub_eq_zero.mp (by simpa [cls] using imposed (.swap h))
  reparam h := sub_eq_zero.mp (by simpa [cls] using imposed (.reparam h))
  move F m h := sub_eq_zero.mp (by simpa [cls] using imposed (.move F m h))
  plug h := sub_eq_zero.mp (by simpa [cls] using imposed (.plug h))

end RelativeFilling

namespace RelativeModule

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {a b : Boundary S}

def total (f : RelativeFilling a b → A) : Words a b →ₗ[ℂ] A :=
  Finsupp.linearCombination ℂ f

@[simp] lemma total_word (f : RelativeFilling a b → A) (F : RelativeFilling a b) :
    total f F.word = f F := by simp [total, word]

def lift {f : RelativeFilling a b → A} (h : Respects f) : RelativeModule a b →ₗ[ℂ] A :=
  (RelativeFilling.relations a b).liftQ (total f) (Submodule.span_le.mpr <| by
    intro w hw
    change total f w = 0
    cases hw with
    | linear e => simp [h.linear e]
    | swap e => simp [h.swap e]
    | reparam e => simp [h.reparam e]
    | move F m e => simp only [map_sub, total_word]; exact sub_eq_zero.mpr (h.move F m e)
    | plug e => simp [h.plug e])

@[simp] lemma lift_cls {f : RelativeFilling a b → A} (h : Respects f) (F : RelativeFilling a b) :
    lift h F.cls = f F := total_word f F

lemma linear_ext {f g : RelativeModule a b →ₗ[ℂ] A}
    (e : ∀ F : RelativeFilling a b, f F.cls = g F.cls) : f = g := by
  let π := (RelativeFilling.relations a b).mkQ
  have h : f.comp π = g.comp π := Finsupp.lhom_ext' fun F =>
    LinearMap.ext_ring (h := e F)
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
  exact DFunLike.congr_fun h _

@[elab_as_elim]
lemma induction {p : RelativeModule a b → Prop} (x : RelativeModule a b) (z : p 0)
    (add : ∀ y w, p y → p w → p (y+w))
    (smul : ∀ (c : ℂ) y, p y → p (c • y))
    (gen : ∀ F : RelativeFilling a b, p F.cls) :
    p x := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g pf pg => rw [map_add]; exact add _ _ pf pg
  | single F c =>
    rw [show Finsupp.single F c = c • F.word by simp [word], map_smul]
    exact smul _ _ (gen F)

variable {c d : Boundary S}
  (f : RelativeFilling a b → RelativeFilling c d → A)
  (l : ∀ G, Respects (fun F => f F G))
  (r : ∀ F, Respects (f F))

include l in
private lemma respects_lift (r : ∀ F, Respects (f F)) :
    Respects (fun F => lift (r F)) where
  linear h := linear_ext fun G => by simpa using (l G).linear h
  swap h := linear_ext fun G => by simpa using (l G).swap h
  reparam h := linear_ext fun G => by simpa using (l G).reparam h
  move F m h := linear_ext fun G => by simpa using (l G).move F m h
  plug h := linear_ext fun G => by simpa using (l G).plug h

/-- Bilinear map out of two (different) relative modules. -/
def lift₂ : RelativeModule a b →ₗ[ℂ] RelativeModule c d →ₗ[ℂ] A :=
  lift (respects_lift f l r)

@[simp] lemma lift₂_cls (F : RelativeFilling a b) (G : RelativeFilling c d) :
    lift₂ f l r F.cls G.cls = f F G := by simp [lift₂]

end RelativeModule

namespace RelativeFilling

variable {a b : Boundary S}

lemma cls_linear {c d} {F G K : RelativeFilling a b} (h : LinearAt c d F G K) :
    F.cls = c • G.cls + d • K.cls :=
  (respects a b).linear h

lemma cls_swap {F G : RelativeFilling a b} (h : SwapAt F G) :
    F.cls = h.sign • G.cls :=
  (respects a b).swap h

lemma cls_reparam {F G : RelativeFilling a b} (h : Reparam F G) :
    F.cls = G.cls :=
  (respects a b).reparam h

lemma cls_move (F : RelativeFilling a b) (m : PositiveDiffeomorph S)
    (h : m.IsotopicIn (S.gap a.time b.time)) :
    F.cls = (F.push m h.within).cls :=
  (respects a b).move F m h

lemma cls_plug {F G : RelativeFilling a b} (h : PlugAt F G) :
    F.cls = G.cls :=
  (respects a b).plug h

/-- In particular it suffices to compare sheet frames **on the slab**. -/
lemma Reparam.of_agree {F G : RelativeFilling a b} (slots : F.slots = G.slots)
    (frame : EqOn F.frame G.frame (S.slab a.time b.time)) : F.Reparam G where
  slots := slots ▸ List.forall₂_refl _
  frame _ h := frame h.1

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Gluing two relative representatives -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace RelativeFilling

variable {S : Ambient} {a b c d : Boundary S}
variable (F : RelativeFilling b c) (G : RelativeFilling a b)

/-! ## Geometry of juxtaposition -/

def gluedFrame (x : S.X) : AmbientSpace →L[ℝ] Euclidean 2 :=
  if S.height x < b.time then G.frame x else F.frame x

variable {x : S.X}

lemma join_germ (h : S.height x = b.time) : F.frame =ᶠ[𝓝 x] G.frame :=
  (F.valid.floor x h).trans (G.valid.ceiling x h).symm

lemma gluedFrame_right (h : S.height x ≤ b.time) :
    gluedFrame F G =ᶠ[𝓝 x] G.frame := by
  rcases h.lt_or_eq with h | h
  · filter_upwards [S.height_cont.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_left hy
  · filter_upwards [join_germ F G h] with y hy
    simp [gluedFrame, hy]

lemma gluedFrame_left (h : b.time ≤ S.height x) :
    gluedFrame F G =ᶠ[𝓝 x] F.frame := by
  rcases h.lt_or_eq with h | h
  · filter_upwards [S.height_cont.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact ite_eq_right hy.not_gt
  exact (F.gluedFrame_right G h.ge).trans (F.join_germ G h.symm).symm

def gluedSheet : FramedSubmanifold AmbientSpace S.X 2 :=
  FramedSubmanifold.ofLocalFrames (gluedFrame F G) fun y _ => by
    rcases le_total b.time (S.height y) with h | h
    · exact ⟨_, gluedFrame_left F G h⟩
    exact ⟨_, gluedFrame_right F G h⟩

lemma glue_exterior :
    exterior a c (F.slots ++ G.slots) =
      exterior b c F.slots ∪ exterior a b G.slots := by
  unfold exterior
  rw [holes_append, ← S.slab_union G.valid.lt.le F.valid.lt.le]
  ext y; constructor
  · rintro ⟨u | u, h⟩
    · exact Or.inr ⟨u, fun k => h (Or.inr k)⟩
    exact Or.inl ⟨u, fun k => h (Or.inl k)⟩
  rintro (⟨u,h⟩ | ⟨u,h⟩)
  · exact ⟨Or.inr u, fun k => (G.valid.holes_subset_gap (k.resolve_left h)).2.not_ge u.1⟩
  · exact ⟨Or.inl u, fun k => (F.valid.holes_subset_gap (k.resolve_right h)).1.not_ge u.2⟩

lemma gluedExterior :
    exteriorSupport a c (F.slots ++ G.slots) (F.gluedSheet G) =
      exteriorSupport b c F.slots F.sheet ∪ exteriorSupport a b G.slots G.sheet := by
  ext y
  simp only [exteriorSupport, glue_exterior, mem_inter_iff, mem_union, ← FramedSubmanifold.frame_ne]
  rw [and_or_left]
  refine or_congr (and_congr_left_iff.mpr ?_) (and_congr_left_iff.mpr ?_)
  · intro h
    rw [show (F.gluedSheet G).frame y = F.sheet.frame y from
      (F.gluedFrame_left G h.1.1).self_of_nhds]
  · intro h
    rw [show (F.gluedSheet G).frame y = G.sheet.frame y from
      (F.gluedFrame_right G h.1.2).self_of_nhds]

/-- Composition on representatives. Traversal is G then F. -/
def glue : RelativeFilling a c where
  slots := F.slots ++ G.slots
  sheet := F.gluedSheet G
  valid := {
    lt := G.valid.lt.trans F.valid.lt
    floor := fun x e =>
      (F.gluedFrame_right G (e.le.trans G.valid.lt.le)).trans (G.valid.floor x e)
    ceiling := fun x e =>
      (F.gluedFrame_left G (F.valid.lt.le.trans e.ge)).trans (F.valid.ceiling x e)
    apart := List.pairwise_append.mpr ⟨F.valid.apart, G.valid.apart, fun s hs t ht =>
      Set.disjoint_left.mpr fun _ h h' =>
        (F.valid.fits s hs h).1.not_gt (G.valid.fits t ht h').2⟩
    fits := fun s h x hx => by
      rcases List.mem_append.mp h with hs | hs
      · exact S.gap_mono G.valid.lt.le le_rfl (F.valid.fits s hs hx)
      exact S.gap_mono le_rfl F.valid.lt.le (G.valid.fits s hs hx)
    matchSlots := fun s h => by
      rcases List.mem_append.mp h with hs | hs
      · exact (F.valid.matchSlots s hs).congr fun x hx =>
          (F.gluedFrame_left G (F.valid.fits s hs hx).1.le).symm
      exact (G.valid.matchSlots s hs).congr fun x hx =>
        (F.gluedFrame_right G (G.valid.fits s hs hx).2.le).symm
    bounded := gluedExterior F G ▸ F.valid.bounded.union G.valid.bounded }

@[simp] lemma glue_slots : (F.glue G).slots = F.slots ++ G.slots := rfl

lemma glue_left (h : b.time ≤ S.height x) :
    (F.glue G).frame x = F.frame x := (gluedFrame_left F G h).self_of_nhds

lemma glue_right (h : S.height x ≤ b.time) :
    (F.glue G).frame x = G.frame x := (gluedFrame_right F G h).self_of_nhds

lemma collared_seam : b.Collared (F.glue G).sheet := fun y e =>
  (gluedFrame_left F G e.ge).trans (F.valid.floor y e)

theorem glue_assoc (E : RelativeFilling c d) (F : RelativeFilling b c) (G : RelativeFilling a b) :
    (E.glue F).glue G = E.glue (F.glue G) := by
  refine RelativeFilling.ext (by simp) (FramedSubmanifold.ext_frame _ _ ?_)
  funext x
  change ((E.glue F).glue G).frame x = (E.glue (F.glue G)).frame x
  rcases le_total c.time (S.height x) with h | h
  · rw [glue_left _ _ (F.valid.lt.le.trans h), glue_left _ _ h, glue_left _ _ h]
  rw [glue_right E _ h]
  rcases le_total b.time (S.height x) with l | l
  · rw [glue_left _ _ l, glue_right _ _ h, glue_left _ _ l]
  rw [glue_right _ _ l, glue_right _ _ l]

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-!
## Ordinary composition on relative modules

Prove that `glue` respects the ordinary relations in each variable.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace RelativeFilling

variable {S : Ambient} {a b c d : Boundary S} {F E D : RelativeFilling b c}
  {G I J : RelativeFilling a b}
  {s t : ℂ}

section

private lemma transfer (fg : EqOn F.frame E.frame (S.slab b.time c.time))
    (e : EqOn G.frame I.frame (S.slab a.time b.time)) :
    EqOn (F.glue G).frame (E.glue I).frame (S.slab a.time c.time) := by
  rw [← S.slab_union G.valid.lt.le F.valid.lt.le]
  rintro x (hx|hx)
  · rw [glue_right _ _ hx.2, e hx, glue_right _ _ hx.2]
  rw [glue_left _ _ hx.1, fg hx, glue_left _ _ hx.1]

def LinearAt.glue_right (h : LinearAt s t F E D) (G : RelativeFilling a b) :
    LinearAt s t (F.glue G) (E.glue G) (D.glue G) where
  l := h.l
  r := h.r ++ G.slots
  port := h.port
  link := h.link
  deg := h.deg
  x := h.x
  y := h.y
  first := by simp [h.first]
  second := by simp [h.second]
  third := by simp [h.third]
  fg := transfer h.fg (fun _ _ => rfl)
  fk := transfer h.fk (fun _ _ => rfl)

def LinearAt.glue_left (h : LinearAt s t G I J) (F : RelativeFilling b c) :
    LinearAt s t (F.glue G) (F.glue I) (F.glue J) where
  l := F.slots ++ h.l
  r := h.r
  port := h.port
  link := h.link
  deg := h.deg
  x := h.x
  y := h.y
  first := by simp [h.first]
  second := by simp [h.second]
  third := by simp [h.third]
  fg := transfer (fun _ _ => rfl) h.fg
  fk := transfer (fun _ _ => rfl) h.fk

def SwapAt.glue_right (h : SwapAt F E) (G : RelativeFilling a b) :
    SwapAt (F.glue G) (E.glue G) where
  l := h.l
  r := h.r ++ G.slots
  s := h.s
  t := h.t
  first := by simp [h.first]
  second := by simp [h.second]
  fg := transfer h.fg (fun _ _ => rfl)

def SwapAt.glue_left (h : SwapAt G I) (F : RelativeFilling b c) :
    SwapAt (F.glue G) (F.glue I) where
  l := F.slots ++ h.l
  r := h.r
  s := h.s
  t := h.t
  first := by simp [h.first]
  second := by simp [h.second]
  fg := transfer (fun _ _ => rfl) h.fg

instance : Std.Refl (@Reparam S a b) := ⟨fun _ => .of_agree rfl (fun _ _ => rfl)⟩

lemma Reparam.glue (h : Reparam F E) (e : Reparam G I) : Reparam (F.glue G) (E.glue I) where
  slots := List.rel_append h.slots e.slots
  frame := by
    rw [F.glue_slots, glue_exterior F G]
    rintro x (hx|hx)
    · rw [glue_left _ _ hx.1.1, h.frame hx, glue_left _ _ hx.1.1]
    rw [glue_right _ _ hx.1.2, e.frame hx, glue_right _ _ hx.1.2]

lemma PlugAt.gap {F E : RelativeFilling a b} (h : PlugAt F E) :
    h.P.port.body ⊆ S.gap a.time b.time := F.valid.fits h.P.parent (by simp [h.first])

def PlugAt.glue_right (h : PlugAt F E) (G : RelativeFilling a b) :
    PlugAt (F.glue G) (E.glue G) where
  l := h.l
  r := h.r ++ G.slots
  P := h.P
  first := by simp [h.first]
  second := by simp [h.second]
  unchange := by
    rw [← S.slab_union G.valid.lt.le F.valid.lt.le]
    rintro x ⟨hx|hx, hn⟩
    · rw [RelativeFilling.glue_right _ _ hx.2, RelativeFilling.glue_right _ _ hx.2]
    rw [glue_left _ _ hx.1, h.unchange (show _ by exact ⟨hx, hn⟩), glue_left _ _ hx.1]
  within := fun _ hx =>
    (h.within hx).trans ((E.glue_left G (h.gap (h.P.port.inside_sub hx)).1.le).symm)

def PlugAt.glue_left (h : PlugAt G I) (F : RelativeFilling b c) :
    PlugAt (F.glue G) (F.glue I) where
  l := F.slots ++ h.l
  r := h.r
  P := h.P
  first := by simp [h.first]
  second := by simp [h.second]
  unchange := by
    rw [← S.slab_union G.valid.lt.le F.valid.lt.le]
    rintro x ⟨hx|hx, hn⟩
    · rw [RelativeFilling.glue_right _ _ hx.2, h.unchange (show _ by exact ⟨hx, hn⟩),
          RelativeFilling.glue_right _ _ hx.2]
    rw [RelativeFilling.glue_left _ _ hx.1, RelativeFilling.glue_left _ _ hx.1]
  within := fun _ hx =>
    (h.within hx).trans ((F.glue_right I (h.gap (h.P.port.inside_sub hx)).2.le).symm)

end

section
variable (F : RelativeFilling b c) (G : RelativeFilling a b) (m : PositiveDiffeomorph S)

lemma reparam_fixed_slots {a b : Boundary S} (F : RelativeFilling a b) {A} (h : m.SupportedIn A)
    (d : Disjoint (S.gap a.time b.time) A) :
    List.Forall₂ Slot.Reparam F.slots (F.slots.map (Slot.push m)) :=
  List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun _ hs =>
    Slot.reparam_of_same _ _ (pushPort_same m h (d.mono_left (F.valid.fits _ hs)))

lemma pushLeft_reparam (h : m.SupportedIn (S.gap b.time c.time))
    (w : m.SupportedIn (S.gap a.time c.time)) :
    Reparam ((F.push m h).glue G) ((F.glue G).push m w) where
  slots := by
    simp only [glue_slots, push_slots, List.map_append]
    exact List.rel_append (List.forall₂_refl _)
      (reparam_fixed_slots m G h
        (Set.disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy.1))
  frame x _ := by
    rcases le_total (S.height x) b.time with l|l
    · have fixed := (h.fixed (x := x) (fun hx => l.not_gt hx.1) (F.glue G).sheet).self_of_nhds
      change ((F.glue G).push m w).frame x = (F.glue G).frame x at fixed
      rw [fixed, glue_right _ _ l, glue_right _ _ l]

    have l' : b.time ≤ S.height (m.f.symm x) :=
      h.symm.mapsTo (B := {y | b.time ≤ S.height y}) (fun _ hu => hu.1.le)
        (show x ∈ _ by exact l)
    rw [glue_left _ _ l, push_frame, push_frame, glue_left _ _ l']

lemma pushRight_reparam (h : m.SupportedIn (S.gap a.time b.time))
    (w : m.SupportedIn (S.gap a.time c.time)) :
    Reparam (F.glue (G.push m h)) ((F.glue G).push m w) where
  slots := by
    simp only [glue_slots, push_slots, List.map_append]
    exact List.rel_append
      (reparam_fixed_slots m F h
        (Set.disjoint_left.mpr fun _ hx hy => hx.1.not_gt hy.2))
      (List.forall₂_refl _)
  frame x _ := by
    rcases le_total b.time (S.height x) with l|l
    · have fixed := (h.fixed (x := x) (fun hx => l.not_gt hx.2) (F.glue G).sheet).self_of_nhds
      change ((F.glue G).push m w).frame x = (F.glue G).frame x at fixed
      rw [fixed, glue_left _ _ l, glue_left _ _ l]
    have l' : S.height (m.f.symm x) ≤ b.time :=
      h.symm.mapsTo (B := {y | S.height y ≤ b.time}) (fun _ hu => hu.2.le)
        (show x ∈ _ by exact l)
    rw [glue_right _ _ l, push_frame, push_frame, glue_right _ _ l']

end

lemma glue_respects_left (G : RelativeFilling a b) (c : Boundary S) :
    Respects (fun F : RelativeFilling b c => (F.glue G).cls) where
  linear h := cls_linear (h.glue_right G)
  swap h := cls_swap (h.glue_right G)
  reparam h := cls_reparam (h.glue (_root_.refl G))
  move F m h := by
    have hg := h.mono (S.gap_mono G.valid.lt.le le_rfl)
    exact (cls_move (F.glue G) m hg).trans (cls_reparam
        (F.pushLeft_reparam G m h.within hg.within)).symm
  plug h := cls_plug (h.glue_right G)

lemma glue_respects_right (F : RelativeFilling b c) (a : Boundary S) :
    Respects (fun G : RelativeFilling a b => (F.glue G).cls) where
  linear h := cls_linear (h.glue_left F)
  swap h := cls_swap (h.glue_left F)
  reparam h := cls_reparam ((_root_.refl F : Reparam F F).glue h)
  move G m h := by
    have hg := h.mono (S.gap_mono le_rfl F.valid.lt.le)
    exact (cls_move (F.glue G) m hg).trans (cls_reparam
        (F.pushRight_reparam G m h.within hg.within)).symm
  plug h := cls_plug (h.glue_left F)

end RelativeFilling

variable {S : Ambient} {a b c d : Boundary S}

open RelativeFilling

/-- Ordinary gluing on relative modules. -/
def glueRelative : RelativeModule b c →ₗ[ℂ] RelativeModule a b →ₗ[ℂ] RelativeModule a c :=
  RelativeModule.lift₂ (fun F G => (F.glue G).cls)
    (fun G => glue_respects_left G c)
    (fun F => glue_respects_right F a)

@[simp] lemma glueRelative_class (F : RelativeFilling b c) (G : RelativeFilling a b) :
    glueRelative F.cls G.cls = (F.glue G).cls := RelativeModule.lift₂_cls ..

lemma glueRelative_assoc (z : RelativeModule c d) (y : RelativeModule b c)
    (x : RelativeModule a b) :
    glueRelative (glueRelative z y) x = glueRelative z (glueRelative y x) := by
  induction z using RelativeModule.induction with
  | z => simp
  | add _ _ h e => simp [h, e]
  | smul _ _ h => simp [h]
  | gen =>
    induction y using RelativeModule.induction with
    | z => simp
    | add _ _ h e => simp [h, e]
    | smul _ _ h => simp [h]
    | gen =>
      induction x using RelativeModule.induction with
      | z => simp
      | add _ _ h e => simp [h, e, -glueRelative_class]
      | smul _ _ h => simp [h, -glueRelative_class]
      | gen => simp [glue_assoc]

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Transporting the laws to moved fillings -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

variable (m : PositiveDiffeomorph S)

lemma Slot.Reparam.push {s t : Slot S}
    (h : s.Reparam t) : (s.push m).Reparam (t.push m) := by
  obtain ⟨φ, g, e⟩ := h
  refine ⟨φ, g.place _ m.positive (fun _ _ => trivial) (fun _ _ => trivial), ?_⟩
  exact congrArg (Slot.push m) e

lemma Substitution.insert_push (P : Substitution S) :
    Substitution.insert {P with port := pushPort m P.port} =
      P.insert.pushforward m.chart :=
  (P.ball.surface.pushforward_pushforward _ _).symm

lemma Substitution.children_push (P : Substitution S) :
    P.children.map (Slot.push m) = Substitution.children {P with port := pushPort m P.port} := by
  have e (i : Fin P.count) : pushPort m (P.childPort i) =
      Substitution.childPort {P with port := pushPort m P.port} i := by
    apply port_chart_ext
    refine PartialEquiv.ext (fun _ => rfl) (fun _ => rfl) ?_
    change ((P.ball.ball i).chart.trans P.port.chart |>.trans m.chart).source =
      ((P.ball.ball i).chart.trans (P.port.chart.trans m.chart)).source
    simp [PositiveDiffeomorph.chart]
  unfold children
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => by simp [comp_apply, child, Slot.push, e])

namespace RelativeFilling
variable {a b : Boundary S} {c d : ℂ} (t : m.SupportedIn (S.gap a.time b.time))
  {F G K : RelativeFilling a b}

private lemma frames {D E : Set S.X} (h : MapsTo m.f.symm D E)
    (e : EqOn F.frame G.frame E) :
    EqOn (F.push m t).frame (G.push m t).frame D := by
  intro x g; rw [push_frame, push_frame, e (h g)]

private lemma onSlab (e : EqOn F.frame G.frame (S.slab a.time b.time)) :
    EqOn (F.push m t).frame (G.push m t).frame (S.slab a.time b.time) :=
  frames m t (t.symm.mapsTo S.gap_subset_slab) e

lemma Reparam.push (h : Reparam F G) : Reparam (F.push m t) (G.push m t) where
  slots := List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (h.slots.imp (fun _ _ g => Slot.Reparam.push m g)))
  frame := frames m t (fun x g => by
    have e := push_exterior_mem m F.slots t (m.f.symm x)
    exact e.mp ((m.f.apply_symm_apply x).symm ▸ g)) h.frame

def LinearAt.push (h : LinearAt c d F G K) :
    LinearAt c d (F.push m t) (G.push m t) (K.push m t) where
  l := h.l.map (Slot.push m)
  r := h.r.map (Slot.push m)
  port := pushPort m h.port
  link := h.link
  deg := h.deg
  x := h.x
  y := h.y
  first := by simp [h.first,Slot.push]
  second := by simp [h.second,Slot.push]
  third := by simp [h.third,Slot.push]
  fg := onSlab m t h.fg
  fk := onSlab m t h.fk

def SwapAt.push (h : SwapAt F G) : SwapAt (F.push m t) (G.push m t) where
  l := h.l.map (Slot.push m)
  r := h.r.map (Slot.push m)
  s := h.s.push m
  t := h.t.push m
  first := by simp [h.first]
  second := by simp [h.second]
  fg := onSlab m t h.fg

def PlugAt.push (h : PlugAt F G) :
    PlugAt (F.push m t) (G.push m t) where
  l := h.l.map (Slot.push m)
  r := h.r.map (Slot.push m)
  P := {h.P with port := pushPort m h.P.port}
  first := by simp [h.first, Slot.push, Substitution.parent]
  second := by simp [h.second, Substitution.children_push]
  unchange := frames m t (by
    simp only [pushPort_inside]
    exact fun _ g => ⟨t.symm.mapsTo S.gap_subset_slab g.1,
      fun e => g.2 ⟨_, e, m.f.apply_symm_apply _⟩⟩)
    h.unchange
  within := by
    simp only [pushPort_inside]
    rintro _ ⟨x, g, rfl⟩
    rw [Substitution.insert_push, FramedSubmanifold.pushforward_frame _ _ (by trivial), push_frame,
      show m.chart.symm (m.f x) = x from m.f.symm_apply_apply x,
      m.f.symm_apply_apply, h.within g]

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut
