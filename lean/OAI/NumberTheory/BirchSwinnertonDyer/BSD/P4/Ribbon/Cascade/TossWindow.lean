module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.TossPeel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonMist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Calibre

/-!
# The three-axis window test

We reduce the lite return claim to an image-reflection test (`trial`)
in a window, modulo exponentially small errors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade

open _root_.CategoryTheory CategoryTheory Studio WX Log

variable {C : Context}

def footprint (W : WX C) := W.range

variable {W : WX C}

structure Scene (W : WX C) where
  light : W.b.Light
  root : W.I
  i : W.I
  j : W.I
  nodup : [root,i,j].Nodup
  X : W.α → Ribbon
  Y : W.α → Ribbon
  Z : W.α → Ribbon
  a : W.Cap
  b : W.Cap
  shot (k) : PairShot C (X k) (Y k) (Z k) (W.k k i) (W.k k j) (a k) (b k)
  kit : Kit C W.b.u (footprint W) X
  apex (k) : W.k k root = (X k).star.root
  precise (k) : W.support k = C.model.spread ((X k).axes C)
  full (k) : W.range k = (X k).axes C

namespace Scene

variable (S : Scene W)

lemma y : Kit C W.b.u (footprint W) S.Y :=
  S.kit.strays (fun k => (S.shot k).toDrop)
lemma z : Kit C W.b.u (footprint W) S.Z :=
  S.y.strays (fun k => (S.shot k).first)

abbrev px : W.Pose := ⟨S.root,[S.i,S.j],S.nodup⟩

abbrev py : W.Pose := ⟨S.root,[S.i],by
  have h := S.nodup
  simp at h
  simp [h.1.1]⟩
abbrev pz : W.Pose := ⟨S.root,[],by simp⟩

lemma laysX : S.px.Lays S.X :=
  ⟨⟨S.kit.toCtrl,.inl S.light,S.kit.axes⟩,S.apex,by
    intro k; rw [(S.shot k).leaves]; ext; simp [px,NodePose.mem_leaves,or_and_right,exists_or,eq_comm]⟩


lemma laysY : S.py.Lays S.Y :=
  ⟨⟨S.y.toCtrl,.inl S.light,S.y.axes⟩,
    fun k => (S.apex k).trans (S.shot k).add.root.symm,
    fun k => by rw [(S.shot k).only]; ext; simp [py,NodePose.mem_leaves,eq_comm]⟩

lemma laysZ : S.pz.Lays S.Z :=
  ⟨⟨S.z.toCtrl,.inl S.light,S.z.axes⟩,
    fun k => (S.laysY.root k).trans (S.shot k).first.add.root.symm,
    fun k => by rw [(S.shot k).empty]; ext; simp [pz,NodePose.mem_leaves,eq_comm]⟩

lemma add (k) : AddOn C (S.Z k) (S.Y k) := (S.shot k).first.add

lemma highA : S.laysY.wireBox.High S.a :=
  (S.laysY.records.high _).mpr (fun k => (S.shot k).start)

abbrev A := S.laysY.records.capturesE _ S.highA

lemma strictA : S.A.Strict := (S.laysY.strict S.light).strictE _ S.highA

lemma highA0 : S.laysZ.wireBox.High S.a :=
  (S.laysZ.records.high _).mpr (fun k => (S.add k).high (S.shot k).start)

abbrev A0 := S.laysZ.records.capturesE _ S.highA0

lemma strictA0 : S.A0.Strict := (S.laysZ.strict S.light).strictE _ S.highA0

lemma highB : S.laysY.wireBox.High S.b :=
  (S.laysY.records.high _).mpr (fun k => (S.shot k).stop)

abbrev B := S.laysY.records.capturesE _ S.highB

lemma strictB : S.B.Strict := (S.laysY.strict S.light).strictE _ S.highB

lemma highB0 : S.laysZ.wireBox.High S.b :=
  (S.laysZ.records.high _).mpr (fun k => (S.add k).high (S.shot k).stop)

abbrev B0 := S.laysZ.records.capturesE _ S.highB0

lemma strictB0 : S.B0.Strict := (S.laysZ.strict S.light).strictE _ S.highB0

include S in
lemma area (k) : W.support k = C.model.spread (footprint W k) := by
  rw [footprint,S.full,S.precise]

include S in
lemma offer {x y : W.Box} {X Y : W.α → Dress C} {c : x.Captures X} {d : y.Captures Y}
    (cx : c.Strict) (cy : d.Strict) {f : ∀ k, (X k).raw ⟶ (Y k).raw}
    (h : Cheap C W.b.u (footprint W) f) : ∃ g, c.Lifts d g f :=
  ⟨_, c.lifts_back d ⟨f,fun k => by rw [S.area]; exact h.over k,
    (VP.good_iff_goodMap S.light cx cy).mpr h.tame⟩⟩


/-- Echo. -/
@[instance_reducible]
def echo : Scene W.mistEcho where
  light := S.light.reindex W.mistStep.linLe.1
  root := S.root
  i := S.i
  j := S.j
  nodup := S.nodup
  X k := S.X (W.mistStep.r k)
  Y k := S.Y (W.mistStep.r k)
  Z k := S.Z (W.mistStep.r k)
  a := W.mistStep.ctrl S.a
  b := W.mistStep.ctrl S.b
  shot k := S.shot (W.mistStep.r k)
  kit := ⟨S.kit.toCtrl.reindex _ W.mistStep.linLe.2, fun k => S.kit.axes (W.mistStep.r k)⟩
  apex k := S.apex (W.mistStep.r k)
  precise k := S.precise (W.mistStep.r k)
  full k := S.full (W.mistStep.r k)


attribute [local irreducible] P2.Γ P2.Γmap

def trial : Prop :=
  ∃ e f g,
    S.A0.Lifts S.A e (fun k => (S.shot k).entry) ∧
    S.A.Lifts S.B f (fun k => (S.shot k).run) ∧
    S.B0.Lifts S.B g (fun k => (S.shot k).exit) ∧
    ∀ m : W.Mist,
      BSD.P4.Critical.Backward (m.change.map e) (m.change.map g) (m.change.map f)

private lemma split {g} (eg : S.B0.Lifts S.B g (fun k => (S.shot k).exit)) :
    IsSplitMono eg.hom := by
  obtain ⟨r,hr,w⟩ := S.y.split_act S.add (drop_sparse (pair_sparse S.shot)
    (fun k => (S.shot k).toDrop)) S.b.poleCtrl.smallPole (fun k => (S.shot k).stop)
  obtain ⟨_,e⟩ := S.offer S.strictB S.strictB0 hr
  exact ⟨⟨⟨e.hom,VP.Hom.ext w⟩⟩⟩


private lemma factor {A B U V : W.vp} (i : A ⟶ U) (j : B ⟶ V) (f : U ⟶ V)
    (e : ∀ k, ∃ g, (i.raw k) ≫ (f.raw k) = g ≫ (j.raw k))
    (s : IsSplitMono j) :
    ∃ g, i ≫ f = g ≫ j := by
  obtain ⟨⟨⟨r,h⟩⟩⟩ := s
  refine ⟨(i ≫ f) ≫ r, VP.Hom.ext (fun k => ?_)⟩
  have w : j.raw k ≫ r.raw k = 𝟙 _ := congrArg (fun t => VP.Hom.raw t k) h
  obtain ⟨g,hg⟩ := e k
  simp only [VP.Hom.raw_comp,hg]
  rw [Category.assoc g,w,Category.comp_id]

lemma pass [Nonempty W.α] (h : S.trial) (h' : S.echo.trial) :
    Recovered W.b.u S.shot := by
  obtain ⟨_,_,_,e,f,g,_⟩ := h
  obtain ⟨_,_,_,e',f',g',back⟩ := h'
  have y := S.laysY.matchWire_step W.mistStep S.echo.laysY
  have z := S.laysZ.matchWire_step W.mistStep S.echo.laysZ
  have i := Box.CapturesG.repeated_rel e.hom (z.boxE _) (y.boxE _) e'
  have j := Box.CapturesG.repeated_rel g.hom (z.boxE _) (y.boxE _) g'
  have r := Box.CapturesG.repeated_rel f.hom (y.boxE _) (y.boxE _) f'
  have s := S.split g
  obtain ⟨q,hq⟩ := factor e.hom g.hom f.hom (fun k => (S.shot k).forward) s
  obtain ⟨v,hv,w,hw⟩ := W.reflect_reclaims _ _ _ i j r (back _) s q hq
  refine ⟨v.raw, ⟨fun k => ?_,v.good.goodMap S.strictB S.strictA⟩, fun k => ⟨?_,w.raw k,?_⟩⟩
  · unfold Context.inBlock Studio.Stage
    rw [← S.precise]
    exact v.over k
  · exact congrArg (fun t => VP.Hom.raw t k) hv
  · exact congrArg (fun t => VP.Hom.raw t k) hw


end Scene

private def axes (x y z : ℝ) : Option Bool → ℝ
  | none => x
  | some false => y
  | some true => z

private def row {X Y Z : Ribbon} {i j : ℝ} {a b}
    (r : PairShot C X Y Z i j a b) : Option Bool ↪ ℝ :=
  ⟨axes X.star.root i j,by
    have h := r.ne
    have h' := r.first.ne
    rw [r.add.root] at h'
    have h'' := r.diff
    rintro (_|(_|_)) (_|(_|_)) <;> simp [axes] <;>
      first | assumption | exact Ne.symm (by assumption)⟩

private lemma row_range {X Y Z : Ribbon} {i j : ℝ} {a b}
    (r : PairShot C X Y Z i j a b) :
    Set.range (row r) = X.star.face := by
  ext t
  rw [← X.insert_leaves,r.leaves]
  simp [Set.mem_range,row,Option.exists,axes,eq_comm]


theorem lite_of_trials (h : ∀ (W : WX C) [Nonempty W.α] (S : Scene W), S.trial) :
    Lite C := by
  intro I u X Y Z i j a b x ax ma mb r
  cases isEmpty_or_nonempty I
  · exact ⟨_,.zero, fun k => isEmptyElim k⟩
  let β := Budget.basic u
  let : LinearOrder (Option Bool) := inferInstanceAs (LinearOrder (WithBot Bool))
  have full k := (row_range (r k)).trans (Set.Subset.antisymm ((X k).face_live _) (ax k))
  let V : WX C := {
    α := I
    I := Option Bool
    b := β
    B := fun k => C.model.block (row (r k))
    allows := fun k => C.model.allows_block (fun i =>
      (x.valid k).subset ((full k).subset ⟨i,rfl⟩)) }
  let S : Scene V := {
    light := Budget.light_basic _
    root := none
    i := some false
    j := some true
    nodup := by change ([none,some false,some true]).Nodup; simp
    X := X, Y := Y, Z := Z
    a := ⟨a,ma.mono β.v_lin⟩
    b := ⟨b,mb.mono β.v_lin⟩
    shot := r
    kit := ⟨x.mono β.v_lin,fun k => (full k).symm.subset⟩
    apex := fun k => rfl
    precise := fun k => congrArg C.model.spread (full k)
    full := full }
  have : Nonempty V.α := ‹Nonempty I›
  have : Nonempty V.mistEcho.α := inferInstanceAs (Nonempty (I × ℕ))
  obtain ⟨v,hv,e⟩ := S.pass (h _ _) (h _ _)
  exact ⟨v,hv.mono (Budget.light_basic _).u_poly,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade
