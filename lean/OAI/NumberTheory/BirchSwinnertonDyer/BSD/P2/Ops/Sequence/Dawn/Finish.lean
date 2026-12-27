module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Session
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PanelBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence.Dawn

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat Curtain
attribute [local instance 2000] Preorder.smallCategory
set_option backward.isDefEq.respectTransparency false

/-! One Session. -/

variable {C : Type} [SmallCategory C] [Abelian C] [Length C] [MonoidalCategory C] [Linear ℚ C]
variable {V : C} (p : Sampling V) (s : Session (ofSampling p))

def stock : Palette (s.F.obj V) where
  ops := {f | ∃ A g, f = s.code A g}
  together := by
    rintro _ ⟨A,u,rfl⟩ _ ⟨B,v,rfl⟩
    exact s.comm A B u v

def Role (a : Subobject V) (f : End (s.F.obj V)) : Prop :=
  ∀ B X, p.Ok a B X → (B.fmap s.F).push f ≤ X.fmap s.F

/-- A finite request supplied to Curtain gives commuting witnesses. -/
lemma has {J : Type} {e : Eqs J} {k : J} {u : Finset J} {a : J → Subobject V}
    (h : Asked e k u a) :
    (stock p s).Gives (e.within u) k u (fun j => Role p s (a j)) := by
  obtain ⟨W,g,hg,he,hk⟩ := h
  refine ⟨fun j => s.code W (g j), ?_, s.unit _ _ (eligible_fully p hk), ?_⟩
  · intro x y h
    rw [← map_sum, ← map_sum, he x y h]
  · intro j hj
    exact ⟨⟨W,g j,rfl⟩, fun _ _ h => s.shift _ _ (passes_ok p h (hg j hj))⟩

variable {K : Type} [Fintype K] {P : K → Pencil} {u : Factorial}
variable (L : TilePackage.{0} u P) (I : Type) [Fintype I]

/-! Rank limit over master rectangles and an extra ℕ index. -/

abbrev Stage (K : Type) := ℕ × Rectangle K

def top (K : Type) : Ultrafilter (Stage K) := Ultrafilter.of atTop

omit [Fintype K] in
lemma top_le : (top K : Filter (Stage K)) ≤ atTop := Ultrafilter.of_le _

omit [Fintype K] in
instance : CountablyIncomplete (top K) :=
  ⟨_, tendsto_fst.mono_left (top_le.trans (by rw [prod_atTop_atTop_eq]))⟩

def page (i : Stage K) : Rectangle K := (Rectangle.exists_master i.2).choose

lemma master (i : Stage K) : (page i).Master := (Rectangle.exists_master i.2).choose_spec.2

lemma late (r : Rectangle K) : ∀ᶠ i in top K, r ≤ page i :=
  ((eventually_ge_atTop (0,r)).filter_mono top_le).mono fun i h =>
    h.2.trans (Rectangle.exists_master i.2).choose_spec.1

abbrev Vary (i : Stage K) := Bundle L I (page i)

variable {L I}

section

variable (book : ∀ i, Sampling (Vary L I i))

def session (i) := (Curtain.open_session (ofSampling (book i))).some

abbrev col (i) := (session book i).F

abbrev U : Ultra (fun i => (session book i).D) := Ultra.std _ (top K)

lemma atlas : Nonempty (Atlas (U book).Raw) :=
  Atlas.firstUltra _ (fun i => (session book i).gaussian L.gaussian) _

abbrev X : (U book).Raw := ⟨fun i => (col book i).obj (Vary L I i)⟩

open scoped Classical

def edge (r : Rectangle K) (i) :
    (col book i).obj (Bundle L I r) ⟶ (X book).rep i :=
  if h : r ≤ page i then (col book i).map (link L I h) else 0

def reel : Reel L I (X book) where
  F := (U book).rawInto (col book)
  length Y := tendsto_nhds_unique_of_eventuallyEq ((U book).tendsto_raw _) tendsto_const_nhds
    (.of_forall fun i => congrArg ENNReal.ofReal ((session book i).lenPres Y))
  mount r := (U book).rawArrow _ _ (edge book r)
  mono r := (U book).mono_rawArrow _ _ ((late r).mono fun i h => by
    rw [edge, _root_.dite_eq_left h]; infer_instance)
  compat {r R} h := by
    rw [Ultra.rawInto_map, Ultra.rawArrow_comp_rawArrow]
    refine (U book).rawArrow_congr _ _ ((late R).mono fun i h' => ?_)
    rw [edge, edge, _root_.dite_eq_left h', _root_.dite_eq_left (h.trans h'), ← Functor.map_comp]
    unfold link
    rw [← tensorPi.map_comp]
    simp only [Sheet.incl_trans]

abbrev cell (A : I → L.T.W.Patch) (i) := (tensorAt L I A (page i)).fmap (col book i)

lemma image_eq (A) :
    (reel book).image A = (U book).rawCut (X book) (cell book A) := by
  obtain ⟨r,hr⟩ := (holds L I A).exists
  rw [Reel.image_eq _ hr, Reel.view]
  simp only [reel, Ultra.fmap_rawInto, ← Ultra.rawCut_push]
  refine (U book).rawCut_congr _ ((late r).mono fun i h => ?_)
  rw [edge, _root_.dite_eq_left h, ← Subobject.fmap_push, tensorAt_push hr]

def palette : Palette (X book) :=
  Palette.roll (U book) (X book) fun i => stock (book i) (session book i)

variable {G H : Type} [Add G] [Add H]

/-- For a system of pieces with appropriate multiplication rules,
get commuting witnesses for all finite requests on their image. -/
lemma plays (ok : G → Prop) (A : G → H → I → L.T.W.Patch)
    (hm : ∀ a c, ok a → ok c → ∀ t d, ∀ᶠ i in top K, (book i).Ok
      (tensorAt L I (A a t) (page i)) (tensorAt L I (A c d) (page i))
      (tensorAt L I (A (a+c) (t+d)) (page i))) :
    (palette book).Plays (fun a t => (reel book).image (A a t)) ok := by
  intro J e k u hk a t ha h
  simp_rw [image_eq] at h
  let T j i := tensorAt L I (A (a j) (t j)) (page i)
  have ask := Test.requests (U book) (col book) T hk h
  refine (Palette.carry (U book) (X book) (fun i => stock (book i) (session book i))
    (fun _ => e.within u) (fun _ => (u : Set J))
    (fun i j => Role (book i) (session book i) (T j i))
    (ask.mono fun i hi => has _ _ hi) (fun _ _ he => .of_forall fun _ => he)
    (fun _ hj => .of_forall fun _ => hj)).weaken ?_
  intro j hj _ hf c hc d
  simp only [image_eq]
  exact hf _ _ ((hm _ _ (ha j hj) hc (t j) d).mono fun _ hi _ hg => hg _ _ hi)

end

lemma tends : Tendsto (page (K := K)) (top K) atTop := tendsto_atTop.2 late

/-! Laws from seed pieces, in any reel. -/

variable (r : Seed L)

def bits (a : I → Bar K) (t : I → Twist P) := fun i => r.piece (a i) (t i)

variable {D : Type} [SmallCategory D] [Abelian D] [LengthInf D]
variable {Y : D} (e : Reel L I Y)

lemma scene : Scene wideVol id (fun a t => e.image (bits r a t)) early where
  vol ha t := by simp only [Reel.image_esize, bits, r.vol (ha _), wideVol]
  mono _ hc h _ := e.image_mono fun i => r.mono (hc i) (h i) _
  meet ha hc := by
    rw [← e.image_inf]
    exact congrArg _ (funext fun i => r.meet_zero (ha i) (hc i))
  cue h i _ ha t := by
    refine e.image_cover _ _ i ?_ ?_
    · simp only [bits,Pi.add_apply,solo_same,id_eq]
      exact r.cue h (ha i) (t i)
    · intro _ _ hk
      simp [bits,hk]

variable (z : Ribbon)

lemma snapshot (b : Ctx z I K → Subobject Y)
    (h : ∀ {a}, early a → b (Ctx.bars a) = e.image (bits r a 0)) :
    (Quartet.of (L.T.wire 1).square).Snapshot b (fun s => (esize s).toReal) := by
  classical
  intro i j hij c t
  let a v k : Bar K :=
    Bar.rent (if k = i then (Quad c v).1 else if k = j then (Quad c v).2 else Pole.H) 1
  have ha v : early (a v) := fun _ => Bar.early_rent _ _
  have key v : Ctx.duet (z := z) i j (Quad c v) (.cube 1) = Ctx.bars (a v) := by
    have hh : Extent.ordinary Pole.H = (Extent.bar 0 1 : XPole z) := by
      simpa using Extent.ordinary_H (z := z) (s := 1)
    unfold Ctx.duet
    funext ⟨k,o⟩
    cases o
    · rcases eq_or_ne k i with rfl|ki
      · simp [hij,a,Bar.rent]
      rcases eq_or_ne k j with rfl|kj
      · simp [ki,a,Bar.rent]
      · simp [a,ki,kj,Bar.rent,hh,Box.cube,Extent.interval_seg]
    · simp [a,Bar.rent,Bar.left,Box.cube,Extent.interval_seg]
  simp_rw [key,h (ha _)]
  rw [e.image_pair hij c t, ENNReal.toReal_ofReal (size_nonneg _)]
  · rfl
  · simp [bits,a,Bar.rent,r.rect,Quad]
  · simp [bits,a,Bar.rent,r.rect,hij.symm,Quad]
  · intro _ _ ki kj
    simp [bits,a,Bar.rent,r.rect,ki,kj]

/-! Assembly backwards. -/

variable (I) in
/-- Our output is a Block together with an explicit realization
on original sections via the tile. `Block.exists` states the resulting
existence theorem for the Block alone. -/
@[expose] public def Goal (r : Seed L) (z : Ribbon) : Prop :=
  ∃ (b : Block P z I (Quartet.of (L.T.wire 1).square)) (e : Reel L I b.X),
    ∀ a : I → Bar K, early a → ∀ t,
      b.b (.bars a) t = e.image (fun i => r.piece (a i) (t i))

variable [Linear ℚ D]

lemma at_end (m : Atlas D) {p : Palette Y}
    {b : Ctx z I K → (I → Twist P) → Subobject Y}
    (s : Scene (fun a => a.vol) Ctx.bars b always)
    (w : p.Final b)
    (h : ∀ {a}, early a → ∀ t, b (.bars a) t = e.image (bits r a t)) :
    Goal I r z := by
  refine ⟨{
    D := D, atlas := m, X := Y, b := b
    vol := fun _ => s.vol trivial
    mono := s.mono trivial trivial
    meet := fun _ _ => s.meet trivial trivial
    cue := fun hc i _ => s.cue hc i trivial
    snapshot := snapshot r e z _ (fun ha => h ha 0)
    ops := p.ops, comm := p.together
    witness := w
  }, e, fun _ => h⟩

lemma at_full (m : Atlas D) {p : Palette Y}
    {b : Ctx z I K → (I → Twist P) → Subobject Y}
    (s : Scene (fun a => a.vol) Ctx.bars b always)
    (w : p.Plays b always)
    (h : ∀ {a}, early a → ∀ t, b (.bars a) t = e.image (bits r a t)) :
    Goal I r z := by
  refine at_end r (e.post (diag D) diag_len) z (m.toUltra _).some s.diagonal (s.final w) ?_
  intro _ ha t
  rw [Reel.image_post,fmap_diag,h ha]

lemma at_signed (m : Atlas D) {p : Palette Y}
    {b : (I → Bar K) → (I → Twist P) → Subobject Y}
    (s : Scene wideVol id b always)
    (w : p.Plays b always)
    (h : ∀ {a}, early a → ∀ t, b a t = e.image (bits r a t)) :
    Goal I r z := by
  obtain ⟨_,s',w',h'⟩ := s.full w z
  refine at_full r (e.post (diag D) diag_len) z (m.toUltra _).some s' w' ?_
  intro _ ha t
  rw [Reel.image_post,fmap_diag,h',h ha]

lemma at_early (m : Atlas D) {p : Palette Y}
    (w : p.Plays (fun a t => e.image (bits r a t)) early) :
    Goal I r z := by
  obtain ⟨_,s',⟨_,w'⟩,h'⟩ := (scene r e).sign w
  refine at_signed r (e.post (diag D) diag_len) z (m.toUltra _).some s' w' ?_
  intro _ ha t
  rw [Reel.image_post,fmap_diag,h' ha]

/-- Witnesses on a whole extended system with the claimed origin. -/
public theorem exists_goal [Nonempty I] : Goal I r z := by
  let s i := (L.diag.sync _ (master i) I).some
  let book i := (s i).whole
  refine at_early r (reel book) z (atlas book).some (plays book early (bits r) ?_)
  intro a c ha hc t d
  have h := eventually_all.mpr fun j => r.ok (ha j) (hc j) (t j) (d j)
  exact (tends.eventually h).mono fun i hi =>
    (s i).ok fun j => hi j _ ((s i).clean j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence.Dawn
