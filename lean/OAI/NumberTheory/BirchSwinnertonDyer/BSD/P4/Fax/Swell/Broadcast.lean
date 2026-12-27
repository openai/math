module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Swell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Repay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Returns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros

/-!
# Seed transmission
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Swell

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat Log P2 Columns
open Bead (Scroll)

variable {C : Context} {S : Scroll C} {m : Msg}
variable (a : Swell S m) (l : Cut ℝ)



abbrev stage := panel S a.arc
abbrev freq := feed S a.z
abbrev duration (k : S.W.Probe) := a.dt.atIndex k.i

lemma has_col (j) :
    S.W.station.Has [a.arc] 0 (fun i => m.streamOp (a.c i) (a.dt.atIndex i) j) :=
  (S.W.works_prismCol S.light _ _ a.lin a.dt a.rate j).has

lemma flows (k : S.W.Probe) :
    m.Flows (a.c k.i) (a.stage k) (a.duration k) :=
  ⟨fun j => ((S.W.works_prismRow S.light m.A () a.lin a.dt j).has.admits k).heard,
    fun j => ((a.has_col j).admits k).heard⟩

abbrev current (j : m.shape) : screen S a.arc 1 a.z ⟶ screen S a.arc a.w a.z :=
  fun k => (a.stage k).read (a.freq k) (m.current (a.c k.i) (a.stage k) (a.duration k) j)

lemma lift_current (j) :
    ((a.arch (S.valid 1)).rig a.z).Lift ((a.arch a.valid).rig a.z) (a.current j) :=
  ⟨_, (a.has_col j).pledge.ap (a.has_col j) a.z⟩


/-- Mill feeds, precomposed with reading on the finite pin. -/
structure Feed where
  o (i : S.α) :
    Stream m.A.obj (C.R.sWire (dir S i))
      ((pin m.p l.val).obj (C.R.sWire (dir S i))) (-a.r i)
  ok (j) : C.R.plot.GoodOver S.b (fun i =>
    (pin m.p l.val).read _ (a.D i) ≫ (o i).entry j (a.r i))

variable {a l}

namespace Feed
variable (f : Feed a l) (k : S.W.Probe)

abbrev sent (j : m.shape) : PathRaw S (-a.r) a.r a.D :=
  fun i => (pin m.p l.val).read _ _ ≫ (f.o i).entry j _

abbrev flow (j) := drawWide a.arc (f.sent j)

def horn : deck S 1 a.z ⟶ screen S a.arc a.w a.z :=
  ∑ j, (f.flow j ≫ a.current j)

lemma horn_eq :
    f.horn k = m.horn (a.stage k) (a.freq k) (a.c k.i) (a.duration k) (fun j => f.flow j k) :=
  (Pi.eval _ k).map_sum (fun j => (f.flow j ≫ a.current j)) _

lemma lift_horn :
    (S.W.station.wireRig (S.valid 1) a.z).Lift ((a.arch a.valid).rig a.z) f.horn :=
  Finset.sum_induction _ _ (fun _ _ => Rig.Lift.add) (Rig.lift_zero ..) fun j _ =>
    (lift_draw a.D_nonneg a.files (a.arch (S.valid 1)) (f := f.sent j) (f.ok j)).comp
      (a.lift_current j)


def Heard (d : ℕ) :=
  k.p ≠ m.p ∧
    (f.o k.i).Feeds (a.D k.i) P3.PhasePlace.transport k.p k.n (m.traceVec d k.p k.n)

abbrev into := screenInto S (fq S m l) a.w a.z
abbrev received (d) := m.want (linePanel S m l k) (a.freq k) (a.c k.i) d

variable {k} {d : ℕ}

lemma through (h : m.Paid d) (v : f.Heard k d) :
    ∃ g, g ≫ screenInto S a.arc a.w a.z k = f.horn k ∧ g ≫ into (a := a) (l := l) k =
      received (a := a) (l := l) k d := by
  unfold into
  rw [screenInto_eq, screenInto_eq, f.horn_eq]
  exact m.pulse h
    (show m.Ear (linePanel S m l k) () from ⟨v.1,_,panel_dials S m l k⟩)
    (a.flows k) (a.files.filed k) (a.filed l k) (tw S a.D k) (f.o k.i) v.2

private lemma cutback {C : Type*} [Category* C] {X Y P Q : C}
    (h : X ⟶ Q) (r : Q ⟶ Y) (p : Y ⟶ P) (q : Y ⟶ Q) (s : X ⟶ P)
    (e : q ≫ r = 𝟙 _) (ha : ∃ g, g ≫ q = h ∧ g ≫ p = s) :
    h ≫ r ≫ p = s := by
  obtain ⟨g,rfl,rfl⟩ := ha
  rw [Category.assoc, ← Category.assoc q, e, Category.id_comp]


lemma post (h : m.Paid d) :
    ∃ y, (S.W.station.wireRig (S.valid 1) a.z).Lift
      ((pslot S m l a.valid).rig a.z) y ∧
      ∀ k, f.Heard k d → y k = received (a := a) (l := l) k d := by
  obtain ⟨r,hr,er⟩ := a.detect.exists_ret
  exact ⟨_,f.lift_horn.comp (hr.comp ((pslot S m l a.valid).lift_into _)), fun k v =>
    cutback _ _ _ _ _ (congrFun er k) (f.through h v)⟩

end Feed

variable (a l)

abbrev depth : Cut (Ctrl S.b.u ℝ) :=
  ⟨Ctrl.const _ l.val, fun _ => l.2⟩

lemma charge : Affordable S.b 0 a.c (depth (S := S) l) where
  light := S.light
  lin_c := .const ..
  lin_d := a.lin
  poly := (Bound.Poly.const _ l.val).congr fun i => by
    simp [min_eq_left (a.pos i)]

def toll := (a.charge l).toll (.const _ m.p) ^ (Letter.plus m.A).height

lemma recover :
    S.W.station.Repays [fq S m l] (a.toll l)
      (fun i => WOp.cutoff (.plus m.A) () 0 (a.c i)) :=
  have := S.W.standard
  have := S.W.ports
  have := S.W.returns
  repay_cutoff (S := S.W.station) (.const _ m.p) (.plus m.A) () (a.charge l)
    a.pos (valid0 S m) a.valid


abbrev incoming : deck S 1 (bench S) ⟶ deck S 1 a.z :=
  Bare.up _ _ _ _ a.up

abbrev rise : screen S (fq S m l) (w0 S m) (bench S) ⟶ screen S (fq S m l) (w0 S m) a.z :=
  Scan.up _ _ a.up

abbrev change : screen S (fq S m l) (w0 S m) a.z ⟶ screen S (fq S m l) a.w a.z :=
  (a.recover l).has.actSlot (pslot S m l (valid0 S m)) (pslot S m l a.valid) a.z

section
variable {R : Realization} [R.World] {q : Nat.Primes} {s : Sense R q Unit}
  (u : Page s) {t t' : STw q Unit} (le : t ≤ t')
  {c c' : ℝ} {d : ℕ}

private abbrev raise (x : Wrd Unit) : u.sec t x ⟶ u.sec t' x := (Γ (u.slot x)).go le

private lemma want_move :
    raise (blank s) le 1 ≫ m.want u t' c d =
      m.want u t c d ≫ raise u le (m.word () c) := by
  simp only [Msg.want, Page.proj_def]
  exact ((Γmap (QSlot.π (s.X 1) u.ps)) ≫ (Γmap (m.send s u.ps () c d))).naturality (homOfLE le)

private lemma want_mul (e : m.Ear u ()) (h : m.Paid d) (H) :
    m.want u t c (H * d) = H • m.want u t c d := by
  simp [Msg.want, Msg.send_mul_away h e.ne e.listens, Page.read]


private lemma want_boost (e : m.Dials s u.ps () l) (h : m.Loaded l c d) (ne : q ≠ m.p)
    (le' : c ≤ c') (H : ℕ) :
    raise (blank s) le 1 ≫ m.want u t' c' (H*d) = (H • m.want u t c d) ≫ raise u le _ ≫
      u.read t' (readCoeff s u.ps (m.word () c) (m.word () c') m.cutMatrix) := by
  rw [want_mul u ⟨ne,_,e⟩ h.paid, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    ← Category.assoc (m.want u t c d), ← want_move, Category.assoc]
  simp [Msg.want, Page.read_read, Msg.send_cut h e le']

end

lemma boost {d} (k : S.W.Probe) (h : m.Loaded l 0 d) (ne : k.p ≠ m.p) (H : ℕ) :
    a.incoming k ≫ Feed.received (a := a) (l := l) k (H * d) =
      (H • voice S m l d k) ≫ a.rise l k ≫ a.change l k :=
  want_boost l (linePanel S m l k) ((k.tw S.W.dial).monotone a.up)
    (panel_dials S m l k) h ne (a.pos k.i) H


private lemma reduce_aux {C : Type*} [Category* C] [Preadditive C]
    {B W P Q L : C}
    (i : B ⟶ W) (y : W ⟶ P) (f : B ⟶ L)
    (u : L ⟶ Q) (v : Q ⟶ P) (r : P ⟶ Q) (s : Q ⟶ L)
    (n : ℤ)
    (h : i ≫ y = f ≫ u ≫ v)
    (er : v ≫ r = n • 𝟙 _) (es : u ≫ s = 𝟙 _) :
    i ≫ y ≫ r ≫ s = n • f := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc,
    ← Category.assoc v, er, Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul,es, Preadditive.comp_zsmul, Category.comp_id]

/-- A single liftable response, reading the correct horizontal
column at every probe where the feed was heard. -/
theorem broadcast {d} (f : Feed a l) (h : m.Loaded l 0 d) (H : ℕ) :
    ∃ g, (sender S).Lift (addressee S m l) g ∧
      ∀ k, f.Heard k (H * d) →
        g k = (a.toll l).val k.i • (H • voice S m l d k) := by
  obtain ⟨y,hy,ey⟩ := f.post (h.paid.mul H)
  obtain ⟨r,hr,er,-⟩ := refund (a.recover l) (pslot S m l (valid0 S m)) (pslot S m l a.valid) a.z
  obtain ⟨s,hs,es⟩ := (a.extend l (pslot S m l (valid0 S m))).exists_ret

  refine ⟨_, (Station.lift_up (S.valid 1) a.up).comp (hy.comp (hr.comp hs)), fun k v =>
    reduce_aux (a.incoming k) (y k) _ (a.rise l k) (a.change l k) _ _ _ ?_
      (congrFun er k) (congrFun es k)⟩
  rw [ey k v]
  exact a.boost l k h v.1 H


def rounds (i : S.α) :=
  repay m.p 0 (a.c i) l.val * (Letter.plus m.A).height

lemma lin_rounds : Bound.Lin S.b.u (fun i => a.rounds l i) := by
  simp only [rounds,repay,slices,Nat.cast_mul,min_eq_left (a.pos _)]
  exact ((lin_dilate (a.charge l).lin_c a.lin (fun _ => m.p)).mul_const _).mul_const _

lemma toll_val (i) :
    (a.toll l).val i = (m.p.val : ℤ) ^ a.rounds l i := by
  simp [toll,rounds,pow_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Swell
