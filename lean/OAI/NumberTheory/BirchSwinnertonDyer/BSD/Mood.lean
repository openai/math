module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Readers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Performance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Cabinet.Resonator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Motion

/-!
# Reader constructions in arithmetic

* `mood`: rail along movements is harmonious.
* `vibe`: the actual play wires match the actions in the cabinet.
* `Era.advance`, `Era.vibrant`, `Era.amplify`: therefore
  the conditions for adjacency and motion readers are met,
  for **all** physical cells and wires in these performances.
* Readers and criterion, including at mixed corners via stitches.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Snake.Perf

open _root_.CategoryTheory CategoryTheory SharedCat Dawn P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 Motion Phase

variable {C : Context} {T : Theme} {I J I' J' : Type}
  {v : I → ℝ} {u : J → ℝ} {v' : I' → ℝ} {u' : J' → ℝ}
  {X : Perf C T v u} {Y : Perf C T v' u'}

namespace Attune

variable {ρ : J' → J}
  (q : X.Attune Y ρ) (o : Voice)
  {P : Rail u} {Q : Rail u'}
  (x : X.Funded P) (y : Y.Funded Q)
  (r : P.Pass Q ρ)

private lemma of_relax
    {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {X : Sh I T C} {Y : Sh I U D} {F : C ⥤ D} {a : TMap T U}
    {S : Txn F a X Y} {d e e'} {f : Sat X X d} {g : Sat Y Y e}
    {l : e ≤ e'} (h : S.Rel S f (g.relax l)) : S.Rel S f g :=
  ⟨fun _ _ p => (add_le_add_right l _).trans (h.fee p), fun _ _ p => h.comm _ _ p⟩

lemma mood : q.Harmonious (x.player o) (y.player o) (r.along (X.zone o)) := by
  intro σ e l
  have h := y.ready o l
  have hm := h.more (g := feeStep (q.row o) (X.fee e)) (q.fee l.active)
  have fr : Snake.Forest [e] := by simp
  have hr := (x.ready o l).along r hm
    (X.cross_step o Y q.lin (fun j => congrArg _ (q.place j)) l)
    rfl rfl (X.blank_tray o σ fr) (Y.blank_tray o σ fr) (q.match_tray ..)
    (X.cuts_cross ..) (Y.cuts_cross ..)
  erw [← h.relax hm (charge_mono _ (q.fee l.active))] at hr
  have := of_relax hr
  exact this

end Attune

section
variable {R : Ray C.R.W.arch} {o : Voice} (h : C.Covers R.G (o.axes T))
  {Z : Song C T lamp}

lemma cuts_ok (Z : Song C T lamp) (F) :
    h.CutsOK ((Z.chamber R.t).cuts (o.axes T) F) := by
  rw [Perf.cuts_nominal]
  exact h.cutsOK _

lemma tray_ok (Z : Song C T lamp) (σ F) :
    h.TrayOK ((Z.chamber R.t).tray o σ F) :=
  ⟨Z.still_word R.t σ,cuts_ok h Z F⟩

variable (k : (Z.chamber R.t).Funded (R.shaft false))

lemma vibe {e} {σ τ : State T (o.axes T)} (r : Run e σ τ) :
    h.Fire false (Z.step r.live) ((k.player o).play r) := by
  apply (k.player o).plays r
  · have s := (Z.chamber R.t).stroke_rod o r
    have z := h.fire_eval false _ s.works.wf
      ((Z.chamber R.t).gate_cuts r.live).symm (cuts_ok h Z _)
      (Z.still_word R.t _) (Z.still_word R.t _) s.has s.works.single
      (Z.fixedMat_rod R.t o r) ((Z.chamber R.t).scale_price o r.live).ge
    exact z
  · have c := (Z.chamber R.t).cuts_cross o r.live
    have z := (k.ready o r.live).fire h ((Z.chamber R.t).valid_word o τ)
      (Z.still_word R.t _) (c ▸ cuts_ok h Z _) (forced_single _ _ c) (cuts_ok h Z _)
      ((Z.chamber R.t).scale_fuel o r.live).ge
    erw [k.phase]
    exact z

def Funded.amplifier : (k.player o).Amplifier (h.jet false) where
  theta σ F := h.flame false ((Z.chamber R.t).word σ) ((Z.chamber R.t).cuts _ F)
  π _ F := h.flame_π false _ (cuts_ok h Z F)
  wire r := vibe h k r

end
end BSD.P4.Snake.Perf

namespace BSD.P6.Jazz.Era

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Motion Perf

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q)

variable (r : Beat.Turn) (o : Voice)

lemma advance :
    (E.turn r).Advance (E.bank.player o) (r.change.pass.along (E.X.zone o)) where
  pay := E.pitch_turn r o
  rev := r.back_lin
  harm := (E.turn r).mood o E.bank E.bank _

variable (R : Lens)

lemma vibrant :
    (E.applyTour R).Vibrant (E.bank.player o) ((E.fundTour R).player o)
      ((Grid.pass R).along (E.X.zone o)) where
  same := E.equalTour R
  rev := Grid.here_proper R
  harm := (E.applyTour R).mood o E.bank (E.fundTour R) _

def amplify {R : Ray e.R.W.arch} (h : e.Covers R.G (o.axes T)) :
    ((E.fundTour R.toLens).player o).Amplifier (h.jet false) :=
  Funded.amplifier (Z := E.song (visit R.toLens)) h (E.fundTour R.toLens)




section

open Dawn Cabinet

variable {R : Ray e.R.W.arch} (h : e.Covers R.G (o.axes T))

abbrev upView (E : Era e T q) (r : Beat.Turn) (o : Voice) :=
  Txn.moving (r.via (E.X.zone o))

abbrev litView (_E : Era e T q) :=
  Txn.listener (spy h) (h.jet false)


/-- Readers used with the calibrated snake. -/
def upReader : (E.bank.player o).Reader (E.upView r o) :=
  (E.advance r o).reader

def litReader : (E.bank.player o).Reader (E.litView o h) :=
  (E.vibrant o R.toLens).reader (E.amplify o h)


variable {σ : State T (o.axes T)} {F : List (Edge ℝ)} {d : Form}
  {x : Grid.rail.Cat e.toContext (o.axes T)}
  (fr : Forest F)
  {b : Seal ((E.bank.player o).stave σ F) (E.X.height σ d) x}
  {g : Glint ((E.bank.player o).stave σ F) (E.X.height σ d) x}

include fr

lemma hears {a} (p : r.Progress (E.X.tray o σ F) b a) :
    (E.upView r o).Sees b ((E.upReader r o).act σ F d) a :=
  (E.advance r o).sees fr (p _ _)



lemma sees {a} (p : r.KeepsUp (E.X.tray o σ F) g a) :
    (E.upView r o).Reads g ((E.upReader r o).act σ F d) a :=
  (E.advance r o).reads fr (p _ _)

omit fr

/-- Coefficient label seen by the motion reader. -/
def hum (_E : Era e T q) {A} (i : Entry h x A) (a : h.meter.Hom A A) :
    (_E.litView o h).Label x :=
  (h.jet false).edge (signal h i a)

lemma responds {y A B} {i : Entry h x A} {a j} {b : h.meter.Hom B B} {f : x ⟶ y}
    (p : (E.litView o h).Respects (E.hum o h i a) (E.hum o h j b) f) :
    Response h i a j b f :=
  (Txn.respects_listener ..).mp p


/-- Readout criteria arranged via actual and nominal pitches. -/
def Rich (σ : State T (o.axes T)) (F : List (Edge ℝ)) (d : Form)
    (b : Seal ((E.bank.player o).stave σ F) (E.X.height σ d) x)
    {A} (i : Entry h x A) (a : h.meter.Hom A A) :=
  Resounds h (E.X.tray o σ F) ((E.tour R.toLens).tray o σ F)
    ((E.tour R.toLens).noteHeight σ d) b i a


def Chromatic (σ : State T (o.axes T)) (F : List (Edge ℝ)) (d : Form)
    (g : Glint ((E.bank.player o).stave σ F) (E.X.height σ d) x)
    {A} (i : Entry h x A) (a : h.meter.Hom A A) :=
  Tremolo h (E.X.tray o σ F) ((E.tour R.toLens).tray o σ F)
    ((E.tour R.toLens).noteHeight σ d) g i a



include fr
variable {A} {i : Entry h x A} {a : h.meter.Hom A A}

lemma hear_lit (p : E.Rich o h σ F d b i a) :
    (E.litView o h).Sees b ((E.litReader o h).act σ F d) (E.hum o h i a) :=
  (E.vibrant o R.toLens).sees (E.amplify o h) fr (Resonance.carries p _ _ _)


lemma read_lit (p : E.Chromatic o h σ F d g i a) :
    (E.litView o h).Reads g ((E.litReader o h).act σ F d) (E.hum o h i a) := by
  obtain ⟨_,px,angle⟩ := p
  exact (E.vibrant o R.toLens).reads (E.amplify o h) fr (px.carries _ _ _) angle


end



/-! ### Transaction coherence for the duet wefts -/

variable {d : Duet}
  {σ : State T (d.left.axes T)} {τ : State T (d.right.axes T)}
  {υ : State T (d.out.axes T)}
  (j : d.Join σ τ υ)
  {F : List (Edge ℝ)}

section

variable {I J : Type} {v : I → ℝ} {u : J → ℝ} {C : Context}

def sewL (X : Perf C T v u) (j : d.Join σ τ υ) (l : Lit (d.left.axes T) F) (fr : Forest F) :
    (d.split T).Stitch (X.zone _) u (X.tray _ σ F) (X.tray _ τ []) (X.tray _ υ F) :=
  X.laceL (X.lace j) l fr

def sewR (X : Perf C T v u) (j : d.Join σ τ υ) (l : Lit (d.right.axes T) F) (fr : Forest F) :
    (d.split T).Stitch (X.zone _) u (X.tray _ σ []) (X.tray _ τ F) (X.tray _ υ F) :=
  X.laceR (X.lace j) l fr

end


private lemma held {A B C : Type} (f : A × B → C) (a b a' b')
    (x : HEq a a') (y : HEq b b') :
    HEq (f (a,b)) (f (a',b')) := by
  rw [eq_of_heq x,eq_of_heq y]

lemma turn_sewL (l : Lit (d.left.axes T) F) (fr : Forest F) :
    StepStitch r.lin (sewL E.X j l fr) (sewL E.X j l fr) where
  left := (E.turn r).match_tray ..
  right := (E.turn r).match_tray ..
  total := (E.turn r).match_tray ..
  pair _ := held (j.pair E.X.coeff.ι)



lemma turn_sewR (l : Lit (d.right.axes T) F) (fr : Forest F) :
    StepStitch r.lin (sewR E.X j l fr) (sewR E.X j l fr) where
  left := (E.turn r).match_tray ..
  right := (E.turn r).match_tray ..
  total := (E.turn r).match_tray ..
  pair _ := held (j.pair E.X.coeff.ι)

variable {R : Ray e.R.W.arch} (h : e.Covers R.G (d.out.axes T))

private lemma tour_ok {o : Voice} (h : e.Covers R.G (o.axes T)) (σ F) :
    h.TrayOK ((E.tour R.toLens).tray o σ F) :=
  Perf.tray_ok h (E.song (visit R.toLens)) σ F

lemma sewL_lit (l : Lit (d.left.axes T) F) (fr : Forest F) :
    Cabinet.Coordinates h (d.split T) (sewL E.X j l fr) (sewL (E.tour R.toLens) j l fr) where
  line :=
    ⟨(E.applyTour R.toLens).match_tray ..,
      (E.applyTour R.toLens).match_tray ..,
      (E.applyTour R.toLens).match_tray ..,
      fun _ => held (j.pair E.X.coeff.ι)⟩
  fixed _ _ _ := .refl (j.pair E.X.coeff.ι)
  left := tour_ok ..
  right := tour_ok ..
  total := tour_ok ..

lemma sewR_lit (l : Lit (d.right.axes T) F) (fr : Forest F) :
    Cabinet.Coordinates h (d.split T) (sewR E.X j l fr) (sewR (E.tour R.toLens) j l fr) where
  line :=
    ⟨(E.applyTour R.toLens).match_tray ..,
      (E.applyTour R.toLens).match_tray ..,
      (E.applyTour R.toLens).match_tray ..,
      fun _ => held (j.pair E.X.coeff.ι)⟩
  fixed _ _ _ := .refl (j.pair E.X.coeff.ι)
  left := tour_ok ..
  right := tour_ok ..
  total := tour_ok ..



open Dawn Cabinet

variable {m n p : Form}
  {x : Grid.rail.Cat e.toContext (d.left.axes T)}
  {y : Grid.rail.Cat e.toContext (d.right.axes T)}
  {i : (E.X.W d.left).T} {k : (E.X.W d.right).T} {g : (E.X.W d.out).T}

/-!
These wrappers use the exact stacks of the orchestra for the mixed glints.
-/

lemma turn_L (l : Lit (d.left.axes T) F) (fr : Forest F)
    (eq : E.X.link d i k = g)
    {a : Glint ((E.bank.player d.left).stave σ F) i x}
    {b : Seal ((E.bank.player d.right).model τ) k y}
    {A B}
    (px : r.KeepsUp (E.X.tray d.left σ F) a A)
    (py : r.Progress (E.X.tray d.right τ []) b B) :
    r.KeepsUp (E.X.tray d.out υ F)
      (Glint.extendRight (E.bank.orchestra.joinL j l fr) a b eq)
      ((E.bank.orchestra.K d).map A B) := by
  have z := Beat.Turn.KeepsUp.right (E.turn_sewL r j l fr) eq px py
  exact z



lemma turn_R (l : Lit (d.right.axes T) F) (fr : Forest F)
    (eq : E.X.link d i k = g)
    {a : Seal ((E.bank.player d.left).model σ) i x}
    {b : Glint ((E.bank.player d.right).stave τ F) k y}
    {A B}
    (px : r.Progress (E.X.tray d.left σ []) a A)
    (py : r.KeepsUp (E.X.tray d.right τ F) b B) :
    r.KeepsUp (E.X.tray d.out υ F)
      (Glint.extendLeft (E.bank.orchestra.joinR j l fr) a b eq)
      ((E.bank.orchestra.K d).map A B) := by
  have z := Beat.Turn.KeepsUp.left (E.turn_sewR r j l fr) eq px py
  exact z


variable
  (fit : crop (d.left.axes T) m + crop (d.right.axes T) n = p)
  (eq : E.X.link d (E.X.height σ m) (E.X.height τ n) = E.X.height υ p)
  {P : (h.left (d.split T)).meterBase.Cat}
  {Q : (h.right (d.split T)).meterBase.Cat}
  {u : Entry (h.left (d.split T)) x P}
  {v : Entry (h.right (d.split T)) y Q}
  {w : Entry h ((outer h (d.split T)).obj x y)
    ((h.meterTensor (d.split T)).obj P Q)}
  (c : Coupled h (d.split T) u v w)

include fit

include j in
private lemma note_join :
    (d.split T).stackNT lamp
      ((E.tour R.toLens).noteHeight σ m) ((E.tour R.toLens).noteHeight τ n) =
        (E.tour R.toLens).noteHeight υ p := by
  subst p
  exact ((E.song (visit R.toLens)).pitch_glue j m n).symm

include c



lemma color_L (l : Lit (d.left.axes T) F) (fr : Forest F)
    {a : Glint ((E.bank.player d.left).stave σ F) (E.X.height σ m) x}
    {b : Seal ((E.bank.player d.right).model τ) (E.X.height τ n) y}
    {A B}
    (px : E.Chromatic d.left (h.left (d.split T)) σ F m a u A)
    (py : E.Rich d.right (h.right (d.split T)) τ [] n b v B) :
    E.Chromatic d.out h υ F p
      (Glint.extendRight (E.bank.orchestra.joinL j l fr) a b eq)
      w ((h.meterPair (d.split T)).edge A B) := by
  have z := (E.sewL_lit j h l fr).right_glint c eq px py
  rw [Chromatic, ← E.note_join j fit]
  exact z


lemma color_R (l : Lit (d.right.axes T) F) (fr : Forest F)
    {a : Seal ((E.bank.player d.left).model σ) (E.X.height σ m) x}
    {b : Glint ((E.bank.player d.right).stave τ F) (E.X.height τ n) y}
    {A B}
    (px : E.Rich d.left (h.left (d.split T)) σ [] m a u A)
    (py : E.Chromatic d.right (h.right (d.split T)) τ F n b v B) :
    E.Chromatic d.out h υ F p
      (Glint.extendLeft (E.bank.orchestra.joinR j l fr) a b eq)
      w ((h.meterPair (d.split T)).edge A B) := by
  have z := (E.sewR_lit j h l fr).left_glint c eq px py
  rw [Chromatic, ← E.note_join j fit]
  exact z

end BSD.P6.Jazz.Era

/-! ## Marks requested on individual calibration pieces -/

namespace BSD.P6.Jazz.Era

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Dawn P4.Snake Perf Motion Cabinet

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q)
  (r : Beat.Turn) (o : Voice)
  {R : Ray e.R.W.arch} (h : e.Covers R.G (o.axes T))
  (V : (e.region (o.axes T)).Vacuum Place.cost)
  (p : (E.bank.player o).Vac (vacuum V))

def VacAdvance :=
  r.Progress (E.X.tray o .vac []) p (𝟙 (vacuum V))

def VacRich (a : R.Wire V) :=
  E.Rich o h .vac [] T.restore p (vacEntry h V) (h.meterSample.edge a)

section

variable (X : PCat (e.region (o.axes T)).stage)
  (σ : State T (o.axes T)) (F : List (Edge ℝ)) (d : Form)
  (g : Glint ((E.bank.player o).stave σ F) (E.X.height σ d) (Grid.upper _ X))

def PositiveAdvance :=
  r.KeepsUp (E.X.tray o σ F) g (r.π _ X)

def PositiveRich (a : R.On _ X) :=
  E.Chromatic o h σ F d g (hiEntry h X) (buzz h X a)

end
section

variable (h : e.Covers R.G T.A) (Y : PCat (e.region T.A).stage)
  {a : ℝ} (ha : a ∈ T.A)
  (b : E.bank.orchestra.ResetSeal ha (Grid.lower _ Y))

def NegativeAdvance :=
  r.Progress (E.X.tray .a (.a ha) []) b (r.ι _ Y)

def NegativeRich (a' : R.On _ Y) :=
  E.Rich .a h (.a ha) [] (T.eve a) b (loEntry h Y) (buzz h Y a')

end
end BSD.P6.Jazz.Era

end OAI.NumberTheory.BirchSwinnertonDyer
