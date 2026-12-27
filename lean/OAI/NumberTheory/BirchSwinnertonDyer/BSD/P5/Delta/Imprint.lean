module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Weather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Incidence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Radio.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sunrise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze.Glaze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Fixed platform

Viewer on a pin. Define the mask and crystalline comparison
by using one platform through all precisions.
The comparisons of platforms and precision are proved elsewhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P3 Stars P4 SharedCat Filter _root_.MeasureTheory MeasureTheory

variable {s : Setting} {X Y : Scene s} {q : Motif} {i c : ℝ}

namespace Radio
variable (r : Radio s)

abbrev sel (h : r.P.Has X.face) : X.face ↪ r.P.W.I :=
  ⟨fun x => r.P.a x,fun x y e => Subtype.ext (h.inj x.prop y.prop e)⟩

@[instance_reducible] def tint : (q : Motif) → r.y.Masking (r.P.word q)
  | .stripe => r.y.masking
  | .lead i c => r.y.maskingIns s.Y (r.P.a i) c

abbrev screen (h : r.P.Has X.face) (q) (z) :
    MCut (s.Range X.face) (r.bit (r.P.word q) (r.P.cuts X) z) :=
  (r.tint q).mask (r.cuts (r.P.cuts X)) (r.sel h) z

/-- Viewer on the blank. -/
abbrev hears (h : r.P.Has X.face) (A : Blank X q) :=
  r.dial (A.medal h)

/-- Period column with clearance. -/
abbrev beam (X : Scene s) (i c : ℝ) (v : s.V) (z) :
    r.bit 1 (r.P.cuts X) z ⟶ r.bit (r.P.ink i c) (r.P.cuts X) z :=
  (r.y.flash _ s.Y (r.P.a i) c v).app z

lemma lit (h : r.P.Has X.face) (f : q.Fits X.face) :
    r.y.Lit (r.P.word q) (r.cuts (r.P.cuts X)) (r.sel h) := by
  have safe := X.safe h
  have l : r.y.Lit 1 _ (r.sel h) := r.y.lit_one (r.bare safe)
    (fun j => (r.floods safe j.prop).moored)
  cases q with
  | stripe => exact l
  | lead i c => exact l.active_ins ⟨i, f⟩

end Radio

namespace Scene
variable (X)

abbrev voltage := Radio.voltage s X.depth

lemma flood (r : Radio s) (h : r.P.Has X.face) (m : i ∈ X.face) :
    r.Flood (r.P.cuts X) i X.voltage :=
  (r.floods (X.safe h) m :)

/-- Cleared at the coefficient cutoff to the depth needed in this scene. -/
abbrev Clear (c : ℝ) := s.Y.Clear s.p c X.voltage

end Scene

namespace Setting
variable (s)

abbrev boost (k : ℕ) (v : s.V) := (s.p : ℚ_[s.p])^k • v

lemma map_boost (f : s.Endo) (k) (v) :
    f (s.boost k v) = s.boost k (f v) := f.map_smul ..

/-- Compatibility in precision. -/
def Sync {A B : s.Raw} (f : vertical.Family s.R s.p A B) : Prop :=
  ∀ {m n : ℕ} (h : m ≤ n), (f m).matrix =
    (f n).matrix.map (s.R.red (pow_dvd_pow s.p.val h))

end Setting

lemma Scene.clear (X : Scene s) (c : ℝ) (v : s.V) :
    ∀ᶠ k in atTop, X.Clear c (s.boost k v) :=
  s.Y.eventually_clear s.p c _ v

namespace Scene

lemma has_table (X : Scene s) : X.table.Has X.face := X.tight.has

lemma support_table (X : Scene s) :
    X.table.W.support X.table.i = s.B.model.spread X.face :=
  WX.support_basis X.block

abbrev localRadio (X : Scene s) (n : ℕ) : Radio s := ⟨X.table,n⟩

abbrev contains (X : Scene s) (n : ℕ) : (X.localRadio n).P.Has X.face := X.has_table

end Scene

namespace Setting
variable (s)

abbrev plate (I : Finset ℝ) (n : ℕ) :=
  (s.R.refine s.p).palettePlus n (phy '' (s.B.model.spread I))

abbrev Slip (n : ℕ) := Log.Raw (End (s.R.Wmod (s.p.val ^ n)))

/-- Inverse certificate including support of the given columns and
the inverse. -/
def Backed (I : Finset ℝ) (n d : ℕ) {x y : s.Slip n} {ι : Type} [Fintype ι] [DecidableEq ι]
    (col : ι → (x ⟶ y)) : Prop :=
  (∀ i, (col i).over (s.plate I n)) ∧
    ∃ row : ι → (y ⟶ x), (∀ i, (row i).over (s.plate I n)) ∧
      (∀ i j, col i ≫ row j = if i = j then d • 𝟙 _ else 0) ∧
      ∑ i, row i ≫ col i = d • 𝟙 _

end Setting

namespace Radio

/-- Reading on phase events. -/
def mist (r : Radio s) (h : r.P.Has X.face) (A : Blank X q) :
    MCut (s.Range X.face) (r.raw.obj A.raw) where
  cut U := (r.hears h A).hear (r.hears h A) ((r.screen h q r.t).cut U)
  empty := by rw [MCut.empty, map_zero]
  univ := by rw [MCut.univ, Scope.hear_id]
  compl e := by rw [MCut.compl _ e, map_sub, Scope.hear_id]
  inter e f := by rw [MCut.inter _ e f, Scope.hear_comp _ (r.hears h A)]

variable (r : Radio s) (h : r.P.Has X.face)
  (D : Blank X .stripe) (B : Blank X (.lead i c))

/-- Reading on columns. -/
abbrev glint (v : s.V) :=
  (r.hears h D).hear (r.hears h B) (r.beam X i c v r.t)

lemma twine {v} (g : X.Clear c v) : (r.mist h D).Twine (r.mist h B) (r.glint h D B v) := by
  intro U u
  unfold mist glint
  rw [← Scope.hear_comp, ← Scope.hear_comp]
  exact congrArg _ (r.y.twine_flash (r.lit h D.fits) r.t_leg (X.flood r h B.mem) g u)

variable {v w : s.V} {k : ℕ}

lemma glint_add (gv : X.Clear c (s.boost k v)) (gw : X.Clear c (s.boost k w)) :
    r.glint h D B (s.boost k (v+w)) = r.glint h D B (s.boost k v) + r.glint h D B (s.boost k w) := by
  unfold glint
  rw [Setting.boost, smul_add, ← map_add]
  exact congrArg _ (NatTrans.congr_app (r.y.flash_add (X.flood r h B.mem) gv gw) _)

lemma glint_succ (g : X.Clear c (s.boost k v)) :
    s.p.val • r.glint h D B (s.boost k v) = r.glint h D B (s.boost (k+1) v) := by
  unfold glint
  unfold Setting.boost
  rw [← map_nsmul, pow_succ', mul_smul]
  have a := r.y.flash_scale (X.flood r h B.mem) g 1
  rw [pow_one, pow_one] at a
  exact congrArg _ (NatTrans.congr_app a.symm _)

lemma glint_smul (g : X.Clear c (s.boost k v)) (z : ℤ_[s.p]) :
    r.glint h D B (s.boost k ((z : ℚ_[s.p]) • v)) = z.appr r.n • r.glint h D B (s.boost k v) := by
  unfold glint
  rw [← map_nsmul, Setting.boost, smul_comm]
  exact congrArg _ (NatTrans.congr_app (r.y.flash_smul (X.flood r h B.mem) g z) _)

end Radio

namespace Blank

variable (A : Blank X q)

abbrev receiver (n : ℕ) := (X.localRadio n).hears (X.contains n) A

lemma support_hear {q'} (C : Blank X q') (n f) :
    ((A.receiver n).hear (C.receiver n) f).over (s.plate X.face n) := by
  rw [Setting.plate, ← X.support_table]
  exact Glaze.peer_over (X.localRadio n).p (A.medal (X.contains n)) (C.medal (X.contains n)) _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma backed_hear {q'} (C : Blank X q') (n d : ℕ) (f : ι → _) (p : Foam.Pan d f) :
    s.Backed X.face n d (fun i => (A.receiver n).hear (C.receiver n) (f i)) := by
  obtain ⟨g, l, r⟩ := p
  refine ⟨fun i => A.support_hear C n (f i),
    fun i => (C.receiver n).hear (A.receiver n) (g i),
    fun i => C.support_hear A n (g i), ?_, ?_⟩
  · intro i j
    rw [← Radio.Scope.hear_comp, l]
    split
    · rw [map_nsmul, Radio.Scope.hear_id]
    · rw [map_zero]
  · simp only [← Radio.Scope.hear_comp, ← map_sum, r, map_nsmul, Radio.Scope.hear_id]

/-- Projections for measurable events on active phases (dummy on
other axes). -/
def spray : Visa.MF s.p vertical s.Cloud A.raw :=
  fun n => ((X.localRadio n).mist (X.contains n) A).push (s.expandMeas _)

lemma spray_over (n U) : ((A.spray n).cut U).over (s.plate X.face n) :=
  A.support_hear A n _

/-- Test projections (all phases). -/
abbrev rain : MCut s.Cloud A.metal := s.visa.mask A.spray

/-- Test projections (phase times). -/
abbrev mask : MCut s.k.Sky A.metal := A.rain.push s.readable

variable (D : Blank X .stripe) (B : Blank X (.lead i c))

/-- Cleared period column at finite precision. -/
def beam (v : s.V) : vertical.Family s.R s.p D.raw B.raw :=
  fun n => (X.localRadio n).glint (X.contains n) D B v

lemma beam_over (v n) : (D.beam B v n).over (s.plate X.face n) :=
  D.support_hear B n _

lemma backed (b : Module.Basis ι ℚ_[s.p] s.V) :
    ∀ᶠ k in atTop, ∀ n, s.Backed X.face n (s.p.val ^ (2*k))
      (fun j => D.beam B (s.boost k (b j)) n) := by
  filter_upwards [s.Y.eventually_pan_flash s.p s.good.isCris c X.voltage b] with k h
  intro n
  let r := X.localRadio n
  exact D.backed_hear B n _ _ ((h.2 r.y (X.flood r (X.contains n) B.mem)).map
    ((CategoryTheory.evaluation _ _).obj r.t))

def ping : Ping s.p vertical s.V D.raw B.raw where
  col v k := D.beam B (s.boost k v)
  succ a := (X.clear c a).mono fun _ g => Eventually.of_forall fun n =>
    (X.localRadio n).glint_succ (X.contains n) D B g
  add a b := ((X.clear c a).and (X.clear c b)).mono fun _ g => Eventually.of_forall fun n =>
    (X.localRadio n).glint_add (X.contains n) D B g.1 g.2
  smul z a := (X.clear c a).mono fun _ g => Eventually.of_forall fun n =>
    (X.localRadio n).glint_smul (X.contains n) D B g z
  pan b := (D.backed B b).mono fun _ h => Eventually.of_forall fun n =>
    let ⟨_, row, _, f⟩ := h n
    ⟨row, f⟩

lemma ping_col (v k) : (D.ping B).col v k = D.beam B (s.boost k v) := rfl

/-- The crystalline identification in the test. -/
abbrev post : Post s.V (s.visa.coeff D.raw) B.metal :=
  s.visa.post (D.ping B)

abbrev col : s.V → (D.metal ⟶ B.metal) := (D.post B).col

lemma col_beam (v) :
    ∀ᶠ k in atTop, (s.p.val ^ k) • D.col B v = s.visa.lift (D.beam B (s.boost k v)) := by
  simpa only [ping_col] using! s.visa.eventually_col (D.ping B) v

lemma col_rain (v) : D.rain.Twine B.rain (D.col B v) := by
  refine s.visa.col_twine ?_
  filter_upwards [X.clear c v] with k g
  exact Eventually.of_forall fun n => ((X.localRadio n).twine (X.contains n) D B g).push _

lemma col_mask (v) : D.mask.Twine B.mask (D.col B v) :=
  (D.col_rain B v).push _

end Blank

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
