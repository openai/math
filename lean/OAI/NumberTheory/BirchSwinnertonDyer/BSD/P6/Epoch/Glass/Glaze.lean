module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Connect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Plaque
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arch

/-!
# Static comparisons

We compare the positive ports to archive Y directly at their own
cutoff using the plaque interface, then shift them down by rise.
In particular the optics read all static restriction/res arrows
as archive arrows at cutoff zero. The Shore objects are the pond
ones of `Context.pond`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Glass

open _root_.CategoryTheory CategoryTheory P3.Stars P4 Shore Mirror OpenPort

variable (e : Epoch)

section

theorem arch_mem : arch ∈ opens e.S := infinite_mem_opens _ _

abbrev image (X : Shore e.R) :=
  archY X _ 0 (arch_mem e)

abbrev current (X : Shore e.R) (q : ℝ) :=
  litY (X.sea q) _ 0 (arch_mem e)

variable {X Y : Shore e.R}

abbrev imageMap (f : X ⟶ Y) : image e X ⟶ image e Y :=
  archYMap _ 0 0 (arch_mem e) f

abbrev oval (X : Shore e.R) (q : ℝ) : Unit → Cable.Oval (Place ℚ) e.R.A :=
  fun _ => ⟨X.X q,X.frame q⟩

variable {q r : ℝ}

variable {b : PBase e.R.W.arch Unit}

/-- At fixed cutoff. -/
def prism (hx : e.signal.Ready b (oval e X q)) :
    Optic hx.y (current e X q) :=
  hx.optic

def up (x : OpenPort.Good X) (hq : 0 ≤ q) :
    image e X ≅ current e X q :=
  have := x.isoY q hq _ (arch_mem e) 0
  asIso (riseY X _ 0 (arch_mem e) hq)

/-- Fixed cutoff, shifted to zero. -/
def glaze (x : OpenPort.Good X) (hq : 0 ≤ q)
    (hx : e.signal.Ready b (oval e X q)) :
    Optic hx.y (image e X) :=
  (prism e hx).shift (up e x hq)

lemma glaze_zero (x : OpenPort.Good X)
    (hx : e.signal.Ready b (oval e X 0)) :
    glaze e x le_rfl hx = prism e hx := by
  have h : up e x le_rfl = Iso.refl _ := Iso.ext (riseY_refl ..)
  rw [glaze, h]
  apply Iso.ext
  change (prism e hx).hom ≫ (fog _).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

variable {s : X.X q ⟶ Y.X r} {d : ℝ}

lemma glaze_reads (x : OpenPort.Good X) (y : OpenPort.Good Y)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hx : e.signal.Ready b (oval e X q))
    (hy : e.signal.Ready b (oval e Y r))
    (hs : e.signal.ReadyMap b d (fun _ => s)) {f : X ⟶ Y} (h : f.Dry s) :
    (glaze e x hq hx).Reads (glaze e y hr hy) (hx.mapY hy hs) (imageMap e f) := by
  have free : f.Free (opens e.S) 0 0 := by
    intro p hp
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero]
    exact h.allows.mpr (hs.out () hp)
  refine Optic.Reads.shift (a := prism e hx) (c := prism e hy)
    ?_ (up e x hq) (up e y hr) (archY_rule (arch_mem e) y free hq hr h.rep)
  refine hx.reads hy hs _ ?_
  exact congrArg (Depth.Mat.map e.signal.expand)
    (Atlantic.ofSmooth_actY (X.sea q) (Y.sea r) s h.wet _ 0 0 (arch_mem e))

end

section

variable {s : Finset ℝ} (hs : e.Zone s)

abbrev coast (A : Short s) : e.Coast :=
  ⟨A.val, (hs.epoch_le _ A.property).1⟩

abbrev port (A : Short s) : Shore e.R :=
  (e.pond e.V).obj (coast e hs A)

abbrev portMap {A B : Short s} (le : A ≤ B) : port e hs A ⟶ port e hs B :=
  (e.pond e.V).arr (a := coast e hs A) (b := coast e hs B) le

lemma prepared (q) (A : Short s) :
    e.signal.Ready (e.base s Bgt.spark) (oval e (port e hs A) q) :=
  (e.good_const Bgt.spark none q A).ready hs

variable {A B : Short s} {d q r : ℝ} (k : Adm d q r A B)

abbrev crack (_ : Adm d q r A B) :
    (port e hs A).X q ⟶ (port e hs B).X r :=
  e.spin s none q r A B

lemma crack_ready :
    e.signal.ReadyMap (e.base s Bgt.spark) d (fun _ => crack e hs k) :=
  (e.good_const Bgt.spark none q A).spin_ready (e.good_const Bgt.spark none r B) hs (fun _ => k)

lemma crack_dry :
    (portMap e hs k.le).Dry (crack e hs k) :=
  (e.rock_valid (coast e hs A)).dry_ferry (e.rock_valid (coast e hs B)) (e.rock_via k.le)
    (.inl ((Aster.canSwitch_uniform ..).mpr k.can))

variable (good : ∀ A, OpenPort.Good (port e hs A))

include good in
def window (hq : 0 ≤ q) (A : Short s) :
    Optic (e.y hs none q A) (image e (port e hs A)) :=
  glaze e (good A) hq (prepared e hs q A)

/-- Raw slot coordinates of the image at cutoff zero. -/
abbrev slots (A : Short s) := ((oval e (port e hs A) 0 ()).film e.signal.D).Y

lemma window_etched (A : Short s) :
    e.signal.Etched (slots e hs A) (window e hs good le_rfl A) := by
  rw [window, glaze_zero]
  exact (prepared e hs 0 A).optic_etched

lemma window_raw (hq : 0 ≤ q) (hr : 0 ≤ r)
    (k : Adm d q r A B) :
    (window e hs good hq A).Reads (window e hs good hr B)
      (e.pointRaw hs none k) (imageMap e (portMap e hs k.le)) :=
  glaze_reads e (good A) (good B) hq hr
    (prepared e hs q A) (prepared e hs r B) (crack_ready e hs k) (crack_dry e hs k)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Glass
