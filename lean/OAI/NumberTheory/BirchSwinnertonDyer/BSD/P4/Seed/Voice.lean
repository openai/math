module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.RasterSense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI

/-!
# The gauge-change formula

An effective letter receives ambient columns from any scalar wire,
compatible with restriction to a slot at any place. For an arch
slot, the reader in effective coordinates is therefore described by
the raw gauge.

Uses: pulse reception (arch at D), and kernel construction (arch at
D + a p-fee; the read is unchanged on earlier effective sections).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Preadditive Limits
open P2 P3 Columns SharedCat Log

variable {R : Realization} [R.World] {p : Nat.Primes}
    (S : Sense R p Unit) {D D' : Pole}

abbrev unitBlock (x : ℝ) : AxBlock ℝ Unit :=
  .of ⟨fun _ => x,fun _ _ _ => rfl⟩

abbrev focus (R : Realization) (x : ℝ) (p : Nat.Primes) (n : ℕ) :=
  R.slideSense (unitBlock x) p n

abbrev Room := Sh Unit (STw p Unit) (Obj S.P)

def go (X : Room S) (h : D ≤ D') : (view S D).obj X ⟶ (view S D').obj X :=
  S.apply.map ((Γ X).go ((τ p).monotone h))

@[reassoc] lemma go_sq {X Y : Room S} (f : X ⟶ Y) (h : D ≤ D') :
    go S X h ≫ (view S D').map f = (view S D).map f ≫ go S Y h :=
  (S.apply.map_comp ..).symm.trans ((congrArg S.apply.map
    ((Γmap f).naturality (homOfLE ((τ p).monotone h)))).trans (S.apply.map_comp ..))


@[reassoc] lemma go_door (h : D ≤ D') :
    (sensor S).map ((wire S).go h).raw ≫ (door S D').hom =
    (door S D).hom ≫ go S (S.X 1) h :=
  turn S _ _ _ _ (S.breeze.naturality h)

@[reassoc] lemma glass_go {v} {A : Pane v} (h : D ≤ D')
    (a : File p A D) (b : File p A D') :
    glass S A D ≫ go S _ h = glass S A D' := by
  erw [glass, glass, go, assoc, ← Functor.map_comp, S.breeze.flash_go a b h]

section
variable {s t : ℝ} (w : Wrd Unit)

abbrev peek (s t : ℝ) (D : Pole) :
    (view S D).obj (S.X w) ⟶ (sensor S).obj (S.bandL w.ι s t) :=
  S.slide w s t D (mark p (AP s t))

def listen (s t : ℝ) (i : w.ι) :
    Sat (S.slot w [mark p (AP s t)]) (S.slot 1 [mark p (AP s t)]) 0 :=
  ((WOp.readRow w i (Raster.span s t)).eval S _).relax (by simp)


lemma shows_listen (s t : ℝ) (i : w.ι) :
    S.Shows (Raster.zone (AP s t)).Fits (listen S w s t i)
      ((WOp.readRow w i (Raster.span s t)).testMat p S.n) := by
  have av : (WOp.readRow w i (Raster.span s t)).Avail :=
    (WOp.bettiOut_avail (x := w) (i := ()) (fun _ _ => rfl) _).comp
      (WOp.uniform_avail (WW.Uniform.base _ _ _))
  have fits := (WOp.single_rowAt w () i (Raster.span s t)).fits (Raster.zone_fits s t)
  exact (((av.ready S).heard_zone fits).shows fits).relax _

@[reassoc] lemma peek_glass (h : File p (AP s t) D) (i : w.ι) :
    peek S w s t D ≫ Amp.tip (sensor S) _ _ i ≫ glass S (AP s t) D =
      (view S D).map (QSlot.π ..) ≫ (view S D).map (listen S w s t i).nat := by
  erw [peek, Sense.slide, assoc]
  exact congrArg (S.screenπ w D _ ≫ ·) (S.reader_row w h i (Raster.span s t))

@[reassoc] lemma go_peek (h : D ≤ D') (a : File p (AP s t) D)
    (b : File p (AP s t) D') :
    go S (S.X w) h ≫ peek S w s t D' = peek S w s t D := by
  apply Amp.tip_ext (sensor S)
  intro i
  have := iso_glass S b
  rw [assoc, ← cancel_mono (glass S _ D'), assoc, assoc, assoc,
    peek_glass _ _ b, go_sq_assoc, go_sq,
    ← glass_go S h a b, peek_glass_assoc _ _ a]

end


/-- Primary word suppressing the singleton axis name. -/
structure Voice where
  P : Primary
  c : ℝ

namespace Voice

variable (v : Voice)

abbrev m : BSD.Shape := v.P.obj.ι
abbrev w : Wrd Unit := .ins (.plus v.P) () v.c
abbrev raster (p : Nat.Primes) (n : ℕ) : Raster := ⟨v.P.obj,p,n⟩
abbrev op (j : v.m) := (WAtom.effective v.P () v.c j).op

lemma single (j) : (v.op j).Single .glob := by simp [op]
lemma ready (j) : (v.op j).Ready S := (WOp.effective_avail ..).ready _

def sing (j : v.m) : Sat (S.X 1) (S.X v.w) 0 :=
  ((v.op j).evalX S).relax (by simp [op])

lemma shows_sing (s t : ℝ) (j) :
    S.Shows (Raster.zone (AP s t)).Fits
      ((v.sing S j).qslot [mark p (AP s t)])
      ((v.op j).testMat p S.n) := by
  rw [sing, Sat.relax_qslot, ((v.single j).admits_glob (v.ready S j)).qslot_eval]
  exact (((v.single j).admits_glob (v.ready S j)).heard.shows
    ((v.single j).fits WZone.fits_glob)).relax _


abbrev stack (D : Pole) : Raw R.A := Amp.arr v.m ((wire S).obj D).raw

/-- The effective map on sections. -/
def alpha (D : Pole) :
    (sensor S).obj (v.stack S D) ⟶ (view S D).obj (S.X v.w) :=
  Amp.row (sensor S) v.m fun j =>
    (door S D).hom ≫ (view S D).map (v.sing S j).nat

@[reassoc] lemma pin_alpha (D : Pole) (j) :
    Amp.pin (sensor S) v.m _ j ≫ v.alpha S D =
      (door S D).hom ≫ (view S D).map (v.sing S j).nat :=
  Amp.pin_row ..

variable {x : Place ℚ}

/-- The effective map on slots. -/
def cut (A : Pane x) (D : Pole) :
    (sensor S).obj (Amp.arr v.m (A.obj (wire S)).raw) ⟶
    (view S D).obj (S.slot v.w [mark p A]) :=
  Amp.row (sensor S) v.m fun j => glass S A D ≫
    (view S D).map ((v.sing S j).qslot [mark p A]).nat

@[reassoc] lemma pin_cut (A : Pane x) (D : Pole) (j) :
    Amp.pin (sensor S) v.m _ j ≫ v.cut S A D =
      glass S A D ≫ (view S D).map ((v.sing S j).qslot [mark p A]).nat :=
  Amp.pin_row ..

abbrev note (A : Pane x) (D : Pole) :=
  Amp.addCopy v.m (A.read (wire S) D).raw

abbrev up (h : D ≤ D') :=
  Amp.addCopy v.m ((wire S).go h).raw


@[reassoc] lemma alpha_go (h : D ≤ D') :
    v.alpha S D ≫ go S (S.X v.w) h =
      (sensor S).map (v.up S h) ≫ v.alpha S D' := by
  apply Amp.pin_ext (sensor S)
  intro j
  rw [pin_alpha_assoc, up, Amp.pin_addCopy_assoc, pin_alpha, go_door_assoc, go_sq]

@[reassoc] lemma alpha_cut {A : Pane x} (h : File p A D) :
    v.alpha S D ≫ (view S D).map (QSlot.π (S.X v.w) [mark p A]) =
      (sensor S).map (v.note S A D) ≫ v.cut S A D := by
  apply Amp.pin_ext (sensor S)
  intro j
  rw [pin_alpha_assoc, note, Amp.pin_addCopy_assoc, pin_cut, read_glass_assoc S h,
    ← Functor.map_comp, ← Functor.map_comp, Sat.nat_qslot, QSlot.π_map]


abbrev wheel (n : ℕ) (s t : ℝ) : S.bandL v.m s t ⟶ S.bandL v.m s t :=
  Amp.build v.m fun i j =>
    ((v.raster p n).adj (wire S) (AP s t) true i j).raw

variable {s t : ℝ}

@[reassoc] lemma alpha_peek (h : File p (AP s t) D)
    {n : ℕ} (le : S.n ≤ n) :
    v.alpha S D ≫ peek S v.w s t D =
      (sensor S).map (v.note S (AP s t) D) ≫ (sensor S).map (v.wheel S n s t) := by
  apply Amp.tip_ext (sensor S)
  intro i
  have := iso_glass S h
  rw [← cancel_mono (glass S _ D), assoc, assoc, peek_glass S _ h,
    alpha_cut_assoc S v h, assoc, assoc]
  apply congrArg ((sensor S).map (v.note S _ _) ≫ ·)
  apply Amp.pin_ext (sensor S)
  intro j
  rw [pin_cut_assoc, ← Functor.map_comp, ← assoc,
    ← assoc]

  rw [assoc (Amp.pin ..)]
  change _ = Amp.entry (sensor S) ((sensor S).map (v.wheel S n s t)) i j ≫ _
  rw [wheel, Amp.entry_build]
  let u := (v.sing S j).qslot [mark p (AP s t)]
  let g := listen S v.w s t i
  have nat : u.nat ≫ g.nat = ((u.comp g).relax (add_zero _).le).nat := by
    ext
    rw [Sat.nat_comp_app _ _ (add_zero _).le (add_zero _).le]
    rfl
  rw [nat]
  refine (adj_glass S v.P.obj n i j le h _ _
    (((v.shows_sing S s t j).comp (shows_listen S _ s t i)).relax _) ?_).symm
  intro γ
  rw [← WOp.testMat_comp, WOp.testMat, WOp.mat_comp, Matrix.map_apply]
  rw [Voice.op, WOp.readRow, WOp.mat_row_effective]


/-! ### Reception of raw columns -/

lemma receives {z : ℝ} (h : File p (AP s z) D)
    (f : RawPulse v.P.obj (wire S) s t)
    (land : f.Lands D p S.n)
    (k : S.bandL v.m s t ⟶ S.bandL v.m s z)
    (e : ∀ i j, Raw.sumIncl _ i ≫ k ≫ Raw.sumProj _ j = (f.entry j i z).raw) :
    ∃ l, l ≫ peek S v.w s z D = (sensor S).map k := by
  choose g lift using land
  let a := Amp.build v.m (fun i j => (g j i).raw)
  refine ⟨(sensor S).map a ≫ v.alpha S D, ?_⟩
  rw [assoc, alpha_peek S v h le_rfl, ← assoc]
  apply Amp.ext
  intro i j
  rw [Amp.entry_comp]
  conv_rhs => rw [Amp.entry, Amp.pin, Amp.tip,
    ← Functor.map_comp, ← Functor.map_comp, e]
  let r := v.raster p S.n
  have rcv := r.chow (R.binary_sWire S.dir) (pass S) D (f.col j)
    (t := z) (g j) (lift j) (r.kills R le_rfl _) i
  refine Eq.trans ?_ rcv.symm
  rw [Functor.map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [wheel, Amp.entry_build, Amp.entry, assoc ((sensor S).map a), note, Amp.addCopy_tip,
    ← assoc ((sensor S).map a), ← assoc]
  change (Amp.entry (sensor S) ((sensor S).map a) u j ≫ _) ≫ _ = _
  unfold a
  erw [Amp.entry_build,Functor.map_comp,Functor.map_comp,assoc]

end Voice


open P3.Odd

lemma file_atDepth (p) (b : Backdrop) (s t) :
    File p (AP s t) (b.atDepth s) := by
  apply file
  intro x _
  simp [Backdrop.atDepth, Backdrop.pole,AP]
  rw [PlaceOver.lab, Pole.uniform_inl, x.property, b.finite]

lemma sheet_peek (R : Realization) [R.World]
    (x : ℝ) (P : Primary) (b : Backdrop) (a s t p n) :
    R.sheet x P b a s t p n =
      imageSubobject (peek (focus R x p n) (Voice.w ⟨P,Real.log a⟩)
        s t (b.atDepth s)) :=
  R.plate_read (unitBlock x) p n _ (file_atDepth p b s t)


lemma receives (R : Realization) [R.World]
    (x : ℝ) (P : Primary) (b : Backdrop) (a : ℝ) {s z : ℝ}
    (p : Nat.Primes) (n : ℕ) {t : ℝ}
    (f : RawPulse P.obj (R.sWire (realAxis x)) s t)
    (h : f.Lands (b.atDepth s) p n)
    (k : R.archL x P.obj.ι s t ⟶ R.archL x P.obj.ι s z)
    (e : ∀ i j, Raw.sumIncl _ i ≫ k ≫ Raw.sumProj _ j = (f.entry j i z).raw) :
    Subobject.push ((R.eye p n).map k) ⊤ ≤ R.sheet x P b a s z p n := by
  obtain ⟨l,hl⟩ := Voice.receives (focus R x p n) ⟨P,Real.log a⟩
    (file_atDepth p b s z) f h k e
  rw [Subobject.push_top,sheet_peek]
  exact (congrArg (fun f => imageSubobject f) hl).ge.trans (imageSubobject_comp_le _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
