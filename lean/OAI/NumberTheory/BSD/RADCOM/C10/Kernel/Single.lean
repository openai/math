module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Peeling
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.ExitSlot
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.MakePair
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

variable {I K : Type} [Fintype I] [Fintype K]

namespace Kernel

variable (s : Kit) (d : Desk) (f : I ↪ d.I) (B : Solo I K)
    (R : Pins I) (t : R.J ↪ Shade)

/-- Joint exit on the pins. -/
def pinArr (r : R.J → ℝ) : s.N.Arr :=
  (d.board s).id * s.pinProject R t r * (s.tray B.atom).id

/-- Joint exit on the individuals. -/
def trayArr (l : K → ℝ) : s.N.Arr :=
  (d.board s).id * s.trayProject B.atom 0 l

variable [s.PlugLaw]

lemma src_pinArr (r : R.J → ℝ) :
    (pinArr s d B R t r).src = d.board s * s.plate R t * s.tray B.atom := by
  simp [pinArr]

lemma pinArr_one : pinArr s d B R t 1 = (d.board s * s.plate R t * s.tray B.atom).id := by
  rw [pinArr, s.pinProject_self, ← Ob.id_mul, ← Ob.id_mul]

lemma src_trayArr (l : K → ℝ) :
    (trayArr s d B l).src = d.board s * s.tray B.atom := by
  simp [trayArr]

lemma trayArr_self :
    trayArr s d B (fun k => (B.ind k).h) = (d.board s * s.tray B.atom).id := by
  unfold trayArr
  rw [Ob.id_mul]
  exact congrArg _ (s.trayProject_self B.atom)

private lemma project_combine
    (A : Atom I) (hs : Sep (pinTint d.paint) A.tint) (r : A.spr.J → ℝ) :
    s.pinProject (d.combine f A).spr (d.combine f A).tint (Sum.elim 1 r) =
      (s.plate d.P (pinTint d.paint)).id * s.pinProject A.spr A.tint r := by
  let j := d.joint f A hs
  rw [s.pinProject_split _ _ j.desk.pins j.atomEmb.pins j.split]
  have ht₁ : j.desk.pins.pin.trans (d.combine f A).tint = pinTint d.paint :=
    j.desk_colors.tintEq
  have ht₂ : j.atomEmb.pins.pin.trans (d.combine f A).tint = A.tint :=
    j.atom_colors.tintEq
  rw [ht₁, ht₂, ← s.pinProject_self]
  rfl

lemma pinArr_single (hs : Sep (pinTint d.paint) t)
    (r : R.J → ℝ) (q : R.J) (h : ∀ j, j ≠ q → r j = 1) :
    pinArr s d B R t r =
      s.exitSpr d.shade (d.combine f (B.mixed R t)) (.inr q) (r q) := by
  let j := d.joint f (B.mixed R t) hs
  symm
  refine (s.exitSpr_pinProject _ (d.combine f (B.mixed R t)) (.inr q) (Sum.elim 1 r) ?_).trans ?_
  · rintro (i|i) hi
    · rfl
    · exact h _ (fun e => hi (congrArg _ e))
  rw [project_combine s d f _ hs, s.tray_surj j.atomEmb j.surj j.atom_colors.ink,
    pinArr, d.board_eq, Ob.id_mul]
  simp only [mul_assoc]
  rfl

private lemma plate_combine_solo :
    s.plate (d.combine f B.atom).spr (d.combine f B.atom).tint =
      s.plate d.P (pinTint d.paint) := by
  let : IsEmpty B.atom.spr.J := inferInstanceAs (IsEmpty Empty)
  have he := project_combine s d f B.atom (B.clean.sep d) 1
  rw [show Sum.elim (α := d.P.J) (β := B.atom.spr.J) (γ := ℝ) 1 1 = 1 by
    funext x; cases x <;> rfl, s.pinProject_self, s.pinProject_empty, mul_one] at he
  simpa using congrArg Arr.src he

lemma trayArr_single (l : K → ℝ) (k : K) (h : ∀ j, j ≠ k → l j = (B.ind j).h) :
    trayArr s d B l =
      s.exitInd d.shade (d.combine f B.atom) k 0 (l k) := by
  let j := d.joint f B.atom (B.clean.sep d)
  symm
  refine (s.exitInd_trayProject _ (d.combine f B.atom) k 0 l
    (fun i hi => ⟨rfl, h i hi⟩)).trans ?_
  rw [plate_combine_solo,
    s.trayProject_surj _ _ j.atomEmb j.surj j.atom_colors.ink,
    trayArr, d.board_eq, Ob.id_mul, mul_assoc]
  rfl

end Kernel

namespace Solo

variable {L : Type} [Fintype L] (B : Solo I K)

/-- Restrict individual slots. -/
@[instance_reducible] def restrict (e : L ↪ K) : Solo I L :=
  ⟨B.ind ∘ e, e.trans B.ink⟩

def restrictEmb (e : L ↪ K) : AtomEmb (.refl I) (B.restrict e).atom B.atom where
  spr := .refl _
  ind := e
  cols := (PinEmb.refl B.atom.spr).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

def mixedEmb (R : Pins I) (t : R.J ↪ Shade) (e : L ↪ R.J) :
    AtomEmb (.refl I) (B.mixed (R.selectPins e) (e.trans t)) (B.mixed R t) where
  spr := e
  ind := .refl _
  cols := (R.selectPinsEmb e).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

lemma restrict_res (e : L ↪ K) (a : ℕ) (X : HMat I) :
    (B.restrict e).res a X = (B.res a X).select e := by
  classical
  have hask : (B.restrict e).asks = B.asks * (QMat.select e).adj := by
    ext i k : 1
    rw [QMat.mul_adj_select_apply]; rfl
  rw [res, hask, HMat.pull_mul, HMat.pull_adj, res, HMat.sub_select]
  congr 1
  ext i j : 2
  simp only [HMat.select_apply, HMat.mat_diag, QMat.diag_apply, e.injective.eq_iff]
  rfl

end Solo

namespace Kernel

variable {L : Type} [Fintype L]

omit [Fintype I] in
lemma res_select (R : Pins I) (e : L ↪ R.J) (X : HMat I) :
    (R.selectPins e).res X = (R.res X).select e := by
  change 1 - X.pull (R.mat * (QMat.select e).adj) = _
  rw [HMat.pull_mul, HMat.pull_adj, Pins.res, HMat.sub_select]
  congr 1
  apply HMat.ext
  rw [HMat.mat_select, HMat.mat_one, HMat.mat_one, QMat.mul_one,
    QMat.select_mul_adj e.injective]

lemma cross_select (R : Pins I) (B : Solo I K) (e : L ↪ R.J) (X : HMat I) :
    B.cross (R.selectPins e) X = QMat.select e * B.cross R X := by
  simp [Solo.cross, Pins.selectPins, QMat.mul_assoc]

variable (s : Kit) (d : Desk) (B : Solo I K) (R : Pins I) (t : R.J ↪ Shade)

def pinOff (e : L ↪ R.J) (r : R.J → ℝ) : s.N.Arr :=
  (offRange e).ten fun j =>
    s.exit (.spr (t j)) (s.sprPlug R j 1) (s.sprPlug R j (r j))

def trayOff (e : L ↪ K) (l : K → ℝ) : s.N.Arr :=
  (offRange e).ten fun j =>
    s.project (B.ind j) (B.ink j) 0 (l j)

variable [s.PlugLaw]

lemma pin_split (e : L ↪ R.J) (r : R.J → ℝ) :
    pinArr s d B R t r =
      pinArr s d B (R.selectPins e) (e.trans t) (r ∘ e) * pinOff s R t e r := by
  have h : s.pinProject R t r =
      s.pinProject (R.selectPins e) (e.trans t) (r ∘ e) * pinOff s R t e r := by
    refine Kit.ten_offRange e (s.commutePinExit t 1 r) fun j => ?_
    rw [← (R.selectPinsEmb e).sprPlug, ← (R.selectPinsEmb e).sprPlug]
    rfl
  rw [pinArr, h, pinArr, ← mul_assoc]
  apply Commute.right_comm
  unfold pinOff
  apply Arr.commute_of_apart <;> simp <;> kit_apart

lemma tray_split (e : L ↪ K) (l : K → ℝ) :
    trayArr s d B l = trayArr s d (B.restrict e) (l ∘ e) * trayOff s B e l := by
  rw [trayArr, trayArr, mul_assoc]
  exact congrArg _ (Kit.ten_offRange e (s.commuteTrayProject B.atom 0 l) fun _ => rfl)

lemma pinOff_src (e : L ↪ R.J) (r : R.J → ℝ) :
    (pinOff s R t e r).src = s.panelRest (B.mixedEmb R t e) := by
  rw [Kit.panelRest, offRange_empty (f := (B.mixedEmb R t e).ind) surjective_id,
    Kit.trayOn, Finset.ten_empty, mul_one]
  simp only [pinOff, Arr.src_ten, Kit.src_exit]
  rfl

lemma trayOff_src (e : L ↪ K) (l : K → ℝ) :
    (trayOff s B e l).src = s.panelRest (B.restrictEmb e) := by
  rw [Kit.panelRest, offRange_empty (f := (B.restrictEmb e).spr) surjective_id,
    Kit.plateOn, Finset.ten_empty, one_mul]
  simp only [trayOff, Arr.src_ten, Kit.src_project]
  rfl

omit [Fintype L]

lemma pinOff_tgt (e : L ↪ R.J) (r : R.J → ℝ) : (pinOff s R t e r).tgt.rk ≤ 1 := by
  rw [pinOff, Arr.tgt_ten, s.rk_ten]
  simp only [Kit.tgt_exit]
  exact Finset.prod_le_one₀ (fun _ _ => Ob.rk_nonneg _) (fun _ _ => s.rk_plug_spr_le ..)

lemma trayOff_tgt (e : L ↪ K) (l : K → ℝ) :
    (trayOff s B e l).tgt.rk ≤ ∏ j ∈ offRange e, max (l j) 0 := by
  rw [trayOff, Arr.tgt_ten, s.rk_ten]
  apply Finset.prod_le_prod₀ (fun _ _ => Ob.rk_nonneg _)
  intro j _
  rw [s.tgt_project]
  simpa using s.rk_window_le (B.ind j) (B.ink j) 0 (l j)

end Kernel

end OAI.NumberTheory.BSD.RADCOM.C10
