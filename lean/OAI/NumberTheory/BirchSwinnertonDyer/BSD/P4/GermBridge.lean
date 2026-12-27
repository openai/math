module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Op
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.PlainArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push

/-!
# Scalar unary marker comparison

Families on a unary block. The explicit arithmetic arch marker is
the Pane (P2-frame) at a critical pole, as concrete VP, then induced
up to allowed support. At aligned endpoints this VP realizes the
scalar marker identified via the same pane comparison at sensors.
We show this rig agrees with the base unit marker of any catalog.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Germ
open P3 P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {P : Ctrl b.u Pole} {s t : Ctrl b.u ℝ} {z : Cut (Ctrl b.u ℝ)}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog.hasArch (C : Catalog R M n) (b : Budget α)
    (hB : ∀ i, M.Allows (B i)) :
    (C.scan (.one b hB)).HasArch := by
  refine (Plain.hasArch R b B).transfer (.ofIso (C.scalar b hB)) ?_ ?_ ?_
  · exact C.scalar_test b hB
  · intro s t
    let ps := [Scan.archCut s t]
    refine ⟨.ofIso (QSlot.mapIso ps (C.scalar b hB)), fun x => ?_⟩
    have h := congrArg Γmap (QSlot.π_map ps (C.scalar b hB).hom)
    rw [Γmap_comp, Γmap_comp] at h
    exact NatTrans.congr_app h x
  · intro s t k
    let h := (Panel.safe_one (Scan.archCut s t)).slot C (.one b hB)
    exact Scan.descends _ h.regScan.reg h.regScan.sense k

theorem Boot.one (p : Boot C b B w) : Boot C b B (fun _ => 1) :=
  ⟨.one b p.ok.allows⟩

abbrev poleTw (P : Ctrl b.u Pole) : OTb b Unit := iunary () P

abbrev Aligned (P : Ctrl b.u Pole) (s t : Ctrl b.u ℝ) (z : Cut (Ctrl b.u ℝ)) :=
  (Dial.ord b Unit).FilesArch s t P (iarch () z)

abbrev sensorCut (k : Sonde R b B) (z : Cut (Ctrl b.u ℝ)) :=
  (k.tw (.ord b Unit)).cut (iarch () z)

abbrev paneAt (k : Sonde R b B) (s t : Ctrl b.u ℝ) :=
  Pane.band (.infinite ()) (s k.i) (t k.i)

variable (p : Boot C b B (fun _ => 1))

abbrev scalarArchRep (R : Realization) [R.World] (B : α → AxBlock ℝ Unit)
    (s t : Ctrl b.u ℝ) :=
  (reps _).obj (R.archVP b B s t)

abbrev oneSeat (x : OTb b Unit) (z : Cut (Ctrl b.u ℝ)) :=
  ((p.hot x z).slot.panel (pinPanel z))

private lemma flashes (h : Aligned P s t z) :
    ∃ e : scalarArchRep R B s t ≅ (p.seatRig (poleTw P) z).rep,
      ∀ (k : Sonde R b B) (v : Vec (R.smallArchVP b B s t)),
      ((oneSeat p (poleTw P) z).test k).pt (Scan.fromSmall e.hom v) =
        k.sense.breeze.fp (paneAt k s t) (P k.i) (sensorCut k z) (k.sampleArch v) := by
  rw [poleTw, iunary_eq]
  exact (C.hasArch b p.ok.allows).arch h

private lemma sample (k : Sonde R b B) (v : Vec (R.smallArchVP b B s t)) :
    Vec.push (Obj.change k.change)
      (Vec.push (reps _) (Vec.push (R.enlargeHouse b B) v)) =
    Vec.push (Obj.toReps k.sense.breezeOver) (k.sampleArch v) := by
  rw [Obj.vec_change_reps]
  rfl

variable (R B) in
def scalarFlash (h : Aligned P s t z) :
    (saw R b B).obj (scalarArchRep R B s t) ≅ Pin R B (fun _ => 1) (poleTw P) z :=
  Pi.isoMk fun k => by
    exact @asIso _ _ _ _ _ (k.sense.breeze.isIso_flash (h.filed k))

lemma Boot.lIso_flash (h : Aligned P s t z) :
    (Rig.taut (saw R b B) (scalarArchRep R B s t)).LIso
      (p.seatRig (poleTw P) z) (scalarFlash R B h) := by
  obtain ⟨e,he⟩ := flashes p h
  apply Rig.LIso.of_iso e
  refine (Category.id_comp _).trans ?_
  funext k
  have sp := (((Vec.span_univ (R.smallArchVP b B s t)).push
    (R.enlargeHouse b B)).push (reps _)).push (Obj.change k.change)
  apply sp.ext
  · exact (sp.iso ((Pi.eval _ k).mapIso (scalarFlash R B h))).spanned
  · rintro _ ⟨_,⟨_,⟨v,-,rfl⟩,rfl⟩,rfl⟩
    change (Vec.push _ _).ap ((Obj.change k.change).map e.hom ≫ _) = _
    rw [Vec.ap_comp, Vec.push_ap, sample]
    exact Pt.mk_eq_mk.mp (he k v)

/-! ## Row and column operations on pinned markers -/

section
variable (i : ∀ a, (w a).ι)

def pr : BrushAll {()} (base w) (fun _ => 1) :=
  fun a => .uniform _ (Matrix.single () (i a) 1) (.base ..)

def inj : BrushAll {()} (fun _ => 1) (base w) :=
  fun a => .uniform _ (Matrix.single (i a) () 1) (.base ..)

def pick : BrushAll {()} w (fun _ => 1) :=
  fun a => (wipe w a).hom.comp (pr i a)

def enter : BrushAll {()} (fun _ => 1) w :=
  fun a => (inj i a).comp (wipe w a).inv

lemma pick_op (a) : (pick i a).op = WOp.readRow _ (i a) 0 := rfl
lemma enter_op (a) : (enter i a).op = WOp.readCol _ (i a) 0 := rfl

end

section
variable (R B) (x : OTb b Unit) (z : Cut (Ctrl b.u ℝ)) (i : ∀ a, (w a).ι)

def row : Pin R B w x z ⟶ Pin R B (fun _ => 1) x z :=
  (pinOpen R B z).arrow (pick i) x

def column : Pin R B (fun _ => 1) x z ⟶ Pin R B w x z :=
  (pinOpen R B z).arrow (enter i) x

lemma evidence_row :
    Evidence (ArchKeys {()}) (row R B x z i) (fun a => (WOp.readRow _ (i a) 0).mat) :=
  (pinOpen R B z).evidence (pick i) x

lemma evidence_column :
    Evidence (ArchKeys {()}) (column R B x z i) (fun a => (WOp.readCol _ (i a) 0).mat) :=
  (pinOpen R B z).evidence (enter i) x

lemma column_row :
    column R B x z i ≫ row R B x z i = 𝟙 _ :=
  ((evidence_column R B x z _).comp (evidence_row R B x z _)).eq_id (pinOpen R B z).accurate
    (fun _ _ _ => by simp [WOp.mat_row_col])

lemma column_row_ne (j : ∀ a, (w a).ι) (h : ∀ a, i a ≠ j a) :
    column R B x z i ≫ row R B x z j = 0 :=
  ((evidence_column R B x z _).comp (evidence_row R B x z _)).eq_zero (pinOpen R B z).accurate
    (fun _ _ _ => by simp [WOp.mat_row_col, (h _).symm])

variable {J : Type} [Fintype J] (e : ∀ a, J ≃ (w a).ι)

lemma row_total :
    ∑ j, row R B x z (fun a => e a j) ≫ column R B x z (fun a => e a j) = 𝟙 _ := by
  refine (Evidence.sum _ (fun _ _ => (evidence_row R B x z _).comp (evidence_column R B x z _))).eq_id
    (pinOpen R B z).accurate (fun k g _ => ?_)
  simp only [Finset.sum_apply]
  exact ((e k.i).sum_comp _).trans (WOp.mat_col_row ..)
end

private lemma boxSingle {m l : α → Type} [∀ a, DecidableEq (m a)] [∀ a, DecidableEq (l a)]
    (i : ∀ a, m a) (j : ∀ a, l a) : BoxMat (fun a => Matrix.single (i a) (j a) 1) := by
  refine ⟨1, fun _ _ _ => ?_⟩
  simp only [Matrix.single_apply]
  split <;> simp

section
variable (p : Boot C b B w)
variable (x : OTb b Unit) (z : Cut (Ctrl b.u ℝ))
variable (i : ∀ a, (w a).ι)

lemma Boot.lift_row :
    (p.rig x z).Lift (p.one.seatRig x z) (row R B x z i) := by
  have h : (p.seatRig x z).Lift (p.one.seatRig x z) ((pinOpen R B z).arrow (pr i) x) :=
    C.lift_uniform _ _ _ _ (fun _ => .base ..) (boxSingle _ i) x
  exact ((p.lIso x z).hom.comp h).congr ((pinOpen R B z).arrow_comp _ _ x)

lemma Boot.lift_column :
    (p.one.seatRig x z).Lift (p.rig x z) (column R B x z i) := by
  have h : (p.one.seatRig x z).Lift (p.seatRig x z) ((pinOpen R B z).arrow (inj i) x) :=
    C.lift_uniform _ _ _ _ (fun _ => .base ..) (boxSingle i _) x
  exact (h.comp (p.lIso x z).inv).congr ((pinOpen R B z).arrow_comp _ _ x)
end

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.lift_fin_sum
    {A D : Type*} [Category* A] [Preadditive A] [Category* D] [Preadditive D]
    {F : A ⥤ D} [F.Additive]
    {X Y} {u : Rig F X} {v : Rig F Y}
    {J : Type*} {f : J → (X ⟶ Y)}
    (t : Finset J) (h : ∀ j ∈ t, u.Lift v (f j)) :
    u.Lift v (∑ j ∈ t, f j) :=
  Finset.sum_induction f _ (fun _ _ => Rig.Lift.add) (u.lift_zero _) h

lemma Fixed.labels (h : Fixed w) :
    ∃ m : BSD.Shape, Nonempty (∀ i, m ≃ (w i).ι) := by
  obtain ⟨m,h⟩ := h
  exact ⟨m, ⟨fun i => (h i) ▸ Equiv.refl _⟩⟩

variable {N : ModelPlan} {m : ℕ∞} {D : Catalog R N m}

lemma Boot.lIso_of_one (hw : Fixed w) (p : Boot C b B w) (q : Boot D b B w)
    {x : OTb b Unit}
    (h : (p.one.seatRig x z).LIso (q.one.seatRig x z) (.refl _)) :
    (p.rig x z).LIso (q.rig x z) (.refl _) := by
  obtain ⟨J,⟨e⟩⟩ := hw.labels
  constructor
  · rw [Iso.refl_hom, ← row_total R B x z e]
    exact Rig.lift_fin_sum _ fun _ _ =>
      ((p.lift_row x z _).replace (Rig.lIso_refl _) h).comp (q.lift_column x z _)
  · rw [Iso.refl_inv, ← row_total R B x z e]
    exact Rig.lift_fin_sum _ fun _ _ =>
      ((q.lift_row x z _).replace (Rig.lIso_refl _) h.symm).comp (p.lift_column x z _)

lemma Boot.lIso_of_aligned (hw : Fixed w) (p : Boot C b B w) (q : Boot D b B w)
    (h : Aligned P s t z) :
    (p.rig (poleTw P) z).LIso (q.rig (poleTw P) z) (.refl _) := by
  apply Boot.lIso_of_one hw
  simpa using (p.one.lIso_flash h).symm.trans (q.one.lIso_flash h)

lemma aligned (ha : ∀ i, ∀ y : PlaceOver (.infinite ()), (P i) y.lab = -s i)
    (ht : t = s + z.val) :
    Aligned P s t z := by
  refine ⟨ha, ?_⟩
  rw [ht, add_sub_cancel_left, posPart_eq_self.mpr z.prop, iarch_eq]
  rfl

lemma aligned_heft (d : Ctrl b.u ℝ) (z : Cut (Ctrl b.u ℝ)) :
    Aligned (heftPole b.u (.infinite ()) d) (-d) (-d + z.val) z :=
  aligned (by simp [heftPole_apply]) rfl

lemma Boot.lIso_heft (hw : Fixed w) (p : Boot C b B w) (q : Boot D b B w)
    (d : Ctrl b.u ℝ) (z : Cut (Ctrl b.u ℝ)) :
    (p.rig (iheft () d) z).LIso (q.rig (iheft () d) z) (.refl _) :=
  Boot.lIso_of_aligned hw p q (aligned_heft d z)

end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
