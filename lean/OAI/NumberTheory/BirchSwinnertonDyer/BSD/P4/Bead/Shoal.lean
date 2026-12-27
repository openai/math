module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PaneSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.TransportMask

/-!
# Pane-prefix calculus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat TopologicalSpace

variable {C : Context} (B : Bead C)
variable {P Q : Width} {g h r : ℝ} {j k : ℕ}

lemma pane_hi (h j) (x : PlaceOver infinity) : (pane h j).hi x.lab = h := by
  simp [pane]

lemma pane_lo (h j) (x : PlaceOver infinity) : (pane h j).lo x.lab = h - j := by
  simp [pane]; ring

lemma pane_room (g h j) (x : PlaceOver infinity) :
    (pane g j).room (pane h j) x.lab = h - g := by
  simp [Pane.room]

lemma total_lab (P) (x : PlaceOver infinity) : totalPole P x.lab = P infinity := by
  rw [totalPole, PlaceOver.lab, Pole.uniform_inl, x.property]

lemma pole_below (hp : P infinity = h) (j) : (pane h j).Below (totalPole P) := by
  intro x _
  rw [pane_hi]
  rw [total_lab, hp]

lemma expandS_crop (hp : P infinity = h) (jk : j ≤ k) :
    B.expandS P h k ≫ B.paneCrop h k j = B.expandS P h j :=
  congrArg Proj.Hom.raw (Pane.read_crop infinity (C.R.binary_sWire B.axis)
    le_rfl (by gcongr) (pole_below hp k))

abbrev hike (h j k) : B.paneObj h j ⟶ B.paneObj h k :=
  ((pane h k).read B.wire (pane h j).τ).raw

lemma hike_self (h j) : B.hike h j j = 𝟙 _ :=
  congrArg Proj.Hom.raw (Pane.read_τ (C.R.binary_sWire B.axis) _)

lemma hike_crop (h i) (jk : j ≤ k) :
    B.hike h i k ≫ B.paneCrop h k j = B.hike h i j := by
  have hb : (pane h k).Below (pane h i).τ := by
    intro x _
    rw [pane_hi, Pane.τ_lab, pane_hi]
  exact congrArg Proj.Hom.raw (Pane.read_crop infinity (C.R.binary_sWire B.axis)
    le_rfl (by gcongr) hb)

lemma hike_lift (hp : P infinity = h) (i) :
    ∃ Q ≥ P, Q infinity = h ∧
      ∃ f : B.paneObj h i ⟶ B.wireSec Q, ∀ j, B.hike h i j = f ≫ B.expandS Q h j := by
  -- choose Q ≥ τ
  classical
  let J : Width := Finsupp.single infinity h +
    Finsupp.single (Pane.aux infinity) (max (-h) (-h+i))
  let Q := P ⊔ J
  have hq : Q infinity = h := by
    simp [Q, hp, J, Pane.ne_aux]
  have le : (pane h i).τ ≤ totalPole Q := by
    apply le_trans _ (Pole.uniform_le.mpr (show J ≤ Q from le_sup_right))
    simp only [J,pane,Pane.band_τ,Pole.uniform_add,Pole.uniform_single,neg_neg,le_refl]
  refine ⟨Q,le_sup_left,hq,(B.wire.go le).raw, fun j => ?_⟩
  exact congrArg Proj.Hom.raw
    (Pane.go_read (C.R.binary_sWire B.axis) (pole_below hq j).fits le).symm

abbrev Stream := LocallyConstant ArchSector B.Move
abbrev current {B : Bead C} (m : B.Move) : B.Stream := LocallyConstant.const _ m

abbrev label (δ : ArchSector) : Label := (ArchSector.toPlace δ).lab

/-- Local fee condition. -/
def Skims (r : ℝ) (u : B.Stream) : Prop := ∀ δ, (u δ).AtFee (label δ) r

namespace Skims

variable {B} {u v : B.Stream}

lemma zero : B.Skims r 0 := fun _ => .zero

lemma mono (hu : B.Skims g u) (le : g ≤ h) : B.Skims h u :=
  fun δ => (hu δ).mono le

lemma one (le : 0 ≤ r) : B.Skims r 1 :=
  fun _ => Motion.AtFee.one.mono le

lemma add (hu : B.Skims r u) (hv : B.Skims r v) : B.Skims r (u+v) :=
  fun δ => (hu δ).add (hv δ)

lemma neg (hu : B.Skims r u) : B.Skims r (-u) :=
  fun δ => (hu δ).neg

lemma mul (hu : B.Skims g u) (hv : B.Skims h v) : B.Skims (g+h) (u*v) :=
  fun δ => (hu δ).mul (hv δ)

lemma sum {I : Type*} (s : Finset I) {f : I → B.Stream}
    (h : ∀ i ∈ s, B.Skims r (f i)) : B.Skims r (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma zsmul (hu : B.Skims r u) (n : ℤ) : B.Skims r (n • u) :=
  fun δ => (hu δ).zsmul _

end Skims

abbrev airmail {D : Type*} (f : LocallyConstant ArchSector D) :=
  f.comap (⟨ArchSector.toPlace.symm, ArchSector.toPlace.symm.continuous⟩)

lemma Skims.allows {B : Bead C} {u : B.Stream} (hu : B.Skims (h-g) u) (j) :
    (pane g j).Allows (pane h j) (airmail u) := by
  refine ⟨le_rfl, fun x _ => ?_⟩
  rw [pane_room]
  have e := hu (ArchSector.toPlace.symm x)
  rw [label, ArchSector.toPlace.apply_symm_apply] at e
  exact e

abbrev skim (g h j) (u : B.Stream) : B.paneObj g j ⟶ B.paneObj h j :=
  ((pane g j).transport (pane h j) (airmail u)).raw

variable {u v : B.Stream}

lemma skim_zero (g h j) : B.skim g h j 0 = 0 :=
  congrArg Proj.Hom.raw
    (Pane.transport_zero (C.R.binary_sWire B.axis) (S := pane g j) (T := pane h j) le_rfl)

lemma skim_one (g j) : B.skim g g j 1 = 𝟙 _ :=
  congrArg Proj.Hom.raw (Pane.transport_one_self (C.R.binary_sWire B.axis) _)

lemma skim_add (hu : B.Skims (h-g) u) (hv : B.Skims (h-g) v) (j) :
    B.skim g h j (u+v) = B.skim g h j u + B.skim g h j v :=
  congrArg Proj.Hom.raw (Pane.transport_add (C.R.binary_sWire B.axis) (hu.allows j) (hv.allows j))

lemma skim_mul (hu : B.Skims (r-h) u) (hv : B.Skims (h-g) v) (j) :
    B.skim g r j (u*v) = B.skim g h j v ≫ B.skim h r j u :=
  congrArg Proj.Hom.raw (Pane.transport_mul (C.R.binary_sWire B.axis) (hu.allows j) (hv.allows j))

lemma skim_neg (hu : B.Skims (h-g) u) (j) :
    B.skim g h j (-u) = - B.skim g h j u :=
  congrArg Proj.Hom.raw (Pane.transport_neg (C.R.binary_sWire B.axis) (hu.allows j))

lemma skim_sum {I : Type*} (s : Finset I) {f : I → B.Stream}
    (hf : ∀ i ∈ s, B.Skims (h-g) (f i)) (j) :
    B.skim g h j (∑ i ∈ s, f i) = ∑ i ∈ s, B.skim g h j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.skim_zero g h j
  | insert _ _ hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    rw [B.skim_add hf.1 (.sum _ hf.2), ih hf.2]

lemma skim_zsmul (hu : B.Skims (h-g) u) (n : ℤ) (j) :
    B.skim g h j (n • u) = n • B.skim g h j u := by
  have e := congrArg ((RawOver.forget _).map)
    (Pane.transport_zsmul (C.R.binary_sWire B.axis) (hu.allows j) n)
  rw [Functor.map_zsmul] at e
  exact e

abbrev tint (φ : LocallyConstant ArchSector ℤ) : B.Stream :=
  φ.map (Int.cast : ℤ → _)

lemma skims_tint (φ) : B.Skims 0 (B.tint φ) := by
  intro δ
  change Motion.AtFee (φ δ : B.Move) _ _
  rw [← zsmul_one]
  exact Motion.AtFee.one.zsmul _

lemma skims_tint_self (h : ℝ) (φ) : B.Skims (h-h) (B.tint φ) := by
  rw [sub_self]; exact B.skims_tint _

lemma skim_tint (h j φ) :
    B.skim h h j (B.tint φ) = B.paneSector h j φ := by
  classical
  induction φ using LC.induction' with
  | indicator U =>
    have e : airmail (B.tint (LC.indicator U (1 : ℤ))) =
        LC.indicator (paneClopen U) (1 : B.Move) := by
      apply LocallyConstant.ext
      intro x
      change (LC.indicator U (1 : ℤ) (ArchSector.toPlace.symm x) : B.Move) = _
      simp [LC.indicator_apply, mem_paneClopen]
    rw [skim, e, paneSector_indicator, one_smul]
    exact congrArg Proj.Hom.raw (Pane.transport_indicator_one (C.R.binary_sWire B.axis)
      _ _)
  | add f z ih ih' =>
    have e : B.tint (f+z) = B.tint f + B.tint z :=
      LocallyConstant.ext fun _ => Int.cast_add ..
    rw [e, B.skim_add (B.skims_tint_self _ _) (B.skims_tint_self _ _), ih, ih', map_add]
  | smul n f ih =>
    have e : B.tint (n • f) = n • B.tint f := LocallyConstant.ext fun δ => by
      change ((n • f δ : ℤ) : B.Move) = n • _
      rw [smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
      rfl
    rw [e, B.skim_zsmul (B.skims_tint_self _ _), ih, map_smul]

lemma skim_crop (hu : B.Skims (h-g) u) (jk : j ≤ k) :
    B.skim g h k u ≫ B.paneCrop h k j =
    B.paneCrop g k j ≫ B.skim g h j u := by
  unfold skim paneCrop
  rw [Pane.crop_move _ (C.R.binary_sWire B.axis) le_rfl,
    Pane.crop_move _ (C.R.binary_sWire B.axis) le_rfl]
  have e (x) : (pane x k).CanMove 0 (pane x j) :=
    Pane.canMove_band _ le_rfl (by gcongr)
  exact congrArg Proj.Hom.raw
    ((Pane.transport_move (C.R.binary_sWire B.axis) (hu.allows k) (e h)).trans
      (Pane.move_transport (C.R.binary_sWire B.axis) (e g) (hu.allows j)).symm)

section
variable {m : B.Move} {e : Pole}

lemma canMove_fee (hp : P infinity = g) (hq : Q infinity = h) (j) :
    (pane g j).CanMove (fee P Q) (pane h j) := by
  rw [Pane.canMove_iff]
  refine ⟨le_rfl,fun x _ => ?_⟩
  rw [pane_room, fee, Pole.sub_apply, total_lab, total_lab, hp, hq]

lemma pays_skims (hp : P infinity = g) (hq : Q infinity = h)
    (pay : B.Pays m P Q) : B.Skims (h-g) (current m) :=
  fun δ => ⟨_,pay,by rw [fee,label,Pole.sub_apply,total_lab,total_lab,hp,hq]⟩

lemma skim_current (ha : m.Admits e) (hm : (pane g j).CanMove e (pane h j)) :
    B.skim g h j (current m) = ((m.repr ha).onPane (pane g j) (pane h j)).raw :=
  congrArg Proj.Hom.raw
    (Pane.transport_eq (C.R.binary_sWire B.axis) _ hm
      (fun _ _ => (Motion.repr_motion m ha).symm))


lemma expand_skim (hp : P infinity = g) (hq : Q infinity = h)
    (pay : B.Pays m P Q) (j) :
    B.expandS P g j ≫ B.skim g h j (current m) = B.ride m P Q ≫ B.expandS Q h j := by
  have hm := canMove_fee hp hq j
  rewrite [B.skim_current pay hm, ride, m.app_eq_repr pay]
  exact congrArg Proj.Hom.raw
    (Sat.read_onPane (C.R.binary_sWire B.axis) (C.R.binary_sWire B.axis) (m.repr pay)
      hm (pole_below hp _) (add_sub_cancel ..).le (pole_below hq j).fits)
end

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type}

/-- Motions fit for descent, individually tame. -/
def steadyRing : Subring B.Move where
  carrier := {m | B.Fit m ∧ TidyMotion C.R.plot (.basic 0) (fun _ : Unit => m)}
  zero_mem' := ⟨.zero, .zero (C.R.tidy_sWire ..) (C.R.tidy_sWire ..)⟩
  add_mem' hm hn := ⟨hm.1.add hn.1, hm.2.add hn.2⟩
  neg_mem' hm := ⟨hm.1.neg, hm.2.neg⟩
  one_mem' := ⟨.one, .one (C.R.tidy_sWire ..)⟩
  mul_mem' hm hn := ⟨hm.1.mul hn.1, hm.2.mul hn.2⟩

lemma tidy_steady (m : B.steadyRing) (u : I → ℝ) :
    TidyMotion C.R.plot (.basic u) (fun _ => m.val) :=
  m.2.2.reindex (fun _ => ()) (.of_same_scale (.const ..) rfl)

abbrev Nice (b : Budget I) {R : Realization} {X Y : I → Raw R.A}
    (f : ∀ i, X i ⟶ Y i) :=
  R.plot.Good b (m := fun i => (Y i).shape) (n := fun i => (X i).shape)
    (fun i => (f i).matrix)

abbrev Runs (b : Budget I) (j : I → ℕ) :=
  ScaledModerate b.v b.T (fun i => j i)

section Uniform

variable {b : Budget I} {j k : I → ℕ}

lemma Runs.width (hj : Runs b j) (h : ℝ) :
    WidthOK b (fun i => (pane h (j i)).τ) := by
  rw [WidthOK.band_iff]
  simpa using hj

lemma Runs.depth (hj : Runs b j) (h : ℝ) :
    WidthOK b (fun i => (pane h (j i)).depth) := by
  rw [WidthOK.pole_iff]
  simpa [pane] using hj

lemma nice_expandS (hp : P infinity = h) (hj : Runs b j) :
    Nice b (fun i => B.expandS P h (j i)) :=
  (C.R.tidy_sWire ..).pane_read (.const ..) (hj.width _)
    (fun _ => (pole_below hp _).fits)

lemma nice_hike (hj : Runs b j) (hk : Runs b k) :
    Nice b (fun i => B.hike h (j i) (k i)) :=
  (C.R.tidy_sWire ..).pane_read (hj.width _) (hk.width _)
    (fun i x _ => by rw [Pane.τ_lab, pane_hi,pane_hi])

lemma nice_paneMask (U : I → Clopens ArchSector) (hj : Runs b j) :
    Nice b (fun i => B.paneMask h (j i) (U i)) :=
  (C.R.tidy_sWire ..).pane_mask (hj.width _)

end Uniform

open Classical

abbrev piece (U : Clopens ArchSector) (m : B.Move) : B.Stream :=
  LC.indicator U m

lemma piece_top (m : B.Move) : B.piece ⊤ m = current m :=
  LC.indicator_top _

lemma skims_piece {U : Clopens ArchSector} {m : B.Move}
    (hm : ∀ x ∈ U, m.AtFee (label x) r) :
    B.Skims r (B.piece U m) := by
  intro δ
  rw [piece, LC.indicator_apply]
  split
  · exact hm _ ‹_›
  · exact .zero

lemma canMove_piece (U : Clopens ArchSector)
    {e : Pole} (hd : ∀ x ∈ U, e (label x) ≤ h - g) (j) :
    (pane g j).CanMove e ((pane h j).trim (paneClopen U)) := by
  have t (x) (hx : x ∈ paneClopen U) : e x.lab ≤ h - g := by
    have t := hd _ (mem_paneClopen.mp hx)
    rwa [label, ArchSector.toPlace.apply_symm_apply] at t
  exact ⟨fun _ hx => hx.1,
    fun x hx => by rw [Pane.trim_hi, pane_hi, pane_hi]; linarith [t x hx.2],
    fun x hx => by
      rw [Pane.trim_lo_lab, ite_eq_left (show x ∈ paneClopen U from hx.2), pane_lo, pane_lo]
      linarith [t x hx.2]⟩

lemma transport_piece (U : Clopens ArchSector) {m : B.Move}
    {e : Pole} (ha : m.Admits e) (hd : ∀ x ∈ U, e (label x) ≤ h - g) (j) :
    (pane g j).transport (pane h j) (airmail (B.piece U m)) =
      (m.repr ha).onPane (pane g j) ((pane h j).trim (paneClopen U)) ≫
        (pane h j).incl B.wire (paneClopen U) := by
  have t : airmail (B.piece U m) = LC.indicator (paneClopen U) m := by
    ext x
    simp [airmail, piece, LC.indicator_apply, mem_paneClopen]
  have hm := canMove_piece U hd j
  rewrite [t, LC.indicator, ← Pane.transport_incl (C.R.binary_sWire B.axis)
    (paneClopen U) (S := pane g j) (T := pane h j) le_rfl (hm.allows ha)]
  congr 1
  exact Pane.transport_eq (C.R.binary_sWire B.axis) _ hm (fun _ _ => (Motion.repr_motion m ha).symm)

lemma nice_piece {b : Budget I} {j : I → ℕ} (hj : Runs b j) (U : I → Clopens ArchSector)
    {m : I → B.Move} (hm : TidyMotion C.R.plot b m)
    {e : I → Pole} (ha : ∀ i, (m i).Admits (e i))
    (he : WidthOK b e) (hd : ∀ i, ∀ x ∈ U i, e i (label x) ≤ h - g) :
    Nice b (fun i => B.skim g h (j i) (B.piece (U i) (m i))) := by
  have hw : Tidy C.R.plot b (fun _ => B.wire) := C.R.tidy_sWire ..
  have hp := (hm.repr hw he ha).onPane hw (hj.width g)
    ((hj.width h).trim (fun i => paneClopen (U i)))
    (fun i => canMove_piece (U i) (hd i) (j i))
  exact (hp.comp (hw.pane_incl (hj.width h))).congr
    (fun i => (B.transport_piece _ (ha i) (hd i) _).symm)

lemma nice_skim {b : Budget I} {j : I → ℕ} (hj : Runs b j)
    {m : I → B.Move} (hm : TidyMotion C.R.plot b m)
    (hp : P infinity = g) (hq : Q infinity = h)
    (pay : ∀ i, B.Pays (m i) P Q) :
    Nice b (fun i => B.skim g h (j i) (current (m i))) := by
  simp_rw [← piece_top B]
  exact B.nice_piece hj _ hm pay (.const ..)
    (fun _ _ _ => by rw [fee,label,Pole.sub_apply,total_lab,total_lab,hp,hq])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
