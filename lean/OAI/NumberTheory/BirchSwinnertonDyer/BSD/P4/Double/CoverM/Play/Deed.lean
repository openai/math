module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Play.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Rise.Rise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DoubleSharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SensorFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Height

/-!
# The auxiliary summand H

The quotient for an interval in the spare axis. Integrally
this is a split quotient of the two Tate wires by reading at a long
marker, at arbitrary (controlled, sufficient) width here. At sensors
we use the identification as band restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Play

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short Germ BSD.Bound

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {Z : α → AxBlock ℝ Unit}

/-- Width on z. -/
structure Level (R : Realization) (b : Budget α) where
  val : Ctrl b.u ℝ
  lin : Lin b.u val
  tall (i) : R.b/2 ≤ val i

def floor (R : Realization) (b : Budget α) : Level R b :=
  ⟨Ctrl.const _ (R.b/2), .const .., fun _ => le_rfl⟩

omit [R.World] in
lemma Level.nonneg (h : Level R b) (i) : 0 ≤ h.val i :=
  (half_pos R.b_pos).le.trans (h.tall i)

abbrev Level.width (h : Level R b) : OTb b Unit :=
  iheft () h.val

def Level.long (h : Level R b) : Cut (Ctrl b.u ℝ) :=
  ⟨h.val + (floor R b).val, fun i => add_nonneg (h.nonneg i) ((floor R b).nonneg i)⟩

omit [R.World] in
private lemma Level.poly (h : Level R b) {u : Cut (Ctrl b.u ℝ)} (e : u ≤ h.long)
    {a : α → ℝ} (d : ℝ) (dpos : 0 < d) (hd : ∀ i, d ≤ Real.exp (a i)) :
    Poly b.u (fun i => u.val i / Real.exp (a i)) := by
  have l : Poly b.u h.long.val := h.lin.poly.add (floor R b).lin.poly
  refine (l.mul (.const _ d⁻¹)).of_le fun i => ?_
  rw [← div_eq_mul_inv]
  rw [abs_of_nonneg (div_nonneg (u.property i) (Real.exp_pos _).le)]
  exact (div_le_div₀ (h.long.property i) (e i) dpos (hd i)).trans (le_abs_self _)

/-- A window, on a spare axis. -/
structure Deed (P : Stage N) (b : Budget α) (Z : α → AxBlock ℝ Unit)
    extends P.Window α, Seat N b Z

namespace Deed

variable (D : Deed P b Z)

lemma loDir : Direct N.catalog b Z (Rise.word D.lo) :=
  ⟨ModelPlan.Valid.ins D.light D.allow P.positive (fun _ => ()) D.lin_lo⟩

lemma hiDir : Direct N.catalog b Z (Rise.word D.hi) :=
  ⟨ModelPlan.Valid.ins D.light D.allow P.positive (fun _ => ()) D.lin_hi⟩

lemma feeL (i) : D.loDir.cost i ≤ R.b/2 := by
  change (C _ _).margin _ _ ≤ _
  rw [C, WW.margin_ins, ite_eq_left rfl, D.exp_lo]
  exact (mul_le_mul_of_nonneg_left ((D.lr i).le.trans (D.rd i)) (N.cost_nonneg plus)).trans P.fee'

lemma feeH (i) : D.hiDir.cost i ≤ R.b/2 := by
  change (C _ _).margin _ _ ≤ _
  rw [C, WW.margin_ins, ite_eq_left rfl, D.exp_hi]
  exact (mul_le_mul_of_nonneg_left (D.rd i) (N.cost_nonneg plus)).trans P.fee'

lemma rise : D.lo ≤ D.hi := fun i => (D.lo_lt i).le

abbrev band (s : Sonde R b Z) : Cut (STw s.p Unit) :=
  LegTwist.legCut () ⟨Leg.band (D.lo s.i) (D.hi s.i), Leg.band_nonneg.mpr (D.rise s.i)⟩

abbrev slot (s : Sonde R b Z) :=
  s.sense.slot (Rise.word D.hi s.i) [D.band s]

variable (h : Level R b)

lemma rateL {u} (e : u ≤ h.long) :
    Poly b.u (fun i => u.val i / Real.exp (D.lo i)) :=
  h.poly e P.a P.a_pos (fun i => by simpa using D.al i)

lemma rateH {u} (e : u ≤ h.long) :
    Poly b.u (fun i => u.val i / Real.exp (D.hi i)) :=
  h.poly e P.a P.a_pos (fun i => by simpa using (D.al i).trans (D.lr i).le)

lemma paidL : D.loDir.cost ≤ h.width.width () := by
  rw [Level.width,width_iheft]
  exact fun i => (D.feeL i).trans (h.tall i)

lemma paidH : D.hiDir.cost ≤ h.width.width () := by
  rw [Level.width,width_iheft]
  exact fun i => (D.feeH i).trans (h.tall i)

abbrev lower := Wire R Z (Rise.word D.lo) h.width
abbrev upper := Wire R Z (Rise.word D.hi) h.width

abbrev lowerRig := D.loDir.wire h.width
abbrev upperRig := D.hiDir.wire h.width

abbrev H : Seen R b Z :=
  fun s => (Γ (D.slot s)).obj (plate s h.width)

abbrev step : D.lower h ⟶ D.upper h :=
  Rise.wire R Z D.rise h.width

def strip : D.upper h ⟶ D.H h :=
  fun s => (Γmap (s.sense.res _ (s.sense.restr_nil _))).app _

lemma ses (s : Sonde R b Z) : IsSES (D.step h s) (D.strip h s) := by
  have r : QSlot.Reg (s.sense.slot (Rise.word D.hi s.i) []) (D.band s) :=
    (s.sense.regular_forest (leg := true) _ (P2.Forest.mark (.leg _ rfl))).head
  rw [strip,Sense.res,QSlot.res_cons_pi]
  exact ((WOp.sharp_cutoff () (D.rise s.i)).gains .glob).ses r
    ((D.loDir.hot (D.paidL h)).lit s)

lemma lsm : (D.lowerRig h).LSM (D.upperRig h) (D.step h) :=
  Rise.lsm D.rise D.loDir D.hiDir (D.rateL h le_rfl) (D.paidL h) (by
    rw [Level.width,width_iheft]
    exact add_le_add le_rfl D.feeL)

lemma create :
    ∃ r, Layer (D.lowerRig h) (D.upperRig h) r (D.step h) (D.strip h) ∧ r.Represented :=
  Layer.create (D.loDir.wire_repr (D.paidL h)) (D.hiDir.wire_repr (D.paidH h))
    (D.lsm h) (((Pi.shortExact_iff (.mk _ _ (funext fun s => (D.ses h s).zero))).mpr
      (fun s => (D.ses h s).shortExact)).ses)

def rig : Rig (saw R b Z) (D.H h) :=
  (D.create h).choose

lemma layer : Layer (D.lowerRig h) (D.upperRig h) (D.rig h) (D.step h) (D.strip h) :=
  (D.create h).choose_spec.1

lemma repr : (D.rig h).Represented :=
  (D.create h).choose_spec.2

lemma into_marker :
    ∃ f, (D.rig h).LSM (D.hiDir.pin h.width h.long) f := by
  obtain ⟨f,l,e⟩ := (D.layer h).lse.exists_sec
  have s : (D.rig h).LSM (D.upperRig h) f := ⟨l,_,(D.layer h).lse.lift,e⟩
  exact ⟨_, s.comp (D.hiDir.lsm (D.paidH h) (by
    rw [Level.width,width_iheft]
    exact add_le_add le_rfl D.feeH))⟩

abbrev risePin (u) := Rise.pin R Z D.rise h.width u

lemma pin_iso {u} (e : u ≤ h.long) : IsIso (D.risePin h u) := by
  obtain ⟨l,r⟩ := Rise.pin_iso D.rise D.loDir D.hiDir (D.rateL h e) h.width
  have := l.split
  have := r.split
  exact isIso_of_mono_of_epi _

/-- The band summand is insensitive to height (as the change of
height piece is an arch marker, on which transition is invertible). -/
lemma shift :
    ∃ f, (D.rig (floor R b)).LIso (D.rig h) f := by
  let k := floor R b
  let u : Cut (Ctrl b.u ℝ) := ⟨h.val-k.val,sub_nonneg.mpr h.tall⟩
  have e : u ≤ h.long := fun i =>
    (sub_le_self _ (k.nonneg i)).trans (le_add_of_nonneg_right (k.nonneg i))
  have := D.pin_iso h e
  have l := (Rise.pin_iso D.rise D.loDir D.hiDir (D.rateL h e) h.width).1
  have g : Advance k.width h.width u :=
    ⟨by rw [Level.width,Level.width,iheft_eq,iheft_eq,iarch_eq,val_archMark,← map_add]
        exact congrArg _ (add_sub_cancel k.val h.val)⟩
  refine (D.layer k).slider (D.layer h)
    (advance D.loDir g (D.paidL k)) (advance D.hiDir g (D.paidH k))
    (e := asIso (D.risePin h u)) ⟨l.lift, l.lift_of_comp ?_⟩ ?_
    (Rise.read_pin ..).symm
  · change Rig.Lift _ _ (inv (D.risePin h u) ≫ D.risePin h u)
    rw [IsIso.inv_hom_id]
    exact Rig.lift_id _
  · let t := ShelfSpot.step R Z (ShelfSpot.bar_cut g.add).first
    exact (Rise.vote R Z D.rise .nil k.width).step (Rise.vote R Z D.rise .nil h.width) t t

lemma poly_l : Poly b.u D.l :=
  (Poly.const _ P.d).of_le fun i => by
    rw [abs_of_pos (D.l_pos i)]
    exact (D.lr i).le.trans ((D.rd i).trans (le_abs_self _))

lemma poly_r : Poly b.u D.r :=
  (Poly.const _ P.d).of_le fun i => by
    rw [abs_of_pos (D.r_pos i)]
    exact (D.rd i).trans (le_abs_self _)

def threshold : Cut (Ctrl b.u ℝ) :=
  ⟨h.val + ⟨D.l,D.poly_l.expLin⟩,
    fun i => add_nonneg (h.nonneg i) (D.l_pos i).le⟩

def delta : Cut (Ctrl b.u ℝ) :=
  ⟨⟨D.r,D.poly_r.expLin⟩ - ⟨D.l,D.poly_l.expLin⟩,
    fun i => sub_nonneg.mpr (D.lr i).le⟩

lemma delta_le : D.delta ≤ h.long := fun i =>
  (sub_le_self _ (D.l_pos i).le).trans <| (D.rd i).trans <| P.cap'.trans <|
    le_add_of_nonneg_left (h.nonneg i)

def tail : OTb b Unit := h.width - (iarch () (D.threshold h)).val

/-- At sensors, the summand amounts to a marker of duration
the physical length of the window. -/
lemma sensed :
    Nonempty (D.H h ≅ Pin R Z (Rise.word D.hi) (D.tail h) D.delta) := by
  let u := D.threshold h
  have e : u ≤ h.long := fun i =>
    add_le_add le_rfl ((D.lr i).le.trans ((D.rd i).trans P.cap'))
  have f : Advance (D.tail h) h.width u := ⟨sub_add_cancel ..⟩
  have c : IsIso (D.step h ≫ Germ.read R Z (Rise.word D.hi) h.width u) := by
    have : IsIso (Germ.read R Z (Rise.word D.lo) h.width u) :=
      critical (fun i => by rw [Level.width,width_iheft,D.exp_lo]; rfl)
    have : IsIso (Rise.pin R Z D.rise h.width u) := D.pin_iso h e
    rw [step,← Rise.read_pin]
    infer_instance
  have : IsIso (Germ.read R Z (Rise.word D.hi) (D.tail h) D.delta) :=
    critical (fun i => by
      rw [tail,width_sub,Level.width,width_iheft,D.exp_hi]
      change h.val i - (h.val i + D.l i) + D.r i = D.r i - D.l i
      abel)
  exact ⟨(leftover (D.layer h).ses (f.exact R Z (Rise.word D.hi)) c).some ≪≫
    asIso (Germ.read _ _ _ _ _)⟩

variable {β : Type} {b' : Budget β}

def pull (f : β → α) (light : b'.Light) : Deed P b' (Z ∘ f) :=
  ⟨D.toWindow.pull f, D.toSeat.reindex f light⟩

/-- Compatibility of band quotient rig with reindexing (we need it
at the standard height only). -/
lemma pull_floor (f : β → α) (light : b'.Light) (e : (b.comp f).LinLe b') :
    ((D.rig (floor R b)).pull f e.le).LIso ((D.pull f light).rig (floor R b')) (.refl _) :=
  change_layer ((D.layer _).lse.pull f e.le) ((D.pull f light).layer _).lse
    (N.catalog.lIso_seat_pull (P := .nil) f e D.hiDir.slot (D.pull f light).hiDir.slot _)
    _ ((Category.id_comp _).trans (Category.comp_id _).symm)

private lemma rise_trans {l m r : α → ℝ} (e : l ≤ m) (e' : m ≤ r) (x : OTb b Unit) :
    Rise.wire R Z (e.trans e') x = Rise.wire R Z e x ≫ Rise.wire R Z e' x := by
  have a {l m : α → ℝ} (e : l ≤ m) :=
    (Rise.vote R Z e .nil x).evidence (K := ArchKeys ∅) (by simp [Rise.op,ArchKeys])
  exact (a (e.trans e')).eq ((a e).comp (a e')) (openOn_empty R Z .nil).accurate
    (by simp [Rise.op])

/-- Split a window into two sub-windows. -/
lemma split (E F : Deed P b Z) (e : D.l = E.l) (f : E.r = F.l) (g : F.r = D.r) :
    ∃ p q a b, (D.rig h).Lift (E.rig h) p ∧ (E.rig h).Lift (D.rig h) q ∧
      (D.rig h).Lift (F.rig h) a ∧ (F.rig h).Lift (D.rig h) b ∧
      p ≫ q + a ≫ b = 𝟙 _ := by
  have s := D.layer h
  have t := E.layer h
  have u := F.layer h
  have l := E.rise
  have r := F.rise
  rcases D with ⟨⟨_,_,_,_,_⟩,_⟩
  rcases E with ⟨⟨_,_,_,_,_⟩,_⟩
  rcases F with ⟨⟨_,_,_,_,_⟩,_⟩
  cases e
  cases f
  cases g
  exact s.flag t u (rise_trans l r _)

end Deed

section
variable {Z : α × ℕ → AxBlock ℝ Unit}
variable (D : Deed P b.bump Z)

theorem Deed.retract :
    ∃ f, (D.rig (floor R b.bump)).LSM (Rig.unit R b.bump Z) f := by
  let h := floor R b.bump
  have s : Stamp 1 (D.hiDir.pin h.width h.long) :=
    stamp D.allow _ (D.rateH h le_rfl) (fun i => by
      rw [Nat.cast_one,one_mul]; exact add_halves _)
  obtain ⟨f,l⟩ := D.into_marker h
  obtain ⟨g,m⟩ := s.one rfl
  exact ⟨_, l.comp m⟩

/-- Integral retraction into unit; the whole interval's summand
repeated k times makes up the unit at sensors (via the length
of the marker, and repetition for markers). -/
theorem Deed.copies (whole : D.toWindow = P.whole _) (s : Sonde R b.bump Z) :
    Nonempty ((⨁ fun _ : Fin P.k => D.H (floor R b.bump) s) ≅ vunit _) := by
  let h := floor R b.bump
  have k : Stamp P.k (D.hiDir.pin (D.tail h) D.delta) :=
    stamp D.allow _ (D.rateH h (D.delta_le h)) (fun i => by
      change (P.k : ℝ) * (D.r i - D.l i) = _
      rw [whole]
      change (P.k : ℝ) * (P.d-P.a) = _
      rw [P.reach',mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr P.k_pos.ne')])
  exact ⟨biproduct.mapIso (fun _ => Pi.isoApp (D.sensed h).some s) ≪≫ (k.power s).some⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Play
