module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Pod
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Worn
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Dyad
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Refit
import OAI.NumberTheory.Langlands.LatticeModifications.Posture.Pen
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp

/-!
# Earning a cabin fare

Reading at a single badge exactly gives the signed test of an endorsed
motion in that office.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

variable {i : I} {s : Station I} {o : Office M D}
variable {q : Motion M n}
variable {Y : Fin n → I → Tokens} {f : ∀ j, Op (Y j) (ped q)}
variable {B : Kite.Provider M}

lemma BadgeCube.worn {width : Vtx n → Qty} {base m A}
    (b : BadgeCube s width q base m A) (v) :
    Payroll.Worn s (width v) m (A v) :=
  ⟨b.foot v,b.open_ v⟩

lemma BadgeCube.auth {width : Vtx n → Qty} {base m A}
    (b : BadgeCube s width q base m A) (w : Wealth M) (v)
    (white : s.F.White (width v)) :
    Auth s (A v) (fun i => Office.file M i (A v i)) :=
  w.file ((b.foot v).width.le.mono (fun _ => le_trans white.nonneg))

private lemma decode {x y : Atom (M.N i) Grade} {g k : Grade}
    (a : g = x.g) (b : k = y.g) {h}
    {f : (M.bench i).Arr x.aux ((M.R i).v h ⊗ₒ y.aux)}
    {t : Ent (M.R i) (M.bench i).A x y} (e : h = y.g - x.g)
    (c : t = (Car.mk (f ≫ₐ (M.bench i).F.map (tBraid _ _).hom)).regrade e) :
    Posture.Writes ⟨a,.refl _⟩ ⟨b,.refl _⟩ f t := by
  subst g k
  exact Posture.writes_refl e c

private lemma ride (o : Office M D) (v w) (g : Edge v w) (base : Grade)
    {Y : I → Tokens} (f : Op Y (ped q)) {A B : Tokens}
    (a : deg A = base + (q i).gain v) (b : deg B = base + (q i).gain w)
    (e : deg (Y i) = (q i).gain w - (q i).gain v)
    (c : (q i).act (o.mask i) g.le = (f.asCar i).regrade e) :
    f.spin o.lamp i A B ≫ₐ
      (o.lamp i).eval.map (Posture.iso (x := seat (q i) base w) ⟨b,.refl _⟩ (M.R i)).hom =
    (o.lamp i).eval.map (Posture.iso (x := seat (q i) base v) ⟨a,.refl _⟩ (M.R i)).hom ≫ₐ
      (o.lamp i).eye.map (leg (q i) base (o.mask i) v w g).eval := by
  let x : Posture (seat (q i) base v) (deg A) (q i).ped := ⟨a,.refl _⟩
  let y : Posture (seat (q i) base w) (deg B) (q i).ped := ⟨b,.refl _⟩
  let t := leg (q i) base (o.mask i) v w g
  have writes : x.Writes y (h := deg (Y i)) (f.val i) t := by
    refine decode a b (e.trans (add_sub_add_left_eq_sub ..).symm) ?_
    unfold t leg Hop.walk
    rw [c,Car.regrade_regrade]
    rfl
  have d : f.act i A B = x.read y t := by
    rw [writes.read,Op.act, Machine.bookMul writes.gain]
    rfl
  rw [Op.spin,d,Posture.read]
  change (o.lamp i).eye.map _ ≫ₐ (o.lamp i).eye.map ((M.bench i).F.map (y.iso (M.R i)).hom) =
    (o.lamp i).eye.map ((M.bench i).F.map (x.iso (M.R i)).hom) ≫ₐ (o.lamp i).eye.map t.eval
  rw [← Bench.Eye.map_seq, ← Bench.Eye.map_seq]
  simp [← AF.map_seq]

private theorem of_checks {width : Vtx n → Qty} {yaw : Vtx n → D} {k} {need}
    (anchor : Anchor s o.lamp B) (ex : Executes s q o.toViewer f)
    (white : ∀ v, need v → s.F.White (width v))
    (checks : Payroll.Checks s (width ⊥) (fun v => o.duo.hi (yaw v))
      (fun v => o.duo.lo (yaw v)) f need k) :
    Fare o s width yaw q k := by
  intro base m A badge
  let r i v := Office.file M i (A v i)
  have d := Payroll.tiny_tooth (f := f) (r := r) need
    (badge.worn ⊥).peg (badge.worn ⊤).peg
    (fun v h => badge.auth anchor.wealth v (white v h))
    (by
      filter_upwards [badge.anchored, ex] with i a e v w g
      rw [a v,a w,(e v w g).choose, add_assoc, add_sub_cancel]) k
    (fun h => checks _ _ (badge.worn ⊥) h _)
  apply Tendsto.congr' _ d
  filter_upwards [badge.anchored, ex] with i a e
  let y := pod o (q i) (base i) yaw
  let x : Arena (o.lamp i).C n := {
    obj v := (o.lamp i).eval (M.V i (A v i) ⊗ₒ (q i).ped)
    edge v w g := (f g.step.choose).spin o.lamp i _ _
    hi v := (o.duo.hi (yaw v)).signedWr i _ (r i v) _
    lo v := (o.duo.lo (yaw v)).signedWr i _ (r i v) _ }

  let t := seat (q i) (base i)
  let u (v) : Posture (t v) (deg (A v i)) (q i).ped := ⟨a v,.refl _⟩
  let via v : IsoA (x.obj v) (y.obj v) :=
    (o.lamp i).eval.iso ((u v).iso (M.R i))
  have cut v (P : Plate o.lamp) :
      (via v).hom.push (P.signedWr i _ (r i v) _) =
      P.atom i (t v) (Office.file M i (word (t v))) := by
    have h : word (t v) = A v i := by
      change undeg (_+_) = _
      rw [← a]
      simp
    rw [h]
    exact (P.atom_posture (anchor.full i).bright (u v) _).symm
  let c : x.Refit y := {
    via := via
    high v := cut _ _
    low v := cut _ _
    edge v w g :=
      ride o v w g (base i) _ (a v) (a w) _ (e v w g).choose_spec }
  exact congrArg (· / s.unit m i) ((o.lamp i).film.iso (c.transport k).1.some)

def HasId (o : Office M D) (s : Station I) (q : Motion M n) :=
  ∀ᶠ i in s.U.f, ∀ v, (q i).walk (o.mask i) (le_refl v) = Ent.id _ _ _

private lemma decode_id (q : Motion M n) (f : ∀ j, Op (Y j) (ped q)) (v) :
    ∃ e, Ent.id (M.R i) (M.bench i).A ((q i).atV v) =
      ((Band.ops f 0).asCar i).regrade e := by
  obtain ⟨e,h⟩ := Payroll.writes_zero (i := i) (q := q) f v
  unfold Posture.write at h
  refine ⟨_, h.symm.trans (congrArg (fun t => Car.regrade t _) ?_)⟩
  simp [Posture.writeCar,Posture.refl,Op.asCar]
  rfl

lemma band_executes (id : HasId o s q) (ex : Executes s q o.toViewer f) :
    Executes s (band q) o.toViewer (Band.ops f) := by
  filter_upwards [id,ex] with i hi ei v w g
  change ∃ h, (q i).walk (o.mask i)
    (show Fin.tail v ≤ Fin.tail w from fun _ => g.le _) =
    ((Band.ops f g.step.choose).asCar i).regrade h
  obtain ⟨p,_,_,k⟩ | ⟨d,p,_⟩ := Payroll.split_edge g
  · rw [p]
    have d {a b} (e : a = b) (u : a ≤ b) :
        ∃ h, (q i).walk (o.mask i) u = ((Band.ops f 0).asCar i).regrade h := by
      subst b
      rw [hi]
      exact decode_id ..
    exact d k _
  · rw [p]
    exact ei _ _ d

variable [AddCommGroup D] {h : Heading D ι} {fee : Entry I D}

theorem fare_of_endorsed (ward : Ward s o.duo h B)
    (endorsed : Endorsed s s.Open o.toViewer o.duo h fee q) {x b}
    (live : ∀ v : Vtx n, h.live (x + level v • fee.width) (b + level v • fee.yaw))
    (k) :
    Fare o s (fun v => x + level v • fee.width) (fun v => b + level v • fee.yaw) q k := by
  obtain ⟨Y,_,_,_,f,ex,runs⟩ := endorsed
  have wh v := ward.rates.white (ward.rates.zone (live v))
  refine of_checks (need := fun _ => True) ward.toAnchor ex (fun v _ => wh v) ?_
  refine Payroll.checks (wh _) ?_
  simpa [level] using runs.cube x b live

theorem fare_of_late (ward : Ward s o.duo h B) {d x b}
    (id : HasId o s q)
    (wash : Band.Washes s s.Open o.toViewer o.duo fee q d x b)
    (live : Band.Covers h.live n d x b fee.width fee.yaw)
    {k} (hk : 3 ≤ k) :
    Fare o s (fun v => x + Band.steps v • fee.width)
      (Band.yaw d b fee.yaw) (band q) k := by
  obtain ⟨Y,_,f,ex,late⟩ := wash
  refine of_checks (need := Band.Away) ward.toAnchor (band_executes id ex)
    (fun v hv => ward.rates.white (ward.rates.zone (live v hv))) ?_
  simpa [Band.steps,level,Fin.tail] using Payroll.late_checks late hk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
