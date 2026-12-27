module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Return
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Lite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Network
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Chord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Horizontal concert

Decode at two spare axes using horizontal return, residual
detection, and arithmetic seed. Land on the target by one final
equation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C}

lemma Sheet.cover (p : Sheet W) (t) (x : Wrd W.I) : Coverable (p.rig t x) :=
  Coverable.of_embed ((p.scan x).pm.embed t)

lemma Sheet.Turn.lsm {p q : Sheet W} {t u} (g : p.Turn t q u) (x : Wrd W.I)
    (m : Mono (g.ink x)) (h : (p.rig t x).Represented) :
    (p.rig t x).LSM (q.rig u x) (g.hom x) := by
  rw [← g.ap_ink]
  have := (q.scan x).pm.splitMono h (g.ink x)
  exact Rig.lsm_ap ..

variable [Subsingleton W.α]


variable {m : Msg} {h s : Cut ℝ} {c : ℝ} {i j : W.I} {t : W.T} {d : ℕ}

namespace Cable

variable (a : Cable m h s c) (ne : i ≠ j)

lemma paid_mono (spare : Spare j t) (mass : C.R.b < a.E.val.nu) :
    Mono ((a.paid ne t).ink (m.word i a.z)) := by
  have := (a.route ne).reach_mono spare mass m s (m.word i a.z) (fun k => ne (m.axial i a.z k).symm)
  have := a.prolong_mono ne t (m.word i a.z)
  rw [← Sheet.Turn.ink_trans (((a.route ne).reach m s).turn t) (a.prolong ne t)]
  infer_instance

end Cable

structure Msg.Play (m : Msg) (i : W.I) (s : Cut ℝ) (t : W.T) (c : ℝ) (d : ℕ) : Prop where
  lift : ((wire W).rig t 1).Lift ((m.line i s).rig t (m.word i c)) (m.fax i s t c d)

structure Msg.Thin (m : Msg) (i : W.I) (s : Cut ℝ) (t : W.T) (c : ℝ) (d n : ℕ) : Prop where
  lite : ((wire W).rig t 1).Lite ((m.line i s).rig t (m.word i c)) n (m.fax i s t c d)

lemma Msg.thin_one : m.Thin i s t c d 1 ↔ m.Play i s t c d :=
  ⟨fun x => ⟨x.lite.lift⟩,fun x => ⟨Rig.lite_one.mpr x.lift⟩⟩

lemma Msg.Play.thin (x : m.Play i s t c d) (k : m.Loaded s c d) (n : ℕ) :
    m.Thin i s t c (n*d) n := by
  constructor
  rw [fax_mul k]
  exact x.lift.lite n

/-- Restoring cutoff: cancel after the horizontal equation (lower inertia),
then undo cutoff up to a controlled fee. -/
lemma Cable.land (a : Cable m h s c) (ne : i ≠ j)
    (p : a.Armed d) (spare : Spare j t) (mass : C.R.b < a.E.val.nu)
    (repr : ((m.line i s).rig t (m.word i a.z)).Represented)
    {r} (dvd : m.fare s c a.z ∣ r)
    {n} (x : m.Thin j h t 0 d n) : m.Thin i s t c (r*d) n := by
  have hsm := (a.paid ne t).lsm _ (a.paid_mono ne spare mass) repr
  obtain ⟨g,l,e,-⟩ := m.return_cut i s a.rise t
  have y := x.lite.post (a.lift_left ne t)
  rw [a.balance ne t p,right, ← Category.assoc] at y
  have v := (hsm.lite_of_comp y).post l
  rw [Category.assoc,e, Preadditive.comp_nsmul,Category.comp_id] at v
  obtain ⟨k,rfl⟩ := dvd
  constructor
  rw [Msg.fax_mul p.arrived, mul_comm _ k,mul_smul]
  exact v.nsmul _

namespace Network

variable (n : Network m h C.R.b) (ne : i ≠ j) (k : W.α)

lemma polar (ne : i ≠ j) (p : n.Armed d) (spare : Spare j t) :
    Polar ((wire W).rig t 1) ((m.line j h).rig t (m.word j 0))
      ((m.line i h).rig t (m.word i 0))
      (m.fax j h t 0 d) (m.fax i h t 0 d) (n.probe k) := by

  refine Polar.of_chords (Chord.right (Sheet.cover ..) (n.toUnit.lift_π (m.line i h) i t 0) ?_)
    (fun b => Chord.eq (z := (n.cable b).outRig ne t) (Sheet.cover ..)
      ((n.cable b).lift_left ne t) ((n.cable b).lift_right ne t)
      ((n.cable b).balance ne t (p b)))
    (fun _ x y hx e => n.detect (k := k) (t := t) ne x y ⟨hx,e⟩
      (((n.cable none).route ne).reach_mono spare n.mass m h 1 (by simp)))
  rw [Msg.fax,Category.assoc]
  exact (((Msg.base (m.line i h)).turn t).lift 1).comp
    (n.toUnit.txπ t (m.dials_line i h) (p none).out)


end Network

structure Monitor (m : Msg) (h : Cut ℝ) {t : W.T} (l : Addr ((wire W).rig t 1))
    (k : W.α) (i : W.I) (d : ℕ) (q : Nat.Primes) : Prop where
  spare : Spare i t
  tuned : Tuned l k ((m.line i h).rig t (m.word i 0)) (m.fax i h t 0 d) q

theorem Network.play (n : Network m h C.R.b) (p : n.Armed d) (ne : i ≠ j)
    {l : Addr ((wire W).rig t 1)} {k : W.α} {q}
    (x : Monitor m h l k i d q) (y : Monitor m h l k j d q) :
    m.Play i h t 0 d :=
  ⟨stereo (q := n.ℓ) x.tuned y.tuned (n.polar k ne.symm p x.spare) (n.polar k ne p y.spare)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
