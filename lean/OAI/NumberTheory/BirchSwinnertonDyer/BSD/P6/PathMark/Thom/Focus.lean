module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Bravo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Language
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Card.Tilt

/-!
# Calibrating a certificate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Dia Cord Crown Rig Slant
open scoped Common.Analytic

variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {k r : ℕ} {d : ℤ}

section

variable {m : ℤ} {T : Dia (VI R)}
variable {t : T.Coda 0} {z : T.Intro (-d)}
variable (s : Certificate r m t z)

private def sprig : Tip s.D where
  coda := s.coda
  pos i := by have := s.rank i; have := s.slope i; omega
  cell := s.crit s.B.star
  deg := by rw [s.deg_crit,Beat.low,ite_eq_left rfl,mul_zero]
  unique i e := by
    obtain ⟨x,rfl⟩ := s.range_crit i (by have := s.rank i; have := s.slope i; omega)
    rw [s.deg_crit,Beat.low] at e
    congr 1
    split at e
    · assumption
    · have := s.B.pos x; omega
  val := s.val

private lemma focus (hk : (k:ℤ)+m = r) (ed : d = 2*m-2)
    (rk : ∀ i, (T.X i).rank = r)
    (deg : ∀ i, 0 ≤ T.deg i ∧ T.deg i ≤ d) :
    Lens k a ha r s.B s.f (sprig s) (s.M ^ m.toNat) := by
  let v : Card s.B s.f k r :=
    ⟨by omega, ed, rk, deg, s.slope, fun i => by have := s.width i; omega,
     s.crit,s.injective_crit,fun i e => s.range_crit i e.symm,s.deg_crit,s.rank_crit,
     sprig s,s.M,s.M_ne_zero,s.L,s.entry⟩
  exact v.lens a ha

private lemma corner_ok (z : T.Intro (-d)) : Corner z (corner z) := by
  rfl

end

variable [Nontrivial R] {m : ℕ}
variable {T : Dia (Bfun R r)}

/-- A form using any sequence representing (via test) the Chern spark. -/
theorem ready_of_certificate (p : Tip T) (y : T.Intro (-d))
    (s : Certificate r m (p.coda.tag (VI.gl R r)) (y.tag (VI.gl R r)))
    (hk : k+m = r) (ed : d = 2*m-2)
    (deg : ∀ i, T.deg i ≤ d)
    (hx : PathConnectedSpace ((QP.spec a ha).pt archQ))
    (leX : (QP.spec a ha).BQ.LE 1)
    {W U : Cord meshQ} {ι π} (seq : W.SeqQ U (unit meshQ) ι π)
    {test} (ht : W.HomQ (((Dia.of (QP.spec a ha)).cordNQ 1).twist m) test)
    (w : ℚ) (cls : w • ht.push seq.cls = ((capture a ha y p).wt m).spark 1 m) :
    ReadyQ a ha s.B (-w) W U ι π test := by
  obtain ⟨pr,e,h,b,-⟩ := airfare k a ha y p m hk ed hx leX
  obtain ⟨g,v,i,j⟩ := (seq.push_eq_cls_iff e (ht.smul w)).mp (by rw [ht.push_smul,h,cls])
  refine bravo k a ha p y s.B s.f (sprig s) _ s.rank s.slope s.fetch (pow_ne_zero _ s.M_ne_zero)
    (focus a ha s (by omega) ed (fun _ => rfl) (fun x => ⟨p.pos x,deg x⟩))
    (corner_ok _) (by omega) ι π test w (g := g ()) v ?_ (i ())
  intro z e
  exact (b (g () z)).trans (by erw [j () z, e, one_smul])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
