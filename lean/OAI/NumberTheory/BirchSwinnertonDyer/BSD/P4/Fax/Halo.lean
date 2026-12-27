module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Stripes of integral turns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat



section
variable {I C : Type*} [Finite I] [LinearOrder I] [Category* C] [Abelian C]
  {X Y Z : Chart I ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z}

private abbrev K := Functor.const Unit (C := Chart I ⥤ C)

omit [Finite I] [LinearOrder I] in
private lemma stripe_const (h : IsSES f g) : IsSES (K.map f) (K.map g) :=
  .of_app (fun _ => h)

private lemma stripe_pair (h : IsSES f g) :
    ExactPair ((sections I C).map f) ((sections I C).map g) :=
  (stripe_const h).exact_Γ ()

end

namespace Page.Turn

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  {ℓ : Nat.Primes} {S : Sense R ℓ I}
  {t u} {p q v : Page S} (a : p.Turn t q u) (b : q.Turn u v u)

lemma stripe (s : QSlot.Stripe t u p.ps q.ps v.ps) (x)
    (reg : QSlot.Regular (S.X x) v.ps) :
    Mono (a.hom x) ∧ ExactPair (a.hom x) (b.hom x) := by
  have h : IsSES (a.step x).hom (b.step x).hom := s.ses reg
  have := h.mono
  exact ⟨by unfold hom; infer_instance,stripe_pair h⟩

end Page.Turn

variable {C : Context} {W : WX C}

namespace Sheet

abbrev Lit (p : Sheet W) (t : W.T) (x) :=
  ((p.tray x).box t).Sound

variable {p q r : Sheet W} {t u : W.T} {x : Wrd W.I}

lemma Lit.repr (s : p.Lit t x) : (p.rig t x).Represented :=
  (p.scan x).pm.repr s.conc

lemma Lit.split (s : p.Lit t x) {U} (f : U ⟶ (p.rig t x).rep) (h : Epi f) :
    IsSplitEpi f := by
  have : Projective (p.rig t x).rep := (p.scan x).pm.projective s.conc
  exact IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) f,Projective.factorThru_comp ..⟩

lemma inject {U : Seen C.R W.b W.B} {u : Rig (saw ..) U} (h : u.Represented)
    (p : Sheet W) (t : W.T) (x : Wrd W.I) :
    Function.Injective (u.ap (p.rig t x)) := by
  apply Rig.ap_injective_of
  intro f g e
  obtain ⟨A,v,m⟩ := (p.scan x).pm.embed t
  rw [← cancel_mono v]
  exact injective_map_represented (F := saw C.R W.b W.B) h ⟨_,⟨.refl _⟩⟩ (by rw [Functor.map_comp,Functor.map_comp,e])

namespace Turn

variable (a : p.Turn t q u)

lemma iso_lift (h : IsIso (a.ink x)) :
    IsIso (a.hom x) ∧ (p.rig t x).LSE (q.rig u x) (a.hom x) := by
  rw [← a.ap_ink]
  exact ⟨by unfold Rig.ap; infer_instance,Rig.lse_ap ..⟩

lemma iso_sense (h : IsIso (a.ink x)) (v : W.Probe) :
    IsIso ((a.sense v).hom x) := by
  have := (a.iso_lift h).1
  exact inferInstanceAs (IsIso ((Pi.eval _ v).map (a.hom x)))

lemma lsm_lit (m : Mono (a.ink x)) (s : p.Lit t x) :
    (p.rig t x).LSM (q.rig u x) (a.hom x) := by
  rw [← a.ap_ink]
  have := (q.scan x).pm.splitMono s.repr (a.ink x)
  exact Rig.lsm_ap ..

variable (b : q.Turn u r u) (e : QSlot.Stripe t u p.ps q.ps r.ps)
include e

private lemma cycle (x) :
    IsSES (a.step x).hom (b.step x).hom :=
  e.ses (r.solid x).reg

lemma stripe (x) : ExactPair (a.ink x) (b.ink x) := stripe_pair (a.cycle b e x)

lemma stripe_sense (x) (v : W.Probe) :
    ExactPair ((a.sense v).hom x) ((b.sense v).hom x) :=
  ((a.sense v).stripe (b.sense v) (e.map _) x ((r.solid x).regSense v)).2

include a in
lemma lse_lit (s : p.Lit t x) (z : r.Lit u x) :
    (q.rig u x).LSE (r.rig u x) (b.hom x) := by
  rw [← b.ap_ink]
  have := z.split (b.ink x) ((stripe_const (a.cycle b e x)).ses_Γ (d := ()) s.conc).epi
  exact Rig.lse_ap ..

/-- Pull a lifted column through a tail. -/
lemma mend {U} {w : Rig (saw C.R W.b W.B) U} (rep : w.Represented)
    {f} (lift : w.Lift (q.rig u x) f) (z : f ≫ b.hom x = 0) :
    ∃ g, w.Lift (p.rig t x) g ∧ g ≫ a.hom x = f := by
  obtain ⟨f,rfl⟩ := lift
  have z : f ≫ b.ink x = 0 := r.inject rep u x (by
    rw [Rig.ap_comp w (q.rig u x),b.ap_ink,z,Rig.ap_zero])
  have := a.stripe_mono r e x
  refine ⟨_,w.lift_ap _ ((a.stripe b e x).lift f z),?_⟩
  rw [← a.ap_ink, ← Rig.ap_comp, ExactPair.lift_f]

end Turn
end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
