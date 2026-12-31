module

public import OAI.NumberTheory.Langlands.Echo

/-!
# Shared packets; matrices of lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

namespace Hull

variable (q : Hull)

/-- Packets referred to D wires. -/
abbrev PP := Pkt q.N PIT.Grade

abbrev pE (a : q.PP) : Pkt q.NE PIT.Grade :=
  ⟨a.idx, fun j => ⟨(a.term j).g, (a.term j).aux⟩⟩

abbrev pA (a : q.PP) (i : q.I) : Pkt q.NA PIT.Grade :=
  ⟨a.idx, fun j => ⟨(a.term j).g, q.each (a.term j).aux i⟩⟩

end Hull

namespace Fleet

variable (q : Fleet) (w : Height)

abbrev DMat (a b : q.PP) := Mat q.gearD q.D.B.A a b

abbrev AMat (a b : q.PP) :=
  ∀ i, Mat (q.gearA i) q.A.B.A (q.pA a i) (q.pA b i)

abbrev EMat (a b : q.PP) :=
  Mat q.R (q.E.eye w).active (q.pE a) (q.pE b)

variable {a b : q.PP}

def Clean (f : q.DMat a b) :=
  ∀ j k, (q.ink w).Legal (f.at j k)

def EchoM (f : q.DMat a b) (g : q.AMat a b) :=
  ∀ j k, q.Echo w (f.at j k) (fun i => (g i).at j k)

def NearM (c d : q.EMat w a b) :=
  ∀ j k, q.Near w (c.at j k) (d.at j k)

def LiftDM (f : q.DMat a b) (c : q.EMat w a b) :=
  ∀ j k, q.LiftD w (f.at j k) (c.at j k)

def LiftAM (f : q.AMat a b) (c : q.EMat w a b) :=
  ∀ j k, q.LiftA w (X := (a.term j).aux) (Y := (b.term k).aux)
    (fun i => (f i).at j k) (c.at j k)

lemma hasAM (a b : q.PP) (g : q.AMat a b) :
    ∃ c : q.EMat w a b, q.LiftAM w g c := by
  choose u h using fun j k =>
    q.hasA w (g := (b.term k).g - (a.term j).g)
      (a.term j).aux (b.term k).aux (fun i => (g i).at j k)
  exact ⟨u,h⟩

lemma nearM_refl (a b : q.PP) (c : q.EMat w a b) : q.NearM w c c :=
  fun _ _ => (q.veil w).refl _

variable {q w} {f : q.DMat a b} {g g' : q.AMat a b} {c d t : q.EMat w a b}

lemma Clean.exists_lift (p : q.Clean w f) :
    ∃ c, q.LiftDM w f c := by
  choose u h using fun j k => q.hasD w (p j k)
  exact ⟨u,h⟩

lemma LiftDM.clean (p : q.LiftDM w f c) : q.Clean w f :=
  fun j k => (p j k).legal

lemma EchoM.clean (p : q.EchoM w f g) : q.Clean w f :=
  fun j k => (p j k).legal

lemma NearM.symm (p : q.NearM w c d) : q.NearM w d c :=
  fun j k => (p j k).symm

lemma NearM.trans (p : q.NearM w c d) (h : q.NearM w d t) : q.NearM w c t :=
  fun j k => (p j k).trans (h j k)

lemma LiftDM.near (p : q.LiftDM w f c) (h : q.LiftDM w f d) : q.NearM w c d :=
  fun j k => (p j k).near (h j k)

open Filter

lemma LiftAM.near (p : q.LiftAM w g c) (h : q.LiftAM w g d) : q.NearM w c d :=
  fun j k => (p j k).near (h j k)

lemma LiftAM.near_ae (p : q.LiftAM w g c) (h : q.LiftAM w g' d)
    (e : ∀ᶠ i in q.U.f, g i = g' i) : q.NearM w c d :=
  fun j k => (p j k).near_ae (h j k) (e.mono fun _ ei => by rw [ei])

lemma EchoM.near (p : q.EchoM w f g) (d₁ : q.LiftDM w f c) (a₁ : q.LiftAM w g d) :
    q.NearM w c d :=
  fun j k => (p j k).near (d₁ j k) (a₁ j k)

lemma LiftDM.echo (d₁ : q.LiftDM w f c) (a₁ : q.LiftAM w g d) (p : q.NearM w c d) :
    q.EchoM w f g :=
  fun j k => ⟨_,_,d₁ j k,a₁ j k,p j k⟩

lemma EchoM.ae (p : q.EchoM w f g) (e : ∀ᶠ i in q.U.f, g i = g' i) :
    q.EchoM w f g' :=
  fun j k => (p j k).ae (e.mono fun _ ei => by rw [ei])

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
