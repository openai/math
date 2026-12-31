module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Policy

/-!
# Literal extensions as test desks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {p : ℕ} [Fact p.Prime] {N L : Type}

open Narrow

/-- A test desk in literal form with independent trial background.
Here P will extend S.page. -/
structure Dock (c : LocalScene p N) (o : Bool) (P : Page c.s p N L) where
  M : Type
  [finite : Finite M]
  g : M → L
  bg : Trial (RayStar N) c.good M
  H : Page c.s p N M
  good : H.Good
  sub : (P.pull g).Sub H
  U : Stamp c.s p N M
  extra : Extra o H.osc U

attribute [instance] Dock.finite

namespace Dock

variable {c : LocalScene p N} (S : Sale o c.s p N L)
variable {P : Page c.s p N L} (u : Dock c o P)

def sleeve : Stamp c.s p N u.M :=
  (S.pin.pull u.g).pair u.U

/-- Price in this context, usually on u.H or an extension thereof. -/
def price (H : Page c.s p N u.M) : EReal :=
  (total c (c.D.ofTrial u.bg) (H.kit c.frame) (u.sleeve S)).price

abbrev desk (e : Equiv.Perm Var) : Desk c L :=
  { M := u.M
    g := u.g
    e := e
    bg := c.D.ofTrial u.bg
    H := u.H.kit c.frame
    T := u.sleeve S }

variable (Q : Page c.s p N L)

/-- Append Q into this context (rename new oscillators fresh via e). -/
def add (e : Equiv.Perm Var) :=
  u.H.append ((Q.rename e).pull u.g)

def Fresh (e : Equiv.Perm Var) : Prop :=
  (P.kit c.frame).Fixes e ∧
    ((P.kit c.frame).pull u.g).Apart (u.H.kit c.frame)
      (((Q.kit c.frame).rename e).pull u.g)

lemma exists_fresh : ∃ e, u.Fresh Q e := by
  obtain ⟨e, hf, ha⟩ := (((P.kit c.frame).pull u.g).exists_apart
    ((Q.kit c.frame).pull u.g) (u.H.kit c.frame))
  exact ⟨e, hf, by rw [Kit.pull_rename]; exact ha.symm⟩

lemma price_add (e) :
    u.price S (u.add Q e) =
      ((u.desk S e).after (Q.kit c.frame)).base.price := by
  rw [price, add, Page.kit_append, Page.kit_pull, Page.kit_rename]
  rfl

lemma kit_sub : ((P.kit c.frame).pull u.g).Sub (u.H.kit c.frame) := by
  rw [← Page.kit_pull]
  exact u.sub.kit _

variable {Q S} {e : Equiv.Perm Var}

lemma sleeve_extra (hs : S.page.Sub P) :
    Extra o u.H.osc (u.sleeve S) :=
  .pair (Sale.extra_pin (u.good.kit c.frame)
    (((hs.kit c.frame).pull u.g).trans u.kit_sub)) u.extra

lemma add_good (hp : P.Good) (hq : Q.Good) (hs : P.Sub Q) (he : u.Fresh Q e) :
    (u.add Q e).Good := by
  have h := ((hs.kit c.frame).rename e).pull u.g
  rw [he.1.rename_eq (hp.kit _)] at h
  exact u.good.append ((hq.rename _).pull _) (he.2.compat u.kit_sub h)

lemma tests (hp : P.Good) (hs : S.page.Sub P) (he : (P.kit c.frame).Fixes e) :
    (u.desk S e).Tests (S.literal c) S.pins (P.kit c.frame) :=
  { pins := fun v hv => he v (hs.osc.dom hv)
    allows := ⟨_, _, u.good, (hs.pull _).trans u.sub, u.extra, ⟨_, rfl⟩, rfl, rfl⟩
    good := u.good.kit _
    legal := (u.sleeve_extra hs).legal
    sub := by rw [Desk.image, he.rename_eq (hp.kit _)]; exact u.kit_sub }

lemma fresh_iff (hp : P.Good) (he : (P.kit c.frame).Fixes e) :
    u.Fresh Q e ↔ (u.desk S e).Open (P.kit c.frame) (Q.kit c.frame) := by
  rw [Fresh, and_iff_right he, Desk.Open, Desk.image, he.rename_eq (hp.kit _)]
  rfl

end Dock

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
