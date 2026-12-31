module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Crane
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Petal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pend
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Safety.Ledger

/-! Admission across a gear-price insertion, either direction. -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

variable [VelocityKit.{0}] {z : Qty} {Y : I → Tokens}
variable {k : a.Trail}

lemma Ground.light (g : a.Ground) (k : a.Trail) (e : Beacon a.old.st z μ A) :
    Beacon k.edict.st z (fun v => μ v.1) (fun v => A v.1) :=
  ⟨g.mark k e.toMark,k.spare e.spare⟩

lemma Ground.rung (g : a.Ground) (k : a.Trail) (r : Rung a.old.st μ A Y) :
    Rung k.edict.st (fun v => μ v.1) (fun v => A v.1) (fun v => Y v.1) :=
  ⟨g.fits k r.fits,g.allowed k r.allowed,k.spare r.spare,r.width.supports,
   k.rows r.width.current,k.rows r.width.le,
   r.width.tendsto.comp (x.cabin.fstBurst U).tendsto⟩

namespace Trail

structure Vestal (k : a.Trail) (z : Qty) (P : Plate a.office.lamp) (Q : Plate k.office.lamp) :
    Prop where
  g : a.Ground
  ice : a.Permafrost
  d : Stove a.old.st z P
  v : Stove k.edict.st z Q
  colors {A : I → Tokens} {μ : I → Marker} : OrdMark a.old.st z A μ → RoleSpare U A →
    k.Loan μ (fun i => P.cut i (A i)) (fun v => Q.cut v (A v.1))

variable {P : Plate a.office.lamp} {Q : Plate k.office.lamp}
variable {H : a.Deeds A} {S T : k.Titles A}

def Ablaze (k : a.Trail) (P : Plate a.office.lamp) (Q : Plate k.office.lamp)
    (μ : I → Marker) (A : I → Tokens) :=
  ∀ {H : a.Deeds A} {S : k.Titles A}, Brand a.old.st P H → Brand k.edict.st Q S → k.Loan μ H S

namespace Vestal
variable (b : k.Vestal z P Q)
include b

lemma safe (e : Beacon a.old.st z μ A) : k.Safety A μ := k.safety b.g b.ice e.subzero

variable [OpenWater]

lemma kindle (e : Beacon a.old.st z μ A)
    (h : Brand a.old.st P H) (s : Brand k.edict.st Q S) :
    k.Ablaze P Q μ A ↔ k.Loan μ H S := by
  refine ⟨fun a => a h s,fun v _ _ h' s' => ?_⟩
  exact ((v.switch (b.d.same e h h')).balance (b.safe e)).mpr
    (b.v.same (b.g.light k e) s' s)

lemma sticks (a : OrdMark a.old.st z A μ) (r : RoleSpare U A) : k.Ablaze P Q μ A :=
  (b.kindle ⟨a.toMark,r⟩ (pale P a) (pale Q (b.g.ordinary k a))).mpr (b.colors a r)

lemma volume (e : Beacon a.old.st z μ A)
    (h : Brand a.old.st P H) (s : Brand k.edict.st Q S) (l : k.Loan μ H T) :
    (k.aTariff μ).Match (fun i => rk (S i)) (fun i => rk (T i)) := by
  obtain ⟨C,_,p⟩ := base e.toMark
  obtain ⟨o,r⟩ := e.principal b.d.toAdjusted e.spare p
  have w := b.safe e
  refine (b.v.petal (b.ice.neve k) (b.g.light k e) s (k.rows p)).trans
    (((b.colors o r).capital (b.safe ⟨o.toMark,r⟩)).symm.trans
      (Bill.Match.trans ?_ (l.capital w)))
  exact (w.echo.compare (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)).mpr
    (b.d.petal b.ice.ice e h p).symm

private theorem bundle (e : Beacon a.old.st z μ A) :
    ∃ (H : a.Deeds A) (s t : k.Titles A), Brand a.old.st P H ∧ Brand k.edict.st Q s ∧
      k.Loan μ H t ∧ Booted k.edict.st k.office.lamp (fun v => μ v.1) t ∧
      (k.aTariff μ).Match (fun i => rk (s i)) (fun i => rk (t i)) ∧
      (k.Ablaze P Q μ A ↔ (k.aTariff μ).Close s t) := by
  obtain ⟨H,h⟩ := b.d.brand e
  obtain ⟨_,s⟩ := b.v.brand (b.g.light k e)
  obtain ⟨_,l⟩ := (b.safe e).loan H
  exact ⟨_,_,_,h,s,l,l.boot (b.safe e) (b.d.true_boot e h),b.volume e h s l,
    (b.kindle e h s).trans (l.balance (b.safe e))⟩

theorem ferry (e : Beacon a.old.st z μ A) (r : Rung a.old.st μ A Y)
    {f t} (u : k.Shuttle μ A Y f t) :
    k.Ablaze P Q μ A ↔ k.Ablaze P Q μ (fun i => A i ∪ Y i) := by
  have n := r.next b.d.toAdjusted e
  obtain ⟨H,S₁,T₁,h,s,l,d,r₁,w₁⟩ := b.bundle e
  obtain ⟨K,S₂,T₂,k',t,p,d',r₂,w₂⟩ := b.bundle n
  refine w₁.trans (Iff.trans ?_ w₂.symm)
  exact b.v.carry (b.g.rung k r) u.ruddy u.live (b.g.light k e) s t
    (u.sparks l p (b.d.sparks r u.red e h k')) d' r₁ r₂

theorem rekindle (c : k.Crane) (m : Mark a.old.st z A μ) (r : a.old.st.Open A) :
    k.Ablaze P Q μ A := by
  refine reach b.d.toAdjusted _ (fun h => b.sticks h) ?_ m r.spare r.regular
  intro B y Y e l
  apply (c e l).mono
  rintro _ _ ⟨r,_,_,u⟩
  exact b.ferry e r u

end Vestal
end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
