module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Status.Marks
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TesterBand

/-! The burst walk, pulled widths and copied marks. -/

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

namespace Arena

variable {A Y : I → Tokens} {μ : I → Marker} {z : Qty}

variable (k : a.Trail)

lemma Trail.rows {P : I → Prop} : (∀ᶠ i in a.old.st.U.f, P i) →
    ∀ᶠ v in k.edict.st.U.f, P v.1 :=
  (x.cabin.fstBurst U).tendsto.eventually

lemma Trail.width {b : I → Qty} (w : Near a.old.st b z) :
    Near k.edict.st (fun v => b v.1) z :=
  ⟨w.supports,k.rows w.current,k.rows w.le,fun c _ p => k.rows (w.upper c _ p)⟩

lemma Trail.spare (w : RoleSpare a.old.st.U A) :
    RoleSpare k.edict.st.U (fun v => A v.1) := by
  obtain ⟨g,t,w⟩ := w
  exact ⟨g,t,k.rows w⟩

lemma Trail.opening (w : a.old.st.Open A) :
    k.edict.st.Open (fun v => A v.1) :=
  ⟨k.spare w.spare,k.rows w.regular⟩

namespace Ground

variable [VelocityKit.{0}] (h : a.Ground)
include h

lemma kit (v) : k.edict.st.K v = a.old.st.K v.1 :=
  congrArg Tray.kit (h.status.tray_ep (h.ok k.seen) v)

lemma allowed (w : Allowed a.old.st.U a.old.st.K a.old.st.F A) :
    Allowed k.edict.st.U k.edict.st.K k.edict.st.F (fun v => A v.1) where
  valid := (k.rows w.valid).mono fun v w => by rw [h.kit k]; exact w
  fits := k.rows w.fits

lemma mark (w : Mark a.old.st z A μ) :
    Mark k.edict.st z (fun v => A v.1) (fun v => μ v.1) where
  white := w.white
  width := k.width w.width
  allowed := h.allowed k w.allowed
  marked := (k.rows w.marked).mono fun v w => by rw [h.kit k]; exact w
  gate := k.rows w.gate
  trim := k.spare w.trim

lemma ordinary (w : OrdMark a.old.st z A μ) :
    OrdMark k.edict.st z (fun v => A v.1) (fun v => μ v.1) :=
  ⟨h.mark k w.toMark,k.rows w.plain⟩

lemma foot (w : Band.Foot a.old.st z A μ) :
    Band.Foot k.edict.st z (fun v => A v.1) (fun v => μ v.1) where
  width := k.width w.width
  allowed := h.allowed k w.allowed
  badge := (k.rows w.badge).mono fun v w => by rw [h.kit k]; exact w
  trim := k.spare w.trim

lemma fits (w : Fits a.old.st A μ Y) :
    Fits k.edict.st (fun v => A v.1) (fun v => μ v.1) (fun v => Y v.1) where
  disj := k.rows w.disj
  before := (k.rows w.before).mono fun v w => by rw [h.kit k]; exact w

lemma unit (p : ∀ᶠ i in U.f, (μ i).word ⊆ (a.old.st.K i).tokens) :
    ∀ᶠ v in k.edict.st.U.f,
      k.edict.st.unit (fun w => μ w.1) v = a.old.st.unit μ v.1 :=
  (h.status.charge (h.ok k.seen)).mp ((k.rows p).mono fun _ t charge => charge _ t)

lemma unit_mark (w : Mark a.old.st z A μ) :
    ∀ᶠ v in k.edict.st.U.f,
      k.edict.st.unit (fun w => μ w.1) v = a.old.st.unit μ v.1 := by
  refine h.unit k ((w.marked.and w.allowed.valid).mono fun _ p => ?_)
  exact p.1.1.subset.trans p.2

lemma unit_foot (w : Band.Foot a.old.st z A μ) :
    ∀ᶠ v in k.edict.st.U.f,
      k.edict.st.unit (fun w => μ w.1) v = a.old.st.unit μ v.1 := by
  refine h.unit k ((w.badge.and w.allowed.valid).mono fun _ p => ?_)
  exact p.1.1.subset.trans p.2

end Ground
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
