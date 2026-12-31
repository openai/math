module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Smooth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)
open Gauss _root_.Filter EN

structure Choral : Prop where
  good : d.vocal.Good
  valid : d.choir.Valid
  swap : SwapBound d.geo
  play (a m) {δ k} (h : 0 < δ) (le : 6 * δ < 1) (hk : 1 ≤ k) {A} (Y : Flow d a m A) :
    (∀ᶠ j in m.V.f, Hailer d.vocal d.choir.model (Vesper.screen a) δ k _ (Y j)) →
    ∃ X, t.Reply a m Y (toll δ k * chance k) X ∧ rk X = chance k

omit [VelocityKit] in
lemma Reply.mono {t : Timbral d} {a m A} {Y : Flow d a m A} {X r s} (h : t.Reply a m Y r X)
    (le : r ≤ s) : t.Reply a m Y s X where
  on := h.on
  ambient e he := (h.ambient e he).trans (by gcongr)
  ep e he z k := (h.ep e he z k).trans (by gcongr)

open EN Compression
variable [ShellAPI] [PlayedAPI] [SpliceAPI] [FiniteAPI] [ThermalNaturalAPI]
variable [ActAPI] [Digit.ShellAPI] [Fr.API p] [BT.AptAPI.{0}] [HaveTrajectory]

lemma Choral.bright {t : Timbral d} (h : t.Choral) {x : Host l y} {i : Sigil} {n : ℕ}
    (sm : x.1.Smooth i n)
    (air : d.outpost.vox.OnAir S.chassis i.1.chip (needle i)) :
    t.Bright x i n := by
  intro b al c s
  obtain ⟨low,no,tiny⟩ := sm.cheap
  have ok := Eventually.mono al (fun j hj => chirp h.good h.valid h.swap x c i b s air sm.ok
    (fun z => sm.clear _ hj z s))
  rw [Vesper.strike_eq] at ok
  obtain ⟨X,k,eq⟩ := h.play _ _ (debris_pos _) no low (clip d x c i b s) (ok.mono fun _ => And.left)
  have e := x.1.strike_chance i s
  rw [Vesper.strike_eq] at e
  rw [e] at k eq
  obtain ⟨g,rank⟩ := t.ticket_paid _ _ _ _ _ ⟨X,
    k.mono (mul_le_mul_of_nonneg_right tiny (Vesper.target_pos ..).le),eq⟩
  exact ⟨g.on,rank,ok.mono fun _ => And.right,g.ep,g.ambient⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
