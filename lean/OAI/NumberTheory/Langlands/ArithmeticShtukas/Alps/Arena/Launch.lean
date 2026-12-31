module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Regatta
public import OAI.NumberTheory.Langlands.PMAltitude

/-! # Pluck legal solutions through the wider trigger -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


namespace Trigger

variable {a} {G : I → ℝ} (b : a.Trigger G) (u : b.Column)

omit [AddCommGroup D] in
lemma screened (hu : b.Clear u) (fit : ∀ᶠ i in U.f, b.Fits i) :
    a.Screened b.r G (PIT.Pulse.shot (b.payload u)) := by
  constructor
  · filter_upwards [hu] with i h
    intro _ _ _
    let s := (a.Barrel i).s
    apply Coat.supports_regrade
    exact (h.1.seq ((s.supports_passive ..).seq (s.supports_passive ..))).seq
      (s.supports_passive ..)
  · filter_upwards [hu, fit] with i h k
    let m := u i ≫ₐ b.pr i
    have om : (a.glove G i).ok m := (a.glove G i).seq h.2.1 k.1
    have cap : ((a.chamber G i).map m).range ≤
        a.pmCap i (Cloud.normalize (G i)) (deg (b.Y i)) := by
      unfold m
      erw [Bench.Eye.map_seq, Mor.range_seq]
      exact (Mor.push_mono _ h.2.2).trans k.2.2.2
    intro _ _ _
    apply Coat.Ink.Legal.regrade
    have ok := Coat.Ink.Adder.uncap_amplitude (a.chamber G i) (k := deg (b.Y i))
      m om cap (a.pmDeep G i)
    unfold m at ok
    erw [Mor.seq_assoc (u i)] at ok
    exact ok

end Trigger

namespace Regatta

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

lemma legs (u : (z.trigger w).Column) (hu : (z.trigger w).Clear u) (j) :
    a.Screened z.r G (z.short.legs u j) := by
  constructor
  · filter_upwards [hu] with i h
    exact z.short.legs_supported u h.1 j
  · filter_upwards [hu] with i h
    exact (z.shell G).legs_legal u h.2.1 (a.pmDeep G i) (h.2.2.trans inf_le_left) j

lemma hold_back (i) (m : (a.Barrel i).Arr (tUnit _) (z.room i))
    (h : ((a.chamber G i).map m).range ≤ z.stow w i) :
    ((a.office.lamp i).eye.map m).range ≤ z.hold i := by
  let := (a.pmLens i).qLinear
  refine le_trans ((a.pmCloud i).pmDown_eye (w i) (Y := z.room i) m).symm.le ?_
  exact (Cloud.pmDown_le ..).mpr (h.trans inf_le_right)

lemma paid (u : (z.trigger w).Column) (hu : (z.trigger w).Clear u) (h : z.Alert) :
    (∀ j, a.LitRow z.r (fun _ => z.n) false (z.caster * z.c.port j) (z.short.legs u j)) ∧
    ∀ k, a.LitRow z.r (fun _ => z.n) true (z.caster * z.c.dest k)
      (z.c.residual z.b.caster ((z.trigger w).payload u) (z.short.legs u) k) := by
  constructor
  · intro j
    filter_upwards [hu, z.aligned h] with i t e
    exact (KSkiff.dispatch z.c a.office (a.pmStore a.j.L) z.b z.r z.n u ((z.trigger w).payload u) i
      (z.hold_back w _ _ t.2.2) e rfl).1 j
  · intro k
    filter_upwards [hu, z.aligned h] with i t e
    exact (KSkiff.dispatch z.c a.office (a.pmStore a.j.L) z.b z.r z.n u ((z.trigger w).payload u) i
      (z.hold_back w _ _ t.2.2) e rfl).2 k

end Regatta

variable {a} {G : I → ℝ} {P : a.Blossom}

lemma launch (w : a.Wider G) (s : a.Solenoid G P)
    (h : ∀ z : a.Regatta, z.Alert → (z.trigger w).Lit w) :
    a.Sprinkles G P := by
  intro b r d c g n
  let z : a.Regatta := ⟨b,d,c,r,n⟩
  obtain ⟨u,t,p⟩ := s w (z.trigger w) (h z g)
  obtain ⟨l,k⟩ := z.paid w u t g
  exact ⟨_, (z.trigger w).screened u t (h z g).fits, p, _, fun j => ⟨z.legs w u t j,l j⟩, k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

end
end

/-! Two loss accounts: misses at season level and deficit of joint high part. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

namespace Regatta

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

lemma down_high (i) :
    (a.pmCloud i).pmDown (X := z.room i) (w i) (z.high G i) =
      z.high a.j.L i :=
  letI := (a.pmLens i).qLinear
  (a.pmCloud i).pmDown_eye (X := z.room i) (Y := z.room i) (w i)
    ((a.Barrel i).F.map ((a.pmStore G i).keelWheel (z.load i)))

variable (e : Bool) (spin : x.Orbit) (i : I)

lemma loss_le (h : z.Aligned i) :
    (z.trigger w).loss w e spin i ≤ z.miss e spin i + z.deficit w e spin i := by
  refine ((a.pmProbe e spin i).pmLeak_push (w i) (X := z.room i)
    (Y := a.pmStem i (z.grade i)) (z.rose i) (z.rose_ink a.j.L i h) (z.rose_ink G i h)
    (z.hold i) (z.stow w i) (a.pmCap i (a.j.level i) (z.grade i))).trans ?_
  apply add_le_add
  · exact (a.pmView e spin i (a.j.level i)).pmMiss_cost
      (X := z.room i) (Y := (z.head i).wire) (Z := a.pmStem i (z.grade i))
      (z.short.pr i) (z.brace i h) (z.pr_ink a.j.L i) (z.brace_ink a.j.L i h)
      (z.rose_eq i h) (z.hold i) (z.brace_cap a.j.L i h)
  · exact (a.pmProbe e spin i).pmLeak_lift (X := z.room i) (w i)
      (z.high _ i) _ _ (z.short.hold_le i) (z.down_high w i)

end Regatta

namespace Dusted

omit [AddCommGroup D]

variable {a} {m₀ : I → Marker} {r u : I → ℝ}

lemma add (h : a.Dusted m₀ r) (k : a.Dusted m₀ u) :
    a.Dusted m₀ (fun i => r i + u i) := by
  unfold Dusted at *
  simpa only [mul_add, add_div, add_zero] using h.add k

lemma squeeze (h : a.Dusted m₀ r) (k : ∀ᶠ i in U.f, 0 ≤ u i ∧ u i ≤ r i) :
    a.Dusted m₀ u :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (k.mono fun i hi => div_nonneg (mul_nonneg (a.j.pos i).le hi.1) (a.old.st.unit_pos _ _).le)
    (k.mono fun i hi => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi.2 (a.j.pos i).le)
      (a.old.st.unit_pos _ _).le)

end Dusted

namespace Regatta

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

lemma lit (k : Keystone a.old a.office) (h : z.Alert) (p : z.Misses) (q : z.Widens w) :
    (z.trigger w).Lit w where
  bank := h.bank
  dyed := h.dyed
  fits := z.fits w k h
  spec e spin :=
    (Dusted.add (p e spin) (q e spin)).squeeze ((z.aligned h).mono fun i hi =>
      ⟨gap_nonneg .., z.loss_le w e spin i hi⟩)

end Regatta
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
