module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream

/-!
# Slot probing through recore
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter LatticeModifications
open scoped Ac

open LatticeModifications.Place Coat Display Yard Cloud
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} {t : Timbral m}
variable {v : t.Valid} {a : Band (chart p)} {c k : Cabin}
variable {L : Lens} (s : t.Probe v a k L)

lemma mirror_id (v : t.Valid) {X Y : (t.actor a k).op.N}
    (f : (t.actor a k).op.W.Mat X Y) :
    (t.recoreEmb a k k (.id _)).mat f = f :=
  congrArg (t.actor a k).W.mop ((v.valid a).incl_id ((t.actor a k).W.munop f))

namespace Probe

variable [QLinear B.N]
variable {w : Height}

lemma before_id_sp {X Y : (t.root a k).armor.B.N}
    {f : (t.root a k).armor.B.Arr X Y} (p : (t.medium v a k w).ok f) :
    ((s.before (.id _)).film w).sp f = (s.film w).sp f :=
  (s.before_sp (.id _) p).trans (congrArg _ (mirror_id v f))

lemma before_id_wash (X : (t.root a k).armor.B.N) (p) :
    ((s.before (.id _)).film w).wash X p = (s.film w).wash X p := by
  obtain ⟨f,g,rfl⟩ := t.bright_ker v a k w X p
  rw [← (s.before (.id _)).ker g, ← s.ker g, s.before_id_sp]
  · rfl
  · exact (t.stock_full v a k w).ok g


omit [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma seq_tint {A B D : Cloud} [QLinear A.C] [QLinear B.C] [QLinear D.C]
    {F : AF A.N B.N} {G : AF B.N D.N} (u : A.Spree B F) (z : B.Spree D G) X p :
    (u.seq z).tintWash w X p = z.tintWash w _ (u.tintWash w X p) := by
  apply (D.spread w _).injective
  erw [Spree.spread_tintWash, Spree.spread_tintWash, Spree.spread_tintWash, Spree.seq_sp]

variable (r : k.Reindex c)

lemma recore_sp {X Y : (t.root a c).armor.B.N} {f : (t.root a c).armor.B.Arr X Y}
    (p : (t.medium v a c w).ok f) :
    ((s.before r).film w).sp f =
      ((s.before (.id _)).film w).sp ((t.recoreEmb a c k r).mat f) :=
  (s.before_sp r p).trans (s.before_id_sp <| t.recore_ok v a c k r p).symm

local instance minus : QLinear (t.actor a c).op.C := (t.root a c).minusQ

set_option backward.isDefEq.respectTransparency.types false in
lemma recore_wash (X : (t.root a c).armor.B.N) (p) :
    ((s.before r).film w).wash X p =
      ((s.before (.id _)).film w).wash ((t.recoreEmb a c k r).F X)
        ((t.recoreEmb a c k r).spree.tintWash w X p) := by
  rw [s.before_id_wash]
  exact seq_tint (t.recoreEmb a c k r).spree s.readout X p

end Probe
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
