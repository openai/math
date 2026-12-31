module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KSkiff.Lashing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PMSkiff
public import OAI.NumberTheory.Langlands.Cloud.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Solenoid

/-!
# The trigger for short-cast clearance

* hold: short annual clearance kernel at season level L
* high: joint high packet regions (keels), at levels L and G
* stow: lifted kernel (within hi, lift the hold)
* trigger: ask for pulse through the stow via the captain

`Misses`: raw short clearance loss at L is negligible.
`Widens`: joint high-packet region loses negligible length on narrowing G → L.
Both losses measured after each specialization pose.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

-- Avoid deep unfolding of actor clouds (elaboration time).
attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

structure Regatta where
  b : TestCase a.engine D
  d : Term I D
  c : Challenge a.engine d
  r : Region a.engine
  n : ℕ

abbrev pmStore (G : I → ℝ) := a.rd.storage a.v G

abbrev pmCloud (i : I) := (a.pmLens i).A

abbrev pmProbe (e : Bool) (spin : x.Orbit) (i : I) := (a.pmLook e spin).probe i

namespace Regatta

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

abbrev Alert := a.Alerts z.b z.r z.c
abbrev caster := z.b.caster.sheet a.engine
abbrev mark := z.b.stamp.mark
abbrev Y := together z.b.caster.text z.d.text
abbrev grade (i) := deg (z.Y i)

abbrev shell (G : I → ℝ) := KSkiff.short z.c a.office (a.pmStore G) z.b z.r z.n
abbrev short := z.shell a.j.L
abbrev long := KSkiff.long z.c a.office (a.pmStore a.j.L) z.b z.r z.n

abbrev hull := z.short.hull
abbrev load := z.short.load
abbrev head := z.short.head
abbrev room (i) := (z.hull i).obj
abbrev hold := z.short.hold

abbrev rose (i) := KSkiff.dropRose z.c a.office (a.pmStore a.j.L) z.b z.r z.n i
abbrev Aligned := KSkiff.Aligned z.b z.d
abbrev brace (i) (h : z.Aligned i) :=
  KSkiff.brace z.c a.office (a.pmStore a.j.L) z.b z.r z.n i h

/-- Joint high region at width G. -/
abbrev high (G : I → ℝ) (i : I) :=
  (a.pmStore G i).keel (a.chamber G i) (z.load i)

def stow (i) : Sb ((a.chamber G i).eval (z.room i)) :=
  z.high G i ⊓ (a.pmCloud i).pmBack (X := z.room i) (w i) (z.hold i)

@[instance_reducible]
def trigger : a.Trigger G where
  Y := z.Y
  m := z.mark
  z := (z.b.caster.tag + z.d.tag).width
  r := z.r
  E := z.room
  h := z.rose
  cut := z.stow w

variable (e : Bool) (spin : x.Orbit)

abbrev miss (i) := z.short.miss i (a.pmView e spin i (a.j.level i))

abbrev wave (G : I → ℝ) (i) :=
  (a.pmView e spin i (Cloud.normalize (G i))).wash _ (z.high G i)

def deficit (i : I) :=
  gap (z.wave e spin a.j.L i)
    ((a.pmLook e spin).lens.A.pmDown
      (X := (a.pmProbe e spin i).F (z.room i)) (w i) (z.wave e spin G i))

def Misses := ∀ e spin, a.Dusted z.mark (z.miss e spin)
def Widens := ∀ e spin, a.Dusted z.mark (z.deficit w e spin)

end Regatta
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

end
end

/-!
# The rose map

Short projection followed by uncapping when aligned; in particular,
a passive of the inner wire category.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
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
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

abbrev pmIn (i) :=
  letI := (a.pmLens i).qLinear
  (a.pmLens i).A.armorInner.incl

namespace pmInner

open CategoryTheory.Langlands

omit [AddCommGroup D]

variable {a} {i : I} {X Y Z : (a.Barrel i).N}

lemma seq {f : Mor X Y} {g : Mor Y Z}
    (h : a.pmInner i f) (k : a.pmInner i g) : a.pmInner i (f ≫ₐ g) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  exact ⟨_, (a.pmIn i).map_seq x y⟩

lemma aid : a.pmInner i (Langlands.aid X) :=
  ⟨_, (a.pmIn i).map_aid X⟩

lemma lunit : a.pmInner i (tLUnit X).hom :=
  ⟨(@tLUnit (a.pmCloud i).N _ X).hom, rfl⟩

lemma tmap {W} {f : Mor X Y} {g : Mor Z W}
    (h : a.pmInner i f) (k : a.pmInner i g) : a.pmInner i (f ⊗ₐ g) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  exact ⟨_, ((a.pmCloud i).R.stored.arrMul_map x y).symm⟩

lemma projection (G : I → ℝ) (J : Fidx) (X : J → (a.Barrel i).N) (j) :
    a.pmInner i (((a.pmStore G) i).sum J X |>.proj j) :=
  ⟨(Yard.cradle x.cabin.V _ X).proj j, rfl⟩

lemma uncap (G : I → ℝ) (g h k) (l : g+h = k) :
    a.pmInner i ((a.pmStore G i).uncap g h l).hom := by
  subst k
  exact seq (projection G _ _ _) (seq (tmap lunit aid) lunit)

end pmInner

namespace Regatta

attribute [local irreducible] Display.Rig.actor

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

lemma rose_eq (i) (h : z.Aligned i) :
    z.rose i = z.short.pr i ≫ₐ (z.brace i h).hom := by
  rw [rose, KSkiff.dropRose, dite_eq_left h]

lemma brace_ink (G : I → ℝ) (i) (h : z.Aligned i) :
    (a.glove G i).admits ((a.Barrel i).F.iso (z.brace i h)) :=
  (a.pmStore G i).uncap_admits _ _ h

lemma pr_ink (G : I → ℝ) (i) :
    (a.glove G i).ok ((a.Barrel i).F.map (z.short.pr i)) :=
  (a.pmStore G i).proj z.c.crewIndex _ z.c.captain

lemma rose_ink (G : I → ℝ) (i) (h : z.Aligned i) :
    (a.glove G i).ok ((a.Barrel i).F.map (z.rose i)) := by
  rw [z.rose_eq i h, AF.map_seq]
  exact (a.glove G i).seq (z.pr_ink G i) (z.brace_ink G i h).1


lemma rose_inner (i) (h : z.Aligned i) : a.pmInner i (z.rose i) := by
  rw [z.rose_eq i h]
  exact (pmInner.projection a.j.L _ _ _).seq (pmInner.uncap _ _ _ _ h)

abbrev rawHead (G : I → ℝ) (i) :=
  ((a.pmStore G i).packet (a.chamber G i) (z.load i z.c.captain)).q.hi

lemma brace_cap (G : I → ℝ) (i) (h : z.Aligned i) :
    ((a.chamber G i).eval.map (z.brace i h).hom).push (z.rawHead G i) =
      a.pmCap i (Cloud.normalize (G i)) (z.grade i) :=
  ((a.pmStore G i).uncap_push (a.chamber G i) _ _ h).trans
    ((a.sleeve.coat i).rotor_range _ _)

lemma rose_cap (i) (h : z.Aligned i) :
    ((a.chamber G i).eval.map (z.rose i)).push (z.stow w i) ≤
      a.pmCap i (Cloud.normalize (G i)) (z.grade i) := by
  erw [z.rose_eq i h, AF.map_seq, Mor.seq_push, ← z.brace_cap G i h]
  apply Mor.push_mono
  refine (Mor.push_mono _ (show z.stow w i ≤ z.high G i from inf_le_left)).trans ?_
  exact (a.pmStore G i).keel_proj (a.chamber G i) (z.load i) z.c.captain

end Regatta
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

end
end

/-! Supported, playable triggers with narrowing. -/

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


omit [AddCommGroup D] in
lemma pmTickable (i) (j : x.Season) : (j.lamp t i).Tickable := by
  -- No Arena needed
  cases j with
  | bare =>
    intro X
    exact ⟨0, AF.map_zero ..⟩
  | paid G =>
    intro X
    let := (t.here (x.host i)).minusQ
    exact ⟨_, (t.here (x.host i)).A.op.eval_tick ..⟩

omit [AddCommGroup D] in
lemma pmDeep (G : I → ℝ) (i) : (a.glove G i).Deep (a.chamber G i) :=
  t.ink_deep ..

namespace Regatta

variable {a} (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)

variable (k : Keystone a.old a.office) (h : z.Alert)

include h

lemma aligned : ∀ᶠ i in U.f, z.Aligned i :=
  h.apart.mono fun _ hi => (deg_union hi).symm

lemma men (j) : a.Star z.b (z.c.men j) :=
  match j with
  | Sum.inl () => h.start
  | Sum.inr j => h.port j

lemma muster (m j) :
    a.Stars z.b (z.c.men j) (z.c.dest m) (z.c.muster m j) ∧
    (z.c.muster m j).Uses U z.r :=
  match j with
  | Sum.inl () => h.aim m
  | Sum.inr j => h.via j m

include k

lemma drawer :
    ∀ᶠ i in U.f, Drawer (p := a.office.lamp i) (z.r i) (z.hold i) :=
  KSkiff.drawer_short (c := z.c) _ k.fluent (fun i => pmTickable (t := t) i a.j) _ h.bank
    _ _ _ (fun j => (z.men h j).marked) (fun m => (h.dest m).marked)
    (fun m j => (z.muster h m j).2)

lemma fits : ∀ᶠ i in U.f, (z.trigger w).Fits i := by
  filter_upwards [h.bank, z.drawer k h, z.aligned h] with i b d e
  let := (a.pmLens i).qLinear
  refine ⟨z.rose_ink G i e, z.rose_inner i e, ?_, z.rose_cap w i e⟩
  exact (a.pmCloud i).pmBack_dry (w i) (X := z.room i) (p := z.hold i) b d
    ((a.pmStore G i).keelWheel (z.load i))

end Regatta
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
