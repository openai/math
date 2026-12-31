module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Drawer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Etch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Chief
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rations


/-!
# Year sales derived from the two receipts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H) (v : t.Valid)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)

variable (t)

abbrev dSite (x : Host l y) : Drawer.Spots (M := L.O.S) (t.shed x) := fun c => x.pier L c

variable (m) in
abbrev eastSite (T : Terrain l y) : Drawer.Spots (M := L.O.S) (Timbral.ground m T) :=
  fun c => L.loc c

abbrev goods (x : Host l y) (e : ℝ) (u : Sigils) (T : Finset ℕ) :=
  Drawer.stall B.gears (t.shed x) u T (stamp t w x e u) (dSite t L x)

abbrev cargo (T : Terrain l y) (e : ℝ) (u : Sigils) (S : Finset ℕ) :=
  Drawer.stall B.gears (Timbral.ground m T) u S (eastStamp w e u) (eastSite m L T)

def flint (x : Host l y) (e : ℝ) (u : Sigils) (a : L.O.Fee) : dCoin t x e u :=
  Drawer.choose B.gears (t.shed x) u (dSite t L x)
    a (L.O.pay (L.width x.1.base u.forget) a) (Shows t x e u)

variable (m) in
def gem (T : Terrain l y) (e : ℝ) (u : Sigils) (a : L.O.Fee) :
    eastCoin (m := m) (S := S) e u :=
  Drawer.choose B.gears (Timbral.ground m T) u (eastSite m L T)
    a (L.O.pay (L.width T u.forget) a) (fun _ => True)

omit [QLinear B.N] in
lemma flint_shows (x : Host l y) (e u a) : Shows t x e u (flint t L x e u a) :=
  Drawer.choose_good B.gears (t.shed x) u (dSite t L x) a _
    (P := Shows t x e u) ⟨⊤,(t.here x).R.door.on_top _ _⟩

structure Pouch where
  sale (x : Host l y) e (a : L.O.Fee) u : dGift t x e u g
  east (x : Host l y) e (a : L.O.Fee) u (z : x.1.a.Ends x.2.J) (j : x.2.J) :
    eastGift w e u
  replicas (x : Host l y) e (a : L.O.Fee) u (z : x.1.a.Ends x.2.J) (j : x.2.J) :
    eastCoin (m := m) (S := S) e u
  native (T : Terrain l y) e (a : L.O.Fee) u : eastGift w e u

namespace Pouch

variable {t L w} (β : Pouch t w L)

structure Valid : Prop where
  etched (x e u a) :
    Etched w v (flint t L x e u a) (β.sale x e a u)
      (β.replicas x e a u) (β.east x e a u)
  native (T e u a) :
    (β.native T e a u).clip = (eastStamp w e u).sp (gem m L T e u a) ∧
    Par (eastLocker w e).shelf (β.native T e a u)

variable (w L) in
lemma exists_valid (sep : ∀ a, Display.Separable a t.pod) :
    ∃ β : Pouch t w L, β.Valid v := by
  choose sale reps east h using fun x e a u =>
    etch w v (sep _) (flint_shows t L x e u a)
  choose native k using fun T e a u =>
    par_east w e u (gem m L T e u a)
  exact ⟨⟨sale,east,reps,native⟩,fun x e u a => h x e a u,fun T e u a => k T e a u⟩

variable (z : Island l y)

def chief : Chief t g z L where
  rate := (B.fuel S).rates z.v.base.sched
  prices c e A r :=
    goods t w L (bankHost z c) e (A.withZoom r.tray.badgeZoom) A.slots
  sale c := β.sale (bankHost z c)
  echo c e k j a u := β.east (bankHost z c) e a u k j
  native u := β.native (z.T u)

variable {v β}

lemma Valid.static (h : β.Valid v) : (β.chief z).Static v where
  flat _ _ _ _ := rfl
  guarded c e a u := (h.etched (bankHost z c) e u a).secured.guard
  guard_reduced c _ e le a u := ((h.etched (bankHost z c) e u a).secured.down _ le).guard
  guard_hauled _ c j e a u := ((h.etched (bankHost z c) e u a).secured.haul _ j).guard
  shine c e k a u := (h.etched (bankHost z c) e u a).shines k

namespace Valid

open Chief
variable (h : β.Valid v) {I : Type} {U : UFrame I}
    (c : I → Cabin) (e : I → ℝ) (W : ℝ) (d : Deck U) (r : Face)
    (n : (t.theme (rows z c)).Records) (lit : (run t s z c e W).Lit)

include h

lemma hedged :
    ((β.chief z).coffer s c e W d r n lit).Hedged ((β.chief z).cabinet s c e W) :=
  Coffer.hedged _ _ fun i a u => (h.etched (bankHost z (c i)) (e i) u a).secured.reserves

lemma narrow (e') (le : Lower e e') :
    ((β.chief z).coffer s c e W d r n lit).Hedged ((β.chief z).narrow s c e W e' le) :=
  Coffer.hedged _ _ fun i a u =>
    ((h.etched (bankHost z (c i)) (e' i) u a).secured.down _ (le i)).reserves

lemma recore (c') (j : ∀ i, (c i).Reindex (c' i)) :
    ((β.chief z).coffer s c e W d r n lit).Hedged ((β.chief z).recore s c e W v c' j) :=
  Coffer.hedged _ _ fun i a u =>
    ((h.etched (bankHost z (c' i)) (e i) u a).secured.haul _ (j i)).reserves

end Valid
end Pouch

section
omit [Serre.Available] [Brew] [Blend]

lemma cargo_stamp (T : Terrain l y) (e : ℝ)
    (r : (m.script S).Record) (A : Badges) :
    cargo w L T e (A.withZoom r.tray.badgeZoom) A.slots =
      (w.tape.spark r e).stall T (H.ore S) A L.loc := by
  rw [← w.fuel]
  rfl

lemma purse_replay (T : Terrain l y) (e : ℝ)
    (r : (m.script S).Record) (A : Badges) (flap : Option Tray)
    (good : (Tape.patch r flap).tray = r.tray) :
    (w.tape.replay r e flap).purse T (H.ore S) L A =
      (w.tape.spark r e).purse T (H.ore S) L A := by
  cases flap with
  | none => rfl
  | some t =>
    change t = _ at good
    subst t
    unfold Spark.purse Spark.acct
    unfold Tape.replay
    dsimp only
    simp only [Tape.resend, dite_eq_left]
    rfl

variable {I : Type} {U : UFrame I}
    (a : Shooting w.tape U y) (f : Face) (T : Terrain l y)
    (lit : a.run.Lit)

def foot (lit : a.run.Lit) : Coffer a.run a.m U f L.O where
  lit := lit
  d := a.d
  rate := a.rates H
  W := a.W
  paint := L.paint T f
  prices A i := cargo w L (a.T i) (a.e i) (aim a.m i A) A.slots

lemma foot_period (tray : ∀ i, (a.back i).tray = (a.m i).tray) :
    (foot w L a f T lit).period = a.period H f L T lit := by
  suffices (foot w L a f T lit).period.booklet = a.booklet H L by
    unfold Coffer.period Shooting.period
    rw [← this]
    rfl
  suffices (foot w L a f T lit).period.booklet.page = (a.booklet H L).page from
    congrArg Booklet.mk this
  funext A i
  change Account.mk _ _ (cargo w L _ _ _ _) =
    (w.tape.replay (a.m i) (a.e i) (a.flap i)).purse _ _ _ _
  rw [purse_replay _ _ _ _ _ _ _ (tray i), ← w.fuel]
  rfl

end
section
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit]
variable {I : Type} {U : UFrame I} {d : Deck U}
lemma left_epoch (v : d.Valid) (n : d.Nonempty) {J : I → Type} (W : ∀ i, UFrame (J i)) :
    (d.left W).epoch = d.epoch.left W := by
  have h := v.sync_left W
  have e : (d.left W).first = d.first.left W := by
    refine h.right.names (h.right.first_spec (h.nonempty_iff.mp n)).1.1 ?_ (h.first n).name.symm
    exact (Deck.mem_play _).mpr ⟨_, (v.first_spec n).1.1, rfl⟩
  unfold Deck.epoch
  rw [e]
  rfl
end

namespace Pouch.Valid

open Chief
variable {t L w v} {β : Pouch t w L} (h : β.Valid v)
    (z : Island l y) (u : Bool) {I : Type} {U : UFrame I}
include h

lemma hedged_native (a : Shooting w.tape U y) (f : Face) (lit : a.run.Lit) :
    (foot w L a f (z.T u) lit).Hedged ((β.chief z).nativeSale u a) :=
  Coffer.hedged _ _ fun i a' s => (h.native _ (a.e i) s a').2

end Pouch.Valid

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
