module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.MusterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Whoso

/-!
# Checks on a moon

F D9–10. Pick a leg for each part in a batch. For now they may
be incoherent! The check says they coalesce on a single chit,
if they are charging a fee. Likewise for some other charges.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc Place Aurora
open scoped Classical
variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Place.Socket] {b : Book}

open Finset Fuse

variable (o : Office b) (e : Age) (j : ℕ) (d : Date b.page) (F : Batch o.a)

structure Crust (u : Packet b.page) : Prop where
  chooseAt (k) : (F.chooseAt k).Good o.toJar e
  fee {k} : (∀ i, F i (k i) ≠ 0) → ∀ ⦃p⦄, Walk b p → ∀ ⦃v⦄,
    feeZ b ((F.chooseAt k).bid o u e.j) v p ≠ 0 →
    InTune univ (moon d) k ∧ ∀ i, High (2*b.d) (o.a.depth (o.a.rho (k i).c) - p 2)

structure Cookie : Prop extends Crust o e d F 0 where
  proper (k) {I : Finset Part} : I.Nonempty → I ≠ univ → ∀ a z, z ∈ o.oracle.Ω →
    (((F.chooseAt k).moonPack o e.j).grit o.rig I).J a z = 0
  dews {I : Finset Part} {k} : 2 ≤ I.card → (∀ i ∈ I, F i (k i) ≠ 0) →
    ∀ ⦃z⦄ ⦃l : Label b.page⦄, CartInt l → (l.1 = 0 ∨ (I ≠ univ ∧ l.1.Single)) →
      dewY o e.j I z l (F.chooseAt k) ≠ 0 ∨ dewF o e.j I z l (F.chooseAt k) ≠ 0 →
      l = ∑ i ∈ I, (k i).word ∧ InTune I (moon d) k ∧ Fintype.card Part ≤ I.card + 1

structure Muffin (u : Packet b.page) : Prop extends Crust o (.wage j true) d F u where
  hp (i) : Chalet o (.wage j true) (.fresh j) (F.HP o u j i)
  spent {i k} : F i k ≠ 0 →
    Spent o (.wage j true) (lot k) (primary o.rig j u (o.seed (Pi.single k (F i k))))
  fresh {k h} : (∀ i ∈ univ.erase h, F i (k i) ≠ 0) → ∀ ⦃z l⦄,
    dueQuote o u j (univ.erase h) (.fresh j) z l (F.chooseAt k) ≠ 0 →
    InTune (univ.erase h) (moon d) k
  host {k} : (∀ i, F i (k i) ≠ 0) → ∀ ⦃z l⦄,
    dueQuote o u j univ (.host j) z l (F.chooseAt k) ≠ 0 → InTune univ (moon d) k

structure Inn : Prop where
  pilot {e : Age} {d : Date b.page} {F : Batch o.a} :
    e.Valid b → e.stage ≠ .idle → e.j ≤ d.val → F.Good o.toJar e → F.Night d →
    Cookie o e d F
  wage {j : ℕ} {d : Date b.page} {F : Batch o.a} {u} :
    0 < j → j ≤ d.val → F.Good o.toJar (.wage j true) → F.Night d →
    Captain o (.wage j true) u → Muffin o j d F u

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
