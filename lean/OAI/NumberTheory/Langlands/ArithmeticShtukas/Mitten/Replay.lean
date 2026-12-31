module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Return


/-!
# Static year D replay
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

set_option linter.unusedSectionVars false
open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)

variable (v : t.Valid) (x : Host l y) {c : Cabin} (j : c.Reindex x.2)
  (e : ℝ)

abbrev spring := t.tunnel v x.1.a j
abbrev reverseSpring := (t.back x.1.a).incl (v.valid _) j

variable {X : B.N}

open Low

lemma pad_visible {u : Sb (win (span e) ((t.here x).cast X))}
    (on : (t.here x).R.door.On (X := (t.here x).emb X) (span_pos e) u) (Y : B.N) :
    (t.here x).R.door.On (X := (t.here x).emb (X ⊗ₒ Y)) (span_pos e)
      ((t.here x).pad Y u) := by
  rw [Timbral.pad_eq _ (span_pos e)]
  exact (on.cyl _).push _

lemma pad_wash {u : Sb (win (span e) ((t.here x).cast X))}
    (on : (t.here x).R.door.On (X := (t.here x).emb X) (span_pos e) u) (Y : B.N) :
    (spring v x j).wash (X := (t.here x).emb (X ⊗ₒ Y)) (span_pos e) ((t.here x).pad Y u) =
      (t.here (x.swap c)).pad Y
        ((spring v x j).wash (X := (t.here x).emb X) (span_pos e) u) := by
  erw [Timbral.pad_eq _ (span_pos e), Timbral.pad_eq _ (span_pos e)]
  rw [(spring v x j).push (on.cyl _)]
  unfold Door.Tunnel.wash
  erw [(spring v x j).soap.cyl on,
    ← Mor.seq_push, ← AF.map_seq]
  rw [← t.tunnel_mul v x.1.a j X Y]

  rfl

variable (u : Sigils)

abbrev flow (a : dCoin t x e u) : dCoin t (x.swap c) e u :=
  (spring v x j).wash (X := (t.here x).emb (B.wire S u)) (span_pos e) a

variable {u e}
lemma flow_stamp {a : dCoin t x e u} (vis : Shows t x e u a) :
    (reverseSpring v x j).wash (X := parcel (g := g) t x u) (span_pos e)
      ((stamp t w x e u).sp a) =
    (stamp t w (x.swap c) e u).sp (flow v x j e u a) := by
  unfold stamp
  rw [Podium.sp_eq, Podium.sp_eq]
  exact ((t.back _).incl_op (v.valid _) j
    (pad_visible x e vis (g.ribbon.v u).unop)).trans
    (congrArg Sb.op (pad_wash v x j e vis _))

lemma flow_rk {a : dCoin t x e u} (vis : Shows t x e u a) :
    rk (flow v x j e u a) = rk a :=
  (spring v x j).soap.size vis

open Chief

variable {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim}

variable (t P ω) in
def Recycling : Prop :=
  ∀ {Z σ} {L : Legend l y Z σ} {z f} {I : Type} {U : UFrame I} [U.CI]
    {ρ A} {v : t.Valid} {β : Pouch t w L},
    Episode t w L z U ρ A P ω f → β.Valid v →
      ∀ (c c' : I → Cabin) (j : ∀ i, (c i).Reindex (c' i)) e,
        Clear w L z U c e ρ A
          (fun i => (β.chief z).hauled v (c i) (c' i) (j i) (e i))

theorem recycle : Recycling (y := y) t w P ω := by
  intro Z σ L z f I U _ ρ A v β h hv c c' j e a live room
  have adm := (bank_room ..).mp room
  let D := dFlint t L z c' e ρ A a
  let E : dDust t z c e ρ A := fun i =>
    flow v (rows z c' i) (j i) (e i) (marks ρ A i) (D i)
  have vis (i) : Shows t (rows z c' i) (e i) (marks ρ A i) (D i) :=
    flint_visible t L z c' e ρ A a i
  have cred := h.dFlint_peg c' live adm
  have held : dPeg t L z U c e ρ A a E := by
    refine ⟨((h.giltOre c').florin (fun _ => span_pos _) live.valid adm).replays j
      (.of_forall (fun i => ?_)) cred.1, fun ε pos => (cred.2 ε pos).mono fun i hi => ?_⟩
    · intro k eq
      let x := rows z c' i
      have seen := vis i
      change (spring v x (j i)).wash (X := (t.here x).emb (B.wire S (marks ρ A i)))
          (span_pos _) (D i) = _
      change D i = _ at eq
      rw [eq] at seen ⊢
      exact (t.theater x.1.a).incl_stitch (X := (t.here x).emb (B.wire S (marks ρ A i)))
        (v.valid _) (j i) (span_pos _) k seen
    · exact le_trans (flow_rk v (rows z c' i) (j i) (vis i)).le hi
  have full := (h.dFull_iff c live adm E).mpr held
  refine (congrArg ((bank t w L z U c e ρ A).Full a) ?_).mp full
  funext i
  exact (flow_stamp w v (rows z c' i) (j i) (vis i)).symm.trans
    (congrArg _ (hv.etched (rows z c' i) (e i) (marks ρ A i) a).clip.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
