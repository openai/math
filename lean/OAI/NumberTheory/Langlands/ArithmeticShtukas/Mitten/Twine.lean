module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Kindling


/-!
# D crate blending
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

structure Mixes {g : Gear} {X Y Z : g.N} {N : Type*}
    (a : Stall g N X) (b : Stall g N Y) (c : Stall g N Z)
    (f : Mor (X ⊗ₒ Y) Z) : Prop where
  mass : a.mass * b.mass = c.mass
  poses : ∀ n z, z ∈ c.tier n →
    ∃ x ∈ a.tier n, ∃ y ∈ b.tier n,
      (a.tag x = c.tag z ∧ b.tag y = c.tag z) ∧
      g.c.Leads (g.g.rect (a.seed x) ⊤) f (c.seed z) ∧
      g.c.Leads (g.g.rect ⊤ (b.seed y)) f (c.seed z)

set_option linter.unusedSectionVars false
open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} (U : UFrame I) (c : I → Cabin) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A M C : Badges)
open Chief

variable (t)

section Local
variable (x : Host l y) (h : ℝ) (u : Sigils) (T : Finset ℕ)

lemma goods_mass :
    (goods t w L x h u T).mass = (B.fuel S).ribbon u * u.mass := by
  exact congrArg (· * u.mass) ((t.here x).stamp_factor ..)

lemma goods_unit :
    (goods t w L x h u T).unit =
      (B.fuel S).ribbon u * x.1.base.unit B.gears u := by
  exact congrArg (· * x.1.base.unit B.gears u) ((t.here x).stamp_factor ..)

variable {u} {v r : Sigils}

lemma mixes (cat : CatWords u v r) (mass : u.mass * v.mass = r.mass) :
    Mixes (goods t w L x h u T) (goods t w L x h v T) (goods t w L x h r T)
      ((g.lib.map (t.here x).wire).mul u v r) where
  mass := by
    rw [goods_mass, goods_mass, goods_mass, mul_mul_mul_comm, mass, ← cat.eq]
    exact congrArg₂ _ (Finset.prod_union cat.disj).symm rfl
  poses n k hk := by
    obtain ⟨ha,hm⟩ := hk
    refine ⟨k, ⟨(t.shed_sound x).allows_mono ha cat.left le_rfl,hm⟩,
      k, ⟨(t.shed_sound x).allows_mono ha cat.right le_rfl,hm⟩, ⟨rfl,rfl⟩, ?_⟩
    simp only [goods, Drawer.stall]
    rw [← (t.shed_sound x).rect_merge cat k]
    have q := (t.here x).stamp_weaves (t.hereBack x)
      (root_tuned t w x) (span_pos h) w.ready cat
    exact ⟨q.left ..,q.right ..⟩

end Local

variable {A M C}

lemma twist (cat : CatWords A M C) (left : A.slots = C.slots) (right : M.slots = C.slots) (i) :
    Mixes ((bank t w L z U c e ρ A).stall i) ((bank t w L z U c e ρ M).stall i)
      ((bank t w L z U c e ρ C).stall i) (dPair t z c ρ A M C w i) := by
  have mass : (marks ρ A i).mass * (marks ρ M i).mass = (marks ρ C i).mass := by
    simp only [marks,Sigils.mass_withZoom]
    rw [← cat.eq]
    exact (Finset.prod_union cat.disj).symm
  change Mixes (goods t w L (rows z c i) (e i) (marks ρ A i) A.slots)
    (goods t w L (rows z c i) (e i) (marks ρ M i) M.slots)
    (goods t w L (rows z c i) (e i) (marks ρ C i) C.slots) _
  rw [left, right]
  exact mixes t w L _ _ _ (cat.zoom_in (ρ i)) mass

theorem twisted (cat : CatWords A M C) (left : A.slots = C.slots)
    (right : M.slots = C.slots) :
    (bank t w L z U c e ρ A).Blend (bank t w L z U c e ρ M)
      (bank t w L z U c e ρ C) (dPair t z c ρ A M C w) where
  width := .of_forall (fun _ => ⟨rfl,rfl⟩)
  mass := ⟨1, .of_forall (fun i => by
    rw [one_mul]; exact (twist t w L z U c e ρ cat left right i).mass.le)⟩
  poses n := ⟨n, .of_forall (fun i => (twist t w L z U c e ρ cat left right i).poses n)⟩

lemma bank_unit (A i) :
    ((bank t w L z U c e ρ A).stall i).unit = z.v.base.bounty (B.fuel S) (ρ i) A :=
  goods_unit t w L (rows z c i) (e i) (marks ρ A i) A.slots

lemma bank_cash (A i) :
    (bill (bank t w L z U c e ρ A)).unit i = z.v.base.bounty (B.fuel S) (ρ i) A :=
  (one_mul _).trans (bank_unit ..)

lemma bank_par (cat : CatWords A M C) {f}
    (lag : Terrain.Behind U ρ M A) (on : Terrain.On U f C ρ) :
    Custodian.Par (bill (bank t w L z U c e ρ A)) (bill (bank t w L z U c e ρ C)) := by
  filter_upwards [lag.bounty cat on (fun _ => z.v.base) (B.fuel S)] with i h
  rw [bank_cash, bank_cash]
  exact h


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
