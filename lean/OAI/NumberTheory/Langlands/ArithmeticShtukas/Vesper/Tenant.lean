module

public import OAI.NumberTheory.Langlands.Cabin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
open LatticeModifications FieldSetup Scope.Quake Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable (v : Vesper l y)

def Singing (c : Col) : Prop :=
  v.Tunes c.1 ∧ Ordered p (y c.1) (v.base.side c) (v.base.colors c)

def Covers (Z : Finset ℕ) (w : Sigils) : Prop :=
  ∀ b ∈ w, b.1.slot ∈ Z ∧ v.Singing b.1.col

variable {v} {Z Z' : Finset ℕ} {u u' w : Sigils}

lemma Covers.sub (h : v.Covers Z w) (e : u ⊆ w) : v.Covers Z u :=
  fun b hb => h b (e hb)

lemma covers_cat (e : CatWords u u' w) :
    v.Covers Z w ↔ v.Covers Z u ∧ v.Covers Z u' := by
  rw [← e.eq]
  simp only [Covers, Finset.mem_union, or_imp, forall_and]
  tauto

lemma covers_congr (e : w.forget.slots ⊆ Z) (e' : w.forget.slots ⊆ Z') :
    v.Covers Z w ↔ v.Covers Z' w := by
  have m (b) (hb : b ∈ w) : b.1.slot ∈ w.forget.slots :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb)
  exact ⟨fun h b hb => ⟨e' (m b hb), (h b hb).2⟩, fun h b hb => ⟨e (m b hb), (h b hb).2⟩⟩

namespace Placing

def Allows (w : Sigils) (n : ℕ) (x : v.Placing Z) : Prop :=
  x.Tier n ∧ w.Admissible S x.offset

lemma Models.allows {x : v.Placing Z} {z} {t : Venue l y} {P : t.Pose Z}
    (h : x.Models z P) (w : Sigils) (n : ℕ) :
    x.Allows w n ↔ (v.atVenue t).Allows w n P :=
  and_congr (h.tier _) (by rw [h.1])

end Placing

variable (v) (m : Cabin)

abbrev Tenant (Z : Finset ℕ) := m.J → v.Placing Z

def Allows (w : Sigils) (n : ℕ) (x : v.Tenant m Z) : Prop :=
  ∀ᶠ j in m.V.f, (x j).Allows w n

def Moored (n : ℕ) (x : v.Tenant m Z) : Prop :=
  ∀ᶠ j in m.V.f, (x j).Moored n

variable {v m} {n n' : ℕ} {x : v.Tenant m Z}

lemma Allows.mono (h : v.Allows m w n x) (e : u ⊆ w) (he : n ≤ n') :
    v.Allows m u n' x :=
  Eventually.mono h fun _ g => Terrain.Allows.mono (t:=v.atVenue _) (P:=(x _).pose v.center) g e he

lemma Moored.mono (h : v.Moored m n x) (he : n ≤ n') : v.Moored m n' x :=
  Eventually.mono h fun _ g => Venue.Pose.Moored.mono g he

abbrev restrict (e : Z' ⊆ Z) (x : v.Tenant m Z) : v.Tenant m Z' :=
  fun j => (x j).restrict e

lemma Allows.restrict (h : v.Allows m w n x) (e : Z' ⊆ Z) :
    v.Allows m w n (Vesper.restrict e x) :=
  Eventually.mono h fun _ g => ⟨Venue.Pose.Tier.restrict g.1 e, g.2⟩

lemma Moored.restrict (h : v.Moored m n x) (e : Z' ⊆ Z) :
    v.Moored m n (Vesper.restrict e x) :=
  Eventually.mono h fun _ g => Venue.Pose.Moored.restrict g e

lemma allows_pull {m' : Cabin} (e : m'.Reindex m) :
    v.Allows m' w n (x ∘ e) ↔ v.Allows m w n x :=
  e.eventually_iff (P := fun j => (x j).Allows w n)

lemma moor_pull {m' : Cabin} (e : m'.Reindex m) :
    v.Moored m' n (x ∘ e) ↔ v.Moored m n x :=
  e.eventually_iff (P := fun j => (x j).Moored n)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
