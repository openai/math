module

public import OAI.NumberTheory.BSD.C02.Compare.Raise
public import OAI.NumberTheory.BSD.C02.Angle.Comparison

/-!
# Amplification witness

At a stage, a configuration accounts for the observed signals and
their rents, separately. When combined with a header and played, the
observed prize will therefore have the context-price interpretation
(after background costs).

The stamp lists are chosen in advance; the witness need only perform
for scales and fractions fitting the stamps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open RankCircuits hiding Config
open Filter Topology Mill Wisp
open Angle (Turn Stamp)
open scoped NumberField Classical

variable {B : Bench}

namespace Stage

abbrev StampType (B : Bench) := Stamp B.F B.size

abbrev Occ (g : Stage B) (s : StampType B) :=
  s.Occ B.grid g.n

def mark (g : Stage B) (k : ℝ) (l : Gear) (s : StampType B) (j : g.Occ s) :=
  s.mark j g.R g.J g.L l k

def token [Timbre] (g : Stage B) (k : ℝ) (l : Gear) (v : B.V)
    (s : StampType B) (j : g.Occ s) {α : Type} (f : α → 𝓞 s.t.F) :
    Bell v.val.1 (α → B.K v) :=
  ((g.mark k l s j).cart (s.color v) f (s.order g.n)).run

theorem pull_token [Timbre] [RunFacts] (g : Stage B) (k : ℝ) (l : Gear) (v : B.V)
    (s : StampType B) (j : g.Occ s) {α β : Type} [Finite α] [Finite β]
    (f : α → 𝓞 s.t.F) (h : β → α) :
    Bell.pull _ h (g.token k l v s j f) = g.token k l v s j (f ∘ h) := by
  simp only [token, ← Cart.run_pull, mark, Stamp.mark, Mail.cart, Cart.pull_branch]

def base (g : Stage B) (k : ℝ) (l : Gear) (v : B.V)
    (s : StampType B) (j : g.Occ s) :=
  s.baseline j g.R g.J g.L l k v.val.1

def height (g : Stage B) (k : ℝ) (l : Gear) (s : StampType B) :=
  k * g.L * s.xi / l

end Stage

structure SetList (B : Bench) where
  Ix : Type
  [finite : Fintype Ix]
  stamp : Ix → Stage.StampType B
  good (i) : (stamp i).Good B.S

attribute [instance] SetList.finite

namespace SetList

variable (p : SetList B)

def fee : ℝ := ∑ i, (p.stamp i).fee B.C

def base (g : Stage B) (k : ℝ) (l : Gear) (v : B.V) : ℝ :=
  ∑ i, ∑ j, g.base k l v (p.stamp i) j

def Ok (g : Stage B) (k : ℝ) (l : Gear) : Prop :=
  ∀ i, g.height k l (p.stamp i) ≤ g.n

theorem eventually_ok {J : ℝ} (hJ : 0 < J) (k : ℝ) (l : Gear) :
    ∀ᶠ n in divF, ∀ R, p.Ok ⟨J,hJ,n,R⟩ k l := by
  suffices ∀ᶠ n : ℕ+ in divF, ∀ i, k * (J ^ 5) * (p.stamp i).xi / l ≤ n by
    exact this.mono fun _ h _ => h
  exact eventually_all.mpr fun _ => (tendsto_real.eventually (eventually_ge_atTop _))

end SetList

abbrev Table (B : Bench) (α : Type) :=
  Config (.cash B.F) scene B.F α

structure Amp (g : Stage B) (p : SetList B) (D : Slot) where
  X : Slot
  cfg : Table B (X × D)
  sym (i : p.Ix) (j : g.Occ (p.stamp i)) : X × D → 𝓞 (p.stamp i).t.F
  signal (k : ℝ) (l : Gear) (v : B.V) (t : ℕ+) : Signal (B.K v) (X × D)
  bg (t : ℕ+) : ℝ

variable [Timbre]

namespace Amp
variable {g : Stage B} {p : SetList B} {D : Slot}
variable (a : Amp g p D)

def tokens (k : ℝ) (l : Gear) (v : B.V) :=
  ∏ i, ∏ j, g.token k l v (p.stamp i) j (a.sym i j)

/-- Exposure at a given scale/fraction and place. -/
structure Exposes (x : Song B D) (k : ℝ) (l : Gear) (v : B.V) : Prop where
  close (t) :
    (a.signal k l v t).close = (x.tone g.J k 1 l v ⟨g.n,t⟩).line
  raise :
    g.raise l v (a.signal k l v) =
      enc (B.emb v) (Config.scale (g.s l) a.cfg) * a.tokens k l v
  rent (S : Stock B) (M : Bell.Market v.val.1) :
    Tendsto (fun t => g.s l * ((M.mean t).avg (fun P =>
      (x.tone g.J k 1 l v ⟨g.n,t⟩).rent (g.quote l v S t P)) - a.bg t))
      divF (𝓝 (p.base g k l v))

structure Works (x : Song B D) (δ : ℝ) : Prop where
  final : a.cfg.Final
  fits (i j) :
    BoxFits (p.stamp i).basis.basis ((p.stamp i).N.val g.n) (a.sym i j)
  sep (u w : a.X × D) :
    a.cfg.Same u w → (∀ i j, a.sym i j u = a.sym i j w) → u.2 = w.2 → u = w
  charge (σ) :
    Config.charge σ a.cfg ≤
      B.fuel g.n / g.J * (x.bill g.J - (1 + 1 / g.J) * p.fee + δ)
  exposes (k : ℝ) (l : Gear) : 0 < k → p.Ok g k l → ∀ v, a.Exposes x k l v

end Amp

def Song.Dynamic {D : Slot} (x : Song B D) : Prop :=
  ∃ p : SetList B, ∀ (J : ℝ) (hJ : 0 < J), ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in divF, ∀ R, ∃ a : Amp ⟨J,hJ,n,R⟩ p D, a.Works x δ

end OAI.NumberTheory.BSD.C02.Rehearsal
