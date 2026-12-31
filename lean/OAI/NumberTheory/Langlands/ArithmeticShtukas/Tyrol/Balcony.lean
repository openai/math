module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour

/-!
# At the final tempo

Each station with layouts using only final speeds gives, besides
the ride, a balcony (Choir).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Supply Rush

variable {J : Type} {V : UFrame J} {f : Face}

structure Roof (f : Face) (d : Deck (stage V)) (e : Deck frame) : Prop where
  valid : e.Valid
  ne : e.Nonempty
  shape (a) : a ∈ e → a.shape = f
  up : d = e.right V

abbrev flag (f : Face) (n : ℕ) : Card frame := ⟨tempo,f,n⟩
abbrev flagUp (f : Face) (n : ℕ) (V : UFrame J) := (flag f n).right V

namespace Roof
variable {d : Deck (stage V)} {e : Deck frame}
variable (tv : tempo.Valid) (f)
include tv

lemma single (n : ℕ) :
    Roof f {flagUp f n V} {flag f n} :=
  ⟨Deck.valid_singleton _ tv, Finset.singleton_nonempty _,fun _ h =>
    (Finset.mem_singleton.mp h).symm ▸ rfl,(Deck.play_singleton ..).symm⟩

open scoped Classical in
lemma pair {n m : ℕ} (ne : n ≠ m) :
    Roof f {flagUp f n V,flagUp f m V} {flag f n,flag f m} where
  valid := Deck.valid_pair tv tv ⟨le_rfl,tv.separated⟩ le_rfl ne
  ne := Finset.insert_nonempty ..
  shape _ h := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> rfl

  up := (Deck.play_pair ..).symm

variable {f}
omit tv

lemma sync (g : Roof f d e) (j) : d.Sync (strand j) e :=
  g.up ▸ g.valid.sample V j

end Roof
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a) {c k : Cabin}

variable {D₀ D₁ : Deck (stage V)} {e₀ e₁ : Deck frame}
variable {r r' : (x.hall c).Forms t}

include o

lemma choir (g : Roof f D₀ e₀) (h : (x.hall c).Port t f D₀ r) :
    (x.hall c).Choir t f D₀ (fun _ => e₀) r where
  ci := o.post.ci
  port := h
  sync := .of_forall g.sync
  rows := by
    have ok := (Theme.Patch.ok_sample (.id (stage V))
      (e := fun _ => e₀) (.of_forall g.sync)).mp h.ok
    filter_upwards [o.good,ok] with j hj k
    have g₀ : (stop (x.isle j) c).Snow f e₀ :=
      (hj.safe.climate c frame).snow
        (fun z hz => band_steady hj.safe.islet c (g.valid.tempo _ hz))
        g.valid g.ne g.shape
    refine g₀.port ⟨k, fun i => ?_, fun i => h.sound _⟩
    exact (h.tray (strand j i)).trans ((g.sync j).tray i)


lemma choir_rows (g : Roof f D₀ e₀) (h : (x.hall c).Port t f D₀ r) :
    ∀ᶠ j in V.f, (stop (x.isle j) c).Port t f e₀ (strandForm x c r j) :=
  (o.choir g h).rows

lemma choir_incl (g : Roof f D₀ e₀) (g' : Roof f D₁ e₁)
    (h : (x.hall c).Incl t f D₀ r D₁ r') (le : e₀ ⊆ e₁) :
    ∀ᶠ j in V.f,
      (stop (x.isle j) c).Incl t f e₀ (strandForm x c r j) e₁ (strandForm x c r' j) :=
  ((o.choir_rows g h.src).and ((o.choir_rows g' h.tgt).and
    ((Theme.agree_sample (.id (stage V)) (e := fun _ => e₀) (.of_forall g.sync)).mp h.agree))).mono
      fun _ ⟨a,b,c⟩ => ⟨a,b,le,c⟩

lemma mount (c : Cabin) :
    (x.hall c).Choir t f (ridge f V) (fun _ => baseCamp f) (summit t f x c).data :=
  o.choir (Roof.single f o.post.valid_tempo 0) (o.post.mount c)

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
