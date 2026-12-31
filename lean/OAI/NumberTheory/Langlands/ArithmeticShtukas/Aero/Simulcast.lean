module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Signal
public import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Moving arithmetic tests onto passive wires

Each passive wire has an active realization, identified with a meal.
We work here only with the resulting subobject comparisons.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair
open PIT Cuisine Tide Supply Anchor
open UV Origin

variable {d : ℕ}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
variable {l : S.Scope q} {a : S.QuakeShape} {o : Origin l a} {B : Blueprint l}
variable {t : Stereo.Twin} {σ : Strait t} {Ω : Plaque S}

universe v
open scoped Ac

/-- An exact isometric comparison from passive to active subobjects. -/
structure Shade {H E : Ac.{0}} [Abel H] [Measured H] [Abel E] [Measured E]
    (X : H) (Y : E) where
  sub : Sb X → Sb Y
  reflects {U V} : sub U ≤ sub V → U ≤ V
  meet {J : Type} (s : Finset J) (f) : sub (s.inf f) = s.inf fun i => sub (f i)
  quot (U : Sb X) : len H U.quot = len E (sub U).quot
  len : Langlands.len H X = Langlands.len E Y

variable {p : Plate d 0} {s : Spectrum p} {m : Odometer S}
variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] {x y : Hall.{v} H}
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {U : UFrame I} {L : Lamps M} {T : Theme I} {z : T.Records}

/-- Unit limiting packet weight. -/
abbrev UnitSwell (M : Machine I) (s : Station I) (w : Qty) (A : Batch M.N) :=
  ∃ y m, Swell M s w A y m 1

/-- A passive answer to a pose with representative on the active side. -/
structure Vote (o : Origin l a) (w : Qty) (r : Fleet l U L)
    {A : Batch M.N} {X : H} (φ : Shade X (meal U L A)) where
  sub : Pose l → Sb X
  rep : Pose l → Sides L A
  valid {f} : o.Valid f → φ.sub (sub f) = cut r w A f
  agrees (f) : φ.sub (sub f) = ballot U L A (rep f)

omit [Tensor H] in
lemma Vote.ballot_eq {w : Qty} {r : Fleet l U L} {A : Batch M.N} {X : H}
    {φ : Shade X (meal U L A)} (v : Vote o w r φ)
    (f) (h : o.Valid f) : ballot U L A (v.rep f) = cut r w A f :=
  (v.agrees f).symm.trans (v.valid h)

def CastRect {A C : Batch M.N} {X Y : H}
    (φ : Shade X (meal U L A)) (ψ : Shade Y (meal U L C))
    (θ : Shade (X ⊗ₒ Y) (meal U L (A.mul C))) : Prop :=
  ∀ D E P Q, φ.sub D = ballot U L A P → ψ.sub E = ballot U L C Q →
    θ.sub (rectKer D E) = ballot U L _ (rect L A C P Q)

theorem tests_cast {n : ℕ} {D : Deal x y (Plaque S)}
    {α : Caliper p x} {β : Caliper p y} {r : Recipe U L (Plaque S)}
    {P : StripPair l U L} {A C : p.Point → Batch M.N}
    (wide : s.Wide σ)
    (sx : ∀ i, UnitSwell M (z.station U t.fx) (s.x i) (A i))
    (sy : ∀ j, UnitSwell M (z.station U t.fy) (s.y j) (C j))
    (sxy : ∀ i j, UnitSwell M (z.station U t.face)
      (s.x i + s.y j) ((A i).mul (C j)))
    (base : P.BaseAt o σ z r)
    (quota : B.Quota o σ z m.fee P n)
    {φ : ∀ i, Shade (x.wire (α.tile i)) (meal U L (A i))}
    {ψ : ∀ j, Shade (y.wire (β.tile j)) (meal U L (C j))}
    {θ : ∀ i j, Shade (x.wire (α.tile i) ⊗ₒ y.wire (β.tile j))
      (meal U L ((A i).mul (C j)))}
    (rects : ∀ i j, CastRect (φ i) (ψ j) (θ i j))
    (kernel : ∀ i j c, (θ i j).sub (D.ker (α.tile i) (β.tile j) c) =
      r.k (s.x i + s.y j) _ c)
    (X : ∀ i, Vote o (s.x i) P.x (φ i))
    (Y : ∀ j, Vote o (s.y j) P.y (ψ j)) :
    Tests o B m s n D α β (fun i => (X i).sub) (fun j => (Y j).sub) := by
  choose _ _ hx using sx
  choose _ _ hy using sy
  choose _ _ hxy using sxy
  have eq (i j f g) := rects i j _ _ _ _ ((X i).agrees f) ((Y j).agrees g)
  constructor
  · intro i j c f g h
    apply (θ i j).reflects
    rw [kernel, eq]
    exact base (wide.x i) (wide.y j) (hx i) (hy j) (hxy i j) c f g h _ _
      ((X i).ballot_eq f h.left) ((Y j).ballot_eq g h.right)
  · intro i j ε c d h ok le
    have key := quota (wide.x i) (wide.y j) (hx i) (hy j) (hxy i j) ok le
      _ _ (X i).ballot_eq (Y j).ballot_eq
    rw [mul_one] at key
    rw [(θ i j).quot, (θ i j).meet]
    simp_rw [eq]
    exact key

section
variable {A E : Ac.{0}} [Abel A] [Measured A] [Abel E] [Measured E]
    {X : A} {Y : E} {f : AF A E}

/-- Activate passive subobjects and read them through the meal isomorphism. -/
def shade (h : f.Scales 1) (e : IsoA (f X) Y) : Shade X Y where
  sub U := e.inv.pull (f.sub U)
  reflects := fun le => h.faithful_one.sub_le_sub.mp (e.inv_epic.pull_le_pull.mp le)
  meet s g := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, h.exact.sub_inf,
        Mor.pull_inf, ih]
  quot U := by
    rw [← h.len_eq]
    let v := e.inv.pull (f.sub U)
    exact (len E).iso <|
      (e.inv_epic.seq (h.exact.map_epic U.proj_epic)).iso v.proj_epic (by
        rw [Mor.ker_seq, ← h.exact.sub_ker, U.ker_proj, v.ker_proj])
  len := (h.len_eq X).symm.trans ((len E).iso e)

omit [Serre.Available] in
/-- Test a match after pulling back through the isomorphism. -/
lemma shade_eq {h : f.Scales 1} {e : IsoA (f X) Y} {u v} :
    (shade h e).sub u = v ↔ f.sub u = e.hom.pull v := by
  change e.inv.pull (f.sub u) = v ↔ _
  constructor
  · rintro rfl
    rw [← Mor.seq_pull, e.hom_inv, Mor.aid_pull]
  · intro eq
    rw [eq, ← Mor.seq_pull, e.inv_hom, Mor.aid_pull]

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
