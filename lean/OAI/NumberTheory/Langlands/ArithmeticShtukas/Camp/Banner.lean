module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Daytrip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PaidHere

/-!
# Banner: simultaneous Drum at Camp

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

namespace Camp

variable {C C' : Camp M v} {q : Fuel} {t : Tempo V}
    {n : ℕ} {a b : Palette g.clock V} {i j : R.Pad V}
    {z₀ : H → g.d.Leg → ℝ}

abbrev Banner (C : Camp M v) (R : RGov g K L) (t : Tempo V)
    (n : ℕ) (a : Palette g.clock V) (i : R.Pad V) :=
  R.Drum C.grounds C.row n (M.beat t) a i

omit [Serre.Available] in
lemma Shares.retain (h : C.Shares C') (r : RUp R q) (hi : C.Banner R t n a i) :
    C'.Banner R t n a i where
  toHere := ⟨r.at_retreat h.land.lng hi.toAt, hi.time⟩
  rows := hi.rows.mono fun k hk => ⟨r.at_retreat (h.out.abs v k) hk.toAt, hk.time⟩
  steady := hi.steady

omit [Serre.Available] in
lemma Secure.salary (h : C.Secure) (hi : C.Banner R t n a i) :
    ∀ᶠ k in X.f, R.Salaried (C.plan k) n ((M.beat t).pal a k) ((M.beat t).pad R i k) :=
  (hi.rows.and h.out.abs).mono fun _ hu => hu.1.salaried hu.2

lemma Secure.parade (h : C.Secure) (w : R.Daytrip D q) (ci : X.CI) :
    R.Parade D q C.grounds C.row M.flat where
  peek := .of_forall fun k => Gov.Peek.regular (c := C.field) (e := .absolute (C.plan k))
    w.charter (.of_forall fun l => by
      change Acre.DropsTo _ <| C.land.acre (M.slice k l)
      rw [h.fields, M.row_slice]
      exact h.out.drops k)
  ci := ci
  bij := M.bij
  law := w.law
  bright := w.bright (c := C.field) h.land
  rows := h.out.abs.mono fun k hk => w.bright (c := .absolute (C.plan k)) hk

end Camp
end OAI.NumberTheory.Langlands.ArithmeticShtukas
