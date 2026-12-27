module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Raft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Lantern

/-!
# Multi-place closures
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Shore P3.Paired

variable {R : Realization}

open Subobject Local Splice Common

variable {s : Soundings} {S Ω : Finset Nat.Primes} {p : Nat.Primes}

abbrev veil (Y : Pair (Shore R) ℤ) (p : Nat.Primes) :=
  Y.map (betti R ⋙ surfaced R p)

/-- Defeq `lantern.lines`. -/
abbrev zone (X : Pair (Restrict R Ω) ℤ) (p : Nat.Primes) :
    Lines Ω R.sat.RAb where
  G := X.map (bays R p Ω ⋙ lim)
  B := veil (unfurl X) p
  L q := basin (unfurl X) p q.val
  arch := {
    f := fun i => limMap ((X.R i).bayToBetti p (Splaces ℚ Ω))
    comm := ((lantern R p Ω).lines X).arch.comm
  }
  fin q := {
    f := fun i => limMap ((X.R i).loc p (Splaces ℚ Ω) (.finite q.val))
    comm := (((lantern R p Ω).lines X).fin q).comm
  }

instance zone_mono (X : Pair (Restrict R Ω) ℤ) (p : Nat.Primes) :
    Mono (zone X p).arch :=
  (Pair.mono_iff _).mpr fun i => (X.R i).mono_bayBetti p Ω

structure Drift (s : Soundings) (S : Finset Nat.Primes) (X : Pair (Restrict R Ω) ℤ)
    (x : Raft (unfurl X) p) : Prop extends Chart s S x where
  hp : p ∈ Ω
  subset : S ⊆ Ω

namespace Drift

variable {X : Pair (Restrict R Ω) ℤ} {x : Raft (unfurl X) p} (d : s.Drift S X x)

abbrev here : Ω := ⟨p, d.hp⟩

def press : Press (zone X p) d.here where
  U q := if q.val = p then ⊥ else s.edge S (unfurl X) p q.val
  bot i := by dsimp [here]; rw [_root_.ite_eq_left rfl]; rfl
  stable q := by
    split
    · exact Pass.bot ((zone X p).L q).blocks _
    · rename_i e
      exact d.stable e

lemma press_U (q : Ω) (ne : q.val ≠ p) :
    d.press.U q = s.edge S (unfurl X) p q.val :=
  _root_.ite_eq_right ne

lemma press_edge (q : Ω) (ne : q ≠ d.here) :
    d.press.U q = s.edge S (unfurl X) p q.val :=
  d.press_U q (fun h => ne <| Subtype.ext h)

lemma coverage : d.press.Coverage :=
  Press.coverage_of_ferries
    (V := fun i q => s.edge S (unfurl X) p q.val i)
    (fun i q e => congrFun (d.press_edge q e).symm i)
    (fun i => (x.m i).buoyant.beach_ferries Ω 0 (fun q => s.depth S i q.val))

lemma light_at (q : Ω) (ne : q ≠ d.here) (hq : q.val ∈ S) :
    ((air R.sat.RAb).obj (d.press.stable q).restrict).Acyclic :=
  d.light (fun h => ne <| Subtype.ext h) hq (d.press.stable q) (d.press_edge q ne)

lemma light_all (all : Ω = insert p S) : d.press.Light := by
  subst Ω
  exact fun q ne => d.light_at q ne ((Finset.mem_insert.mp q.property).resolve_left
    (fun h => ne <| Subtype.ext h))

include d

lemma supported (i : ℤ) : Wide.Supported (Splaces ℚ Ω) (s.pin S i) := by
  rintro (q|v) e
  · exact s.pin_off (fun h => e ((finite_mem_Splaces _).mpr (d.subset h))) i
  · exact s.pin_infinite ..

/-- The depth vector, varied only at the coefficient place. -/
def signpost (d : s.Drift S X x) (i : ℤ) (t : ℝ) (q : Ω) : ℝ :=
  if q = d.here then Splice.depth p (x.l i) t else s.depth S i q.val

lemma signpost_zero (i : ℤ) (q : Ω) :
    d.signpost i 0 q = -s.pin S i (.finite q.val) := by
  rw [pin_finite, neg_neg, signpost]
  split
  · subst q
    rw [depth_zero, d.l]
  · rfl

def facade (i : ℤ) :
    d.press.Facade (x.slot.lane i)
      (X := fun r => (X.R i).floe p r (s.pin S i))
      (fun r => (surfaced R p).map ((X.R i).β r (s.pin S i))) where
  V r t q := (X.R i).beach p q.val r (d.signpost i t q)
  off r t q ne := by
    erw [d.press_edge q ne, signpost, _root_.ite_eq_right ne]
    exact x.edge_off (fun h => ne <| Subtype.ext h) i r
  at_p r t := by rw [signpost, _root_.ite_eq_left rfl]; rfl
  ferry r t := (x.m i).buoyant.beach_ferries Ω r (d.signpost i t)
  displays r := by
    simp_rw [signpost_zero]
    exact (x.m i).buoyant.beach_displays d.hp r (d.supported i)

@[instance_reducible]
def patch (i : ℤ) :
    Patch (x.slot.lane i) (d.press.fin.f i) :=
  { (d.facade i).patch with X := fun r => (X.R i).floe p r (s.pin S i) }

lemma arch (i : ℤ) (r : ℝ) :
    (d.patch i).emb r ≫ d.press.arch.f i =
      (surfaced R p).map ((X.R i).β r (s.pin S i)) :=
  (d.facade i).arch r

lemma cable_eq (i : ℤ) (r : ℝ) :
    (d.patch i).emb r ≫ d.press.emb.f i =
      (X.R i).cable p r (d.supported i) := by
  have : Mono ((zone X p).arch.f i) := (X.R i).mono_bayBetti p Ω
  apply (cancel_mono ((zone X p).arch.f i)).mp
  rw [assoc]
  exact (d.arch i r).trans ((X.R i).cable_arch p _).symm

lemma localize (i : ℤ) (r : ℝ) :
    (d.patch i).emb r ≫ d.press.fin.f i =
      (X.R i).flarp p p r (s.pin S i) := by
  refine (assoc _ (d.press.emb.f i) (((zone X p).fin d.here).f i)).symm.trans ?_
  rw [cable_eq]
  exact (X.R i).cable_loc p p _

lemma loc (i : ℤ) (r : ℝ) :
    (d.patch i).loc r = (x.m i).chord r
      (show s.pin S i (.finite p) ≤ -(x.l i) by rw [pin_finite, d.l]) := by
  apply (cancel_mono ((x.slot.lane i).U r 0).arrow).mp
  exact ((Patch.loc_arrow ..).trans (d.localize i r)).trans ((x.m i).chord_arrow ..).symm

end Drift

/-! ## Paired patches -/

section
variable (Y : Pair (Shore R) ℤ) (p : Nat.Primes) (a : ℤ → Caps)

abbrev floes (r : ℝ) := std (fun i => (Y.R i).floe p r (a i))

/-- Embedding into archimedean terms. -/
def emblem (r : ℝ) (i : ℤ) :
    (floes Y p a r i).pt ⟶ (veil Y p).complex.X i :=
  (floes Y p a r i).map (std (veil Y p).R i)
    ((surfaced R p).map ((Y.R _).β r (a _)))
    ((surfaced R p).map ((Y.R _).β r (a _)))

variable {Y p a}
abbrev Raft.rim (x : Raft Y p) (r : ℝ) (i : ℤ) :=
  (std (basin Y p p).R i).subSum (x.slot.U r 0 (i-1)) (x.slot.U r 0 i)

def Raft.cord (x : Raft Y p) (ok : ∀ i, a i (.finite p) ≤ -(x.l i))
    (r : ℝ) (i : ℤ) :
    (floes Y p a r i).pt ⟶ ((x.slot.term i).U r 0 : R.sat.RAb) :=
  (floes Y p a r i).map (x.rim r i)
    ((x.m _).chord r (ok _)) ((x.m _).chord r (ok _))

lemma Chart.ok {x : Raft Y p} (c : s.Chart S x) (i : ℤ) :
    s.pin S i (.finite p) ≤ -(x.l i) := by
  rw [pin_finite, c.l]
end

namespace Drift

variable {X : Pair (Restrict R Ω) ℤ} {x : Raft (unfurl X) p} (d : s.Drift S X x)

abbrev locCx : d.press.G.complex ⟶ (basin (unfurl X) p p).complex :=
  (Pair.complexFunctor _ _).map d.press.fin

abbrev archCx : d.press.G.complex ⟶ (veil (unfurl X) p).complex :=
  (Pair.complexFunctor _ _).map d.press.arch

@[instance_reducible]
def pair (i : ℤ) : Patch (x.slot.term i) (d.locCx.f i) :=
  { (d.patch _).sum (d.patch _)
      (std _ i) (std _ i) (fun r => floes (unfurl X) p (s.pin S) r i)
    with X := fun r => (floes (unfurl X) p (s.pin S) r i).pt }

lemma pair_arch (i : ℤ) (r : ℝ) :
    (d.pair i).emb r ≫ d.archCx.f i = emblem (unfurl X) p (s.pin S) r i := by
  change (floes (unfurl X) p (s.pin S) r i).map (std d.press.G.R i)
    ((d.patch (i-1)).emb r) ((d.patch i).emb r) ≫
    (std d.press.G.R i).map (std (veil (unfurl X) p).R i)
      (d.press.arch.f (i-1)) (d.press.arch.f i) = _
  erw [BinSum.map_map, d.arch, d.arch]
  rfl

lemma pair_loc (i : ℤ) (r : ℝ) :
    (d.pair i).loc r = x.cord d.ok r i := by
  refine ((d.patch _).sum_loc (d.patch _)
    (std _ i) (std _ i) (fun r => floes (unfurl X) p (s.pin S) r i) r).trans ?_
  erw [d.loc, d.loc]
  rfl

end Drift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings
