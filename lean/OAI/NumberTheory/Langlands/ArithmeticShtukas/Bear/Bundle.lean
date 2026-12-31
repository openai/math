module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Backed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Budding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Budding.Harvest
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.FamilyCost

/-! Bundling theorem from sensor cross data. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe _root_.Filter Lab

open scoped Ac

-- Eager projections cheaper on packed contexts
set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} {d : σ → ℕ} {G : Graph}

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {J : Heart} {H : I → Heart}
  {E : AF J.C (Heart.step U H).C}
  {S : I → Graph} {h : ∀ i, G.Dap (S i)}
  {R : Roll G (Line ℚ d) J.C}
  {r : ∀ i, Roll (S i) (Line ℚ d) (H i).C}
  {W : ∀ i, Roll G (Line ℚ d) (H i).C}

abbrev crate {ι : Type} {L : Lab ι} (U : UFrame I) (V : I → Venue L) :
    BUP U (fun i => (V i).C) := (Catalog.family U V).bup

variable [Fintype σ] {ι : Type} {L : Lab ι} {s : Stencil σ ι}
  {V : I → Venue L} {b : ℕ} {μ : I → ℝ}
  {v : G.Obj} {ok : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}

variable {w : Fenestration U E h R r W}
  {a : ∀ i, (h i).ok v}
  {good : I → Line ℚ d → Prop}
  {kr : ∀ i t, Sb ((r i).obj ((h i).obj v (a i)) t)}
  {y : ∀ i, (S i).Rep (V i).C.Obj}
  {Z' : ∀ i, (V i).C.Obj} {u' : ∀ i, (y i).obj ((h i).obj v (a i)) ⟶ Z' i}

theorem bundle_sample [Finite ι] [U.CI] [PackLaw] [PileLaw] [MintLaw]
    (es : E.Scales 1) (bud : Budding w v ok k a good kr)
    (high : ∀ᶠ t in probeHigh d, R.live v t ∧ ok t)
    (vb : ∀ᶠ i in U.f, (V i).P.Bench b) (cov : s.Covers L)
    (lim : Tendsto μ U.f (nhds 1))
    (rows : ∀ᶠ i in U.f, BrightRow (H := H i) (V i) s (μ i) (y i) (r i)
      ((h i).obj v (a i)) (u' i) (good i) (kr i))
    (x : G.Rep (crate U V).pre.Obj)
    (g : ∀ i, (h i).Gloss (x.post ((crate U V).eval i).h) (y i)) :
    ∃ Z : (crate U V).pre.Obj, ∃ u : x.obj v ⟶ Z,
      (∀ i, Align (((crate U V).eval i).h.map u) (u' i) ((g i).iso v (a i))) ∧
      Backed (H := J) (Catalog.family U V).book s (x.post (crate U V).q.h) R v
        ((crate U V).q.h.map u) ok k := by
  let Y i := (H i).mint
  have m (i) : (Y i).Good 1 := (H i).master.toGood
  have ml := fun i => (m i).metal
  obtain ⟨pile,val⟩ := PileLaw.pile U Y m
  let want (i) (j : Light (V i).C (Y i).metal d) :=
    Light.Shines j L s (V i).P.price (μ i) ∧
    Receives (Y := Y i) j (r i) (y i) _ (u' i) (good i) (kr i) ∧ Light.Lit j (Z' i)
  let j i := Classical.epsilon (want i)
  have all : ∀ᶠ i in U.f, want i (j i) := rows.mono fun i hi =>
    Classical.epsilon_spec (hi.light (m i))
  have sh : ∀ᶠ i in U.f, Light.Shines (j i) L s (V i).P.price (μ i) :=
    all.mono fun _ z => z.1
  have ar := arrayed vb ml sh lim
  have ip := (stock vb).inPrint
  obtain ⟨Z,u,peg,read⟩ :=
    bud.harvest high val x g (ar.spin ip cov) (all.mono fun _ z => z.2.1)
      (family_bulk vb ml sh lim cov (all.mono fun _ z => z.2.2))
  exact ⟨Z,u,peg,pile.mint.pull E,val.good.pull_one es,_,ar.shines ip,read⟩

private def adjust {G S : Graph} {C : Type} [SmallCategory C]
    {d : G.Dap S} {x x' : G.Rep C} {y : S.Rep C}
    (i : x ≅ x') (g : d.Gloss x' y) : d.Gloss x y where
  iso v a := Graph.Rep.isoAt i v ≪≫ g.iso v a
  nat {v w} e t a b := by
    change x.map e ≫ i.hom.app w ≫ _ = (i.hom.app v ≫ _) ≫ _
    rw [← Category.assoc,i.hom.naturality,Category.assoc,g.nat e t a b,Category.assoc]

variable {A : Scene L} {c : Seal.Mode} {f : G.Map A.seed}
    {F : (A.sec c).C ⟶ (Catalog.family U V).book.C}
    {X} {u : ((A.gen c).pre f).obj v ⟶ X} {rate : ℝ}

theorem sample [Finite ι] [U.CI] [PackLaw] [PileLaw] [CanvasLaw]
    (es : E.Scales 1) (bud : Budding w v ok k a good kr)
    (high : R.High)
    (vb : ∀ᶠ i in U.f, (V i).P.Bench b) (cov : s.Covers L)
    (lim : Tendsto μ U.f (nhds 1))
    (src : BrightRow (H := J) (A.sec c) s rate ((A.gen c).pre f) R v u ok k)
    (rows : ∀ᶠ i in U.f, BrightRow (H := H i) (V i) s (μ i) (y i) (r i)
      ((h i).obj v (a i)) (u' i) (good i) (kr i))
    (ready : A.Ready) (res : (A.gen c).Resolves f)
    (showF : ∀ ⦃z⦄, z ∈ L.tube →
      F.Shows ((A.sec c).P.price z) ((Catalog.family U V).book.P.price z) 1)
    (x : G.Rep (crate U V).pre.Obj)
    (peg : ((A.gen c).pre f).post F.h ≅ x.post (crate U V).q.h)
    (seat : ∀ i, x.post ((crate U V).eval i).h ≅ (h i).fill (y i)) :
    ∃ Z : (crate U V).pre.Obj, ∃ t : x.obj v ⟶ Z,
      Align (F.h.map u) ((crate U V).q.h.map t) (Graph.Rep.isoAt peg v) ∧
      (∀ i, Align (((crate U V).eval i).h.map t) (u' i)
        (Graph.Rep.isoAt (seat i) v ≪≫ (h i).iso _ v (a i))) := by
  obtain ⟨Z,t,l,r⟩ := bundle_sample es bud src.high vb cov lim rows x
    (fun i => adjust (seat i) ((h i).gloss _))
  exact ⟨Z,t,r.align src ready res cov showF high peg,l⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
