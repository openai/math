module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Salon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Splice
import OAI.NumberTheory.Langlands.Orbit
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Finite contrast of sights

For a mesh thinner than anything from the original cabin, we have
the following for the thin slot policy: given any finite list of salon
arrows, their vector of ranks belongs to the closed convex hull of
vectors for endpoint policies.

Also, normalized ranks are unchanged if we only vary the padding:
in one year this follows from the **same** witness functions
certifying gap readings at all slots, and the formula at a component
depending only on the slot position and thickness. Use this when
comparing with a single unpadded slot from the mesh; then equal
paddings can be used throughout an exact filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Salon

open Filter ArithmeticShtukas.Wedge
open scoped Ac ENNReal

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {b : I → Bench} {H D D' : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {n' : Air U D'}
variable {p : Paper R} {s : p.Storage}
variable (q : Salon e m s)

def observe (v : Reel e m p n) : Sight q.cat :=
  ⟨_, q.realize v⟩

private def playtest {X Y : q.cat} (f : Mor X Y) : Test e m p where
  src := X.val
  tgt := Y.val
  f := f.val
  visible := f.property
  fin := ne_top_of_le_ne_top (q.tame X.property) ((elen _).rk_le_src _)

private lemma rank_eq {X Y : q.cat} (f : Mor X Y) (v : Reel e m p n) :
    (len (q.observe v).H.C).rk ((q.observe v).read.map f) = (q.playtest f).read v :=
  congrArg ENNReal.toReal ((elen _).precomp_rk (foyer _).incl_exact ((q.realize v).map f))

lemma thin_of_contrast {P : Program e m p n'} {v : Reel e m p n}
    (h : P.Contrast v True) :
    (q.observe v).Thin (fun i => q.observe (P.play i)) := by
  intro L _ l S T f a
  simp only [rank_eq]
  exact h.exists_pick _ l (.inr trivial) a

lemma thin_of_scores (v : Reel e m p n) (v' : Reel e m p n')
    (h : ∀ i (t : Score (e i) (p.ink i)),
      n.factor i * t.weight (v.film i) = n'.factor i * t.weight (v'.film i)) :
    (q.observe v).Thin (fun _ : Unit => q.observe v') := by
  intro L _ l S T f a
  simp only [rank_eq]
  have hh (t : Test e m p) : t.read v = t.read v' :=
    tendsto_nhds_unique ((t.tendsto v).congr fun i => h i _) (t.tendsto v')
  intro lt
  simp only [hh] at lt
  exact ⟨(), lt⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Salon

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season
open LatticeModifications Place Supply PIT Coat
open scoped Ac
open Wedge

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {r : x.Forms t} {j : x.Season}

open Filter Timbral Tyrol Splice

variable {v : t.Valid} {rd : x.RawD s r}

private lemma pad_score {i} (k : Cabin) (b : k.Reindex x.cabin)
    {K K' : t.Pad k} (z : t.Exposure (x.dBand i) k K) (z' : t.Exposure (x.dBand i) k K')
    (hz : z.z = z'.z) (ht : z.t = z'.t)
    (u : Coat.Score (j.eyes t i) ((rd.paper v j.L).ink i)) :
    j.factor i / z.scale * u.weight ((t.slotProbe v _ _ k b z).film (j.level i)) =
      j.factor i / z'.scale * u.weight ((t.slotProbe v _ _ k b z').film (j.level i)) := by
  obtain ⟨g, _, test⟩ := squint_test u
  rw [test, test]
  obtain ⟨w, c⟩ := (v.valid (x.dBand i)).cert _ g
  have gap := tendsto_nhds_unique ((c.slot b z).congr (fun s => by rw [hz, ht])) (c.slot b z')
  convert congrArg (fun x => j.factor i / (j.level i).val * x) gap using 1 <;> ring

variable (j U rd v)

lemma sight_pad (k : Cabin) (b : k.Reindex x.cabin) (e : Bool)
    (a a' : I → Pack (chart p) k) (hs : ∀ i, (a i).spin = (a' i).spin)
    (ht : ∀ i, (a i).time = (a' i).time) :
    (j.sight U rd v (.slot k b e a)).Thin
      (fun _ : Unit => j.sight U rd v (.slot k b e a')) :=
  (j.lobby U rd v).thin_of_scores
    ((x.pose v (.slot k b e a)).reel j U rd)
    ((x.pose v (.slot k b e a')).reel j U rd)
    (fun i => pad_score k b
      ((a i).shoot t v (x.isle i) e) ((a' i).shoot t v (x.isle i) e)
      (congrArg ((x.isle i).turns e) (hs i)) (ht i))

omit [QLinear B.N] in
private lemma splice_thin (e : Bool) (i) (a : Span) :
    ((mesh x.cabin (chart p) a).shoot t v (x.isle i) e).Thin (first x.cabin) := by
  intro δ pos
  change ∀ᶠ j in x.cabin.V.f, ∀ᶠ k in (fiber x.cabin).f,
    (mesh x.cabin (chart p) a).time ⟨j, k⟩ < δ j
  refine .of_forall fun j => ?_
  have h := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp
    (thin_fiber x.cabin (chart p) a j)
  filter_upwards [h.eventually (eventually_gt_atTop (a.val / δ j))] with k hk
  rw [Pack.time, div_lt_iff₀ ((mesh _ _ _).copies_pos _), mul_comm]
  exact (div_lt_iff₀ (pos j)).mp hk

lemma sight_thin (e : Bool) (a : I → Span) :
    (j.sight U rd v (Splice.thin x.cabin (chart p) e a)).Thin
      (fun σ => j.sight U rd v (.ep e σ)) :=
  (j.lobby U rd v).thin_of_contrast (P := j.orbit v rd U e)
    (v := (x.pose v (Splice.thin _ _ e a)).reel j U rd)
    (j.slot_contrast v rd (first x.cabin)
      (fun i => (mesh x.cabin _ (a i)).shoot t v (x.isle i) e)
      (.of_forall fun _ => ⟨_, rfl⟩)
      (fun _ => .of_forall fun i => splice_thin v e i _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season
