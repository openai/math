module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Corps
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Compression of itinerary comparisons

Here is a way to read a multi-stage certified return.
For each coupon at root, get a coupon over the BUP and
coupons from the gifts on typical landing rows, with squares for the enhanced
coupons (hence including all-mask arrows). The final comparison
is another square, exact for S, and after both sides apply the
fleet posting `j` for T.
No claim of one simultaneous choice of landing testers
working for multiple comparisons.

The posting arrow of a trek also preserves the
prices against which comparisons are made.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Cache Sweep DG _root_.CategoryTheory Filter

attribute [local irreducible] Nick.pre Nick.post

section
variable {M : Type}

section
variable {X X' Y Y' C : DGCat.{0}}

lemma continue_square {a : Nick M X Y} {b : Nick M X' Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (s : a.Square b f g)
    (j : Y' ⟶ C) :
    a.Square (cut b j) f (g ≫ j) :=
  ⟨a.postComp .. ≪≫ Nick.postIso s.some _ ≪≫ (eqToIso (b.pre_post ..)).symm⟩

lemma replace_square {A B : DGCat.{0}}
    {a : Nick M X Y} {b : Nick M X' Y'}
    {c : Nick M A C} {d : Nick M B C}
    {f : X ⟶ X'} {g : Y ⟶ C} {e : Y' ⟶ C}
    {r : X' ⟶ A} {s : X' ⟶ B}
    (h : a.Square c (f ≫ r) g)
    (k : b.Square c r e)
    (l : b.Square d s e) :
    a.Square d (f ≫ s) g :=
  ⟨h.some ≪≫ c.preComp .. ≪≫
    Nick.preIso (k.some.symm ≪≫ l.some) _ ≪≫ (d.preComp ..).symm⟩

end

variable {I : Type} {U : UFrame I}
    {X Y : Dial} {x y : I → Dial} {C : DGCat.{0}}
    {K : BUP U (fun i => (x i).C)} {L : BUP U (fun i => (y i).C)}
    {d : Set (Task M)} {t : Task M} {a : Parcel M X Y} {b : ∀ i, Parcel M (x i) (y i)}
    {j : K.cat ⟶ C} {f : X.C ⟶ K.cat} {g : Y.C ⟶ L.cat}

lemma Returns.compress_S (r : Returns d b K L j a f g)
    (ht : t ∈ d) {w} {v} (hv : v ∈ (a t).S w) :
    Gift.Sample K L f g v (fun i => (b i t).S w) := by
  induction r with
  | scan h => exact (h t ht).S hv
  | step _ _ _ _ _ h _ ih =>
    obtain ⟨_, p, s⟩ := (h t ht).S hv
    obtain ⟨_, _, e, k⟩ := ih p
    exact ⟨_, _, s.comp e, k⟩

lemma Returns.compress_T (r : Returns d b K L j a f g)
    (ht : t ∈ d) {w} {v} (hv : v ∈ (a t).T w) :
    ∃ (z : Nick M K.cat K.cat) (p : Nick M K.pre K.pre),
      v.Square (cut z j) f (f ≫ j) ∧ p.Square z (.mk K.q) (.mk K.q) ∧
        ∀ᶠ i in U.f, ∃ z' ∈ (b i t).T w, p.Square z' (K.eval i).arr (K.eval i).arr := by
  induction r with
  | scan h =>
    obtain ⟨_, _, s, k⟩ := (h t ht).T hv
    exact ⟨_, _, continue_square s j, k⟩
  | step _ _ _ j' eq h _ ih =>
    obtain ⟨_, p, _, s, s'⟩ := (h t ht).T hv
    obtain ⟨_, _, e, k⟩ := ih p
    refine ⟨_, _, ?_, k⟩
    rw [Category.assoc, eq, ← Category.assoc]
    rw [eq] at e
    exact replace_square (continue_square s j') (continue_square s' j') e

lemma Gift.ScanDial.via {X' : Dial} {f : X.C ⟶ X'.C} {g : X'.C ⟶ K.cat}
    (s : X.Shows X' f 1) (d : ScanDial X' x K g) :
    ScanDial X x K (f ≫ g) :=
  ⟨d.fare, fun z => by simpa only [one_mul] using! (s z).trans (d.shows z)⟩

lemma Returns.scans (r : Returns d b K L j a f g) (ne : d.Nonempty) :
    Gift.ScanDial X x K f ∧ Gift.ScanDial Y y L g := by
  obtain ⟨t, ht⟩ := ne
  induction r with
  | scan h => exact ⟨(h t ht).showX, (h t ht).showY⟩
  | step _ _ _ _ _ h _ ih => exact ⟨ih.1.via (h t ht).showX, ih.2.via (h t ht).showY⟩

lemma Returns.rate (r : Returns d b K L j a f g) (ht : t ∈ d) :
    0 < (a t).rate ∧ Tendsto (fun i => (b i t).rate) U.f (nhds (a t).rate) := by
  induction r with
  | scan h => exact ⟨(h t ht).pos, (h t ht).rate⟩
  | step _ _ _ _ _ h _ ih =>
    rw [(h t ht).rate]
    exact ih

namespace Gift.ScanDial

/-- The dial of BUP prices against which a sampled comparison is made. -/
abbrev bulk (r : ScanDial X x K f) : Dial where
  C := K.cat
  price z := K.nowPrice (fun i => (x i).price z) (r.fare z).priced

lemma compares (r : ScanDial X x K f) :
    X.Shows r.bulk f 1 :=
  r.shows

lemma posts [BUP.Law] [U.CI]
    (r : ScanDial X x K f) (s : ScanDial Y y L g)
    {e : ∀ i, (x i).C ⟶ (y i).C}
    (h : ∀ᶠ i in U.f, (x i).Shows (y i) (e i) 1) :
    r.bulk.Shows s.bulk (K.send L id e) 1 :=
  fun z => (r.fare z).send_shows (s.fare z) tendsto_id (h.mono fun _ b => b z)

end Gift.ScanDial
end

open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {b : U.Branch V}
variable [Serre.Available.{0}] {σ : Shift c.years b d.years}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

variable {t : Twin} {F : Face} {s : ℕ → ℕ} {m : S.Records} {n : T.Records}
    {k : Kit}
variable {π : (W.bind R).Reindex V}
    {G : Face} {z : Ridge T V} {r : Route G z} {p : Pack S U}

variable [BareLaw] [EnlargeLaw] [BUP.Law] {j : Kit}

/-- At a width-preserving voyage, the final posting for a T comparison
preserves prices as well. -/
lemma Voyage.Runs.post {x : Beam F} {v : Voyage c U m d π n}
    (h : v.Runs x) (pos : x.Positive)
    (a : ∀ᶠ i in W.f, (d.pull (π.piece i)).years.Grown (R i) (d.pull (π.piece i)).p s F
      (n.pull (π.piece i)))
    (e : k.Edge j) :
    (h.shows k e.src).bulk.Shows (h.shows j e.tgt).bulk (k.growBook j d π F n) 1 := by
  have := h.ci
  exact Gift.ScanDial.posts _ _ (a.mono fun _ b => e.shows pos b)

variable {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [RoofLaw] [Probe.PricingAPI]

lemma Thermo.Trek.post {o : Thermo t} {τ : Task Z}
    {g : Grant Z c.years U m} {u : Stages Z d r}
    {q : RowGrants Z d π z.data}
    (h : o.Trek s σ π r g u q τ)
    (e : k.Edge j) :
    (h.x.shows k e.src).bulk.Shows (h.x.shows j e.tgt).bulk (k.growBook j d π t.fx z.data) 1 :=
  h.x.post h.emit.src.ready.x (h.scan.rows.mono fun _ b => b.fx) e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
