module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.DProductDef
public import OAI.NumberTheory.Langlands.Moves
import OAI.NumberTheory.Langlands.DProduct
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Bounds on objects in an ultraproduct, and products

Raw representations transfer bounds to and from series. Thus:

* Moves gives a bounds transfer on objects with compatible representatives,
  no functor needed at the limit. Mutual moves over identities allow using
  the same BUP.
* A functor sending representatives to products (compatible with series)
  satisfies product rules if biexact.

No action or coherence assumptions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory Filter Topology

variable {I : Type} {U : UFrame I}
  {C D E : I → DGCat.{0}} [∀ i, Stable (C i)] [∀ i, Stable (D i)] [∀ i, Stable (E i)]
  {K : BUP U C} {L : BUP U D} {M : BUP U E}
  {s : Series U C} {t : Series U D} {w : Series U E}

lemma Matches.pass {r : Series U C} {a b c d} (m : K.Matches s)
    (h : s.Moves r (fun _ => 𝟭 _) a c) (h' : r.Moves s (fun _ => 𝟭 _) b d) :
    K.Matches r where
  priced := m.priced
  bulk _ := m.bulk.trans ⟨fun e => h.bulk e, fun e => h'.bulk e⟩
  neg _ e := (m.neg e).trans ⟨fun z => h.neg z,fun z => h'.neg z⟩

structure RawRep (K : BUP U C) (x : ∀ i, (C i).triCat) (X : K.cat.triCat) : Prop where
  bulk : K.Bulk x
  rep : Nonempty (K.ob ⟨x,bulk⟩ ≅ X)

lemma raw_ob (K : BUP U C) (x : K.pre.Obj) : K.RawRep x.1 (K.ob x) :=
  ⟨x.2,⟨Iso.refl _⟩⟩

noncomputable abbrev Matches.quotePrice (m : K.Matches s) := K.price s m.priced

variable [Law] [U.CI]

lemma Matches.exists_rawRep (m : K.Matches s) (X : K.cat.triCat) :
    ∃ x, K.RawRep x X := by
  obtain ⟨x,e⟩ := m.valid.exists_rep X
  exact ⟨x.1,x.2,e⟩

namespace RawRep

variable {x X} (hx : K.RawRep x X) (m : K.Matches s)
include hx

lemma charge : m.quotePrice.Z X = s.Z x :=
  (m.quotePrice.Z_iso hx.rep.some).symm.trans (m.charge _)

lemma tendsto_charge :
    Tendsto (fun i => (s.d i).Z (x i)) U.f (𝓝 (m.quotePrice.Z X)) :=
  hx.charge m ▸ (m.bulk.mp hx.bulk).tendsto_Z

lemma mass : m.quotePrice.mass X = s.mass x :=
  (m.quotePrice.mass_iso hx.rep.some).symm.trans (m.mass _)

lemma r (p) : m.quotePrice.r p X = s.r p x :=
  (m.quotePrice.r_iso p hx.rep.some).symm.trans (m.r p _)

lemma ge {p} : m.quotePrice.Ge p X ↔ s.Ge p x := by
  rw [Price.ge_iff_r, (m.bulk.mp hx.bulk).ge_iff_r]
  simp_rw [hx.r m]

lemma low {p} : m.quotePrice.Low p X ↔ s.Low p x := by
  rw [Price.low_iff_r, (m.bulk.mp hx.bulk).low_iff_r]
  simp_rw [hx.r m]

variable {G δ k} (n : L.Matches t) (h : s.Moves t G δ k)
    {Y} (hy : L.RawRep (fun i => (G i).obj (x i)) Y)
include h hy

lemma move_mass : n.quotePrice.mass Y ≤ k * m.quotePrice.mass X := by
  rw [hx.mass m, hy.mass n]
  exact h.mass (m.bulk.mp hx.bulk)

lemma move_ge {p} (g : m.quotePrice.Ge p X) : n.quotePrice.Ge (p-δ) Y :=
  (hy.ge n).mpr (h.ge (m.bulk.mp hx.bulk) ((hx.ge m).mp g))

lemma move_low {p} (g : m.quotePrice.Low p X) : n.quotePrice.Low (p+δ) Y :=
  (hy.low n).mpr (h.low (m.bulk.mp hx.bulk) ((hx.low m).mp g))

end RawRep

lemma Matches.pass_sends {r : Series U C} (m : K.Matches s) (n : K.Matches r) {δ k}
    (h : s.Moves r (fun _ => 𝟭 _) δ k) :
    m.quotePrice.Sends n.quotePrice (𝟭 _) δ where
  ge _ X := by
    obtain ⟨_,hx⟩ := m.exists_rawRep X
    exact hx.move_ge m n h hx
  low _ X := by
    obtain ⟨_,hx⟩ := m.exists_rawRep X
    exact hx.move_low m n h hx

lemma product_of_rep (m : K.Matches s) (n : L.Matches t) (o : M.Matches w)
    (F : K.cat.triCat ⥤ L.cat.triCat ⥤ M.cat.triCat)
    {G} (h : s.Product t w G)
    (left : ∀ Y, TriCat.Exact (F.flip.obj Y))
    (right : ∀ X, TriCat.Exact (F.obj X))
    (pair : ∀ {x X y Y}, K.RawRep x X → L.RawRep y Y →
      M.RawRep (fun i => ((G i).obj (x i)).obj (y i)) ((F.obj X).obj Y)) :
    m.quotePrice.Product n.quotePrice o.quotePrice F where
  left := left
  right := right
  charge X Y := by
    obtain ⟨x,hx⟩ := m.exists_rawRep X
    obtain ⟨y,hy⟩ := n.exists_rawRep Y
    rw [hx.charge m, hy.charge n, (pair hx hy).charge o]
    exact h.charge (m.bulk.mp hx.bulk) (n.bulk.mp hy.bulk)
  ge _ _ X Y a b := by
    obtain ⟨x,hx⟩ := m.exists_rawRep X
    obtain ⟨y,hy⟩ := n.exists_rawRep Y
    exact ((pair hx hy).ge o).mpr
      (h.ge (m.bulk.mp hx.bulk) (n.bulk.mp hy.bulk) ((hx.ge m).mp a) ((hy.ge n).mp b))
  low _ _ X Y a b := by
    obtain ⟨x,hx⟩ := m.exists_rawRep X
    obtain ⟨y,hy⟩ := n.exists_rawRep Y
    exact ((pair hx hy).low o).mpr
      (h.low (m.bulk.mp hx.bulk) (n.bulk.mp hy.bulk) ((hx.low m).mp a) ((hy.low n).mp b))

end OAI.NumberTheory.Langlands.BUP
