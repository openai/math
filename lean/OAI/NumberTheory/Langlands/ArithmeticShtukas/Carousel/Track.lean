module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Action
public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.Price.RelationDef
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.BUPReflect
public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Close-price arrow lifting for seals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

variable {B : SealBase} {C D : DGCat.{0}} [Stable C] [Stable D]

/-- Convenient source for close-price arrow lifting. -/
structure Track (s : Seal B) (m : Seal.Mode) : Prop where
  spec : s.Spec m
  regular (i : B.I) : (s.price i).Regular
  graph : ∃ G : Graph, B.K = G.shape
  narrow (a b : B.K.Obj) (ε : ℝ) : 0 < ε →
    ∃ (i : B.I) (t : ℝ), (s.price i).High t (s.gen.ob a) ∧
      (s.price i).Low (t+ε) (s.gen.ob b)

/-- We will test displacements towards prices drawn from a set.
Every member must be complete; need not be connected. -/
structure Finish (A : Set (Price C.triCat)) : Prop where
  complete {Q} : Q ∈ A → Q.Complete

def Displays (A : Set (Price C.triCat)) (H : Set (Price D.triCat)) (p : Enh C D) : Prop :=
  ∀ Q ∈ A, ∃ R ∈ H, Q.Display R p.h

variable (s : Seal B) (A : Set (Price C.triCat))

def Gap (F G : Enh s.S C) (δ : ℝ) : Prop :=
  ∀ i, ∃ Q ∈ A, ∃ a b, a+b ≤ δ ∧
    (s.price i).SendsHigh Q F.h a ∧ (s.price i).SendsLow Q G.h b

structure Poised (F : Enh s.S C) : Prop where
  bounded (i : B.I) : ∃ Q ∈ A, (s.price i).MapBounded Q F.h
  gap {ε : ℝ} : 0 < ε → Gap s A F F ε

structure ClosePair (F G : Enh s.S C) : Prop where
  first : Poised s A F
  second : Poised s A G
  gap : ∃ δ < 1, Gap s A F G δ

structure ClosePack {r : Type} (F : r → Enh s.S C) : Prop where
  poised (q) : Poised s A (F q)
  gap (q q') : ∃ δ < 1, Gap s A (F q) (F q') δ

variable {s A}

lemma ClosePack.pair {r : Type} {F : r → Enh s.S C} (h : ClosePack s A F) (q q') :
    ClosePair s A (F q) (F q') :=
  ⟨h.poised q,h.poised q',h.gap q q'⟩

structure Pool (A : Set (Price C.triCat)) : Prop extends Finish A where
  close {P} : P ∈ A → ∀ {Q}, Q ∈ A → ∃ k, P.Close Q k

/-- BUP comparison square for the direct pin's inclusion in its upgrade. Only
needed for one price and an arrow restriction lift. -/
def Return (o p : Seal B) (d : Enh o.S p.S) : Prop :=
  ∃ (i : B.I) (I : Type) (U : UFrame I), Nonempty U.CI ∧
    ∃ (K : BUP U (fun _ => o.S)) (L : BUP U (fun _ => p.S)),
      K.Mirror (o.price i) ∧ L.Mirror (p.price i) ∧
      ∃ R : p.S ⟶ K.cat, DMap.mk d ≫ R = K.diagonal ∧
        R ≫ K.send L id (fun _ => DMap.mk d) = L.diagonal

structure Upgrade (o p : Seal B) (d : Enh o.S p.S) : Prop where
  pin : Track p .full
  original : o.Spec .direct
  display (i) : (o.price i).Display (p.price i) d.h
  compare : Nonempty (d.comp o.gen ≅ p.gen)
  back : Return o p d

/-- Key consequences of closing displacements by price pairs. -/
structure Separates (s : Seal B) (F G : Enh s.S C) : Prop where
  noNeg : (s.S ⇉ C).NoNeg F G
  ext : ∀ {u v : F ⟶ G}, (∀ i, atV u (s.gen.ob i) = atV v (s.gen.ob i)) → u = v

/-- Across a target-price display: to lift an arrow it's enough to lift
its values at seeds. -/
structure Spots (s : Seal B) (p : Enh C D) (F G : Enh s.S C) : Prop where
  after : Separates s (p.comp F) (p.comp G)
  lift (v : p.comp F ⟶ p.comp G)
    (u : ∀ i, F.ob (s.gen.ob i) ⟶ G.ob (s.gen.ob i))
    (ok : ∀ i, p.h.map (u i) = atV v (s.gen.ob i)) :
    ∃ f : F ⟶ G, ∀ i, atV f (s.gen.ob i) = u i
  faithful : Function.Injective (fun f : F ⟶ G => postMap p f)

/-- Across direct→full, arrow restriction is bijective. -/
structure Returns (o p : Seal B) (d : Enh o.S p.S) (F G : Enh p.S C) : Prop where
  before : Separates o (F.comp d) (G.comp d)
  bijective : Function.Bijective (fun f : F ⟶ G => preMap d f)

class JackLaw : Prop where
  separates {B : SealBase} {s : Seal B} {m : Seal.Mode} {C : DGCat.{0}} [Stable C]
    {A : Set (Price C.triCat)} {F G : Enh s.S C} :
    Track s m → Finish A → ClosePair s A F G → Separates s F G
  spots {B : SealBase} {s : Seal B} {m : Seal.Mode} {C D : DGCat.{0}} [Stable C] [Stable D]
    {A : Set (Price C.triCat)} {H : Set (Price D.triCat)}
    {p : Enh C D} {F G : Enh s.S C} :
    Track s m → Finish A → Finish H → Displays A H p → ClosePair s A F G →
      Spots s p F G
  returns {B : SealBase} {o p : Seal B} {d : Enh o.S p.S}
    {C : DGCat.{0}} [Stable C] {A : Set (Price C.triCat)} {F G : Enh p.S C} :
    Upgrade o p d → Pool A → ClosePair p A F G → Returns o p d F G

/-! ### Basic changes in the displacement estimates -/

variable {δ : ℝ} {F G : Enh s.S C}

lemma Gap.iso (h : Gap s A F G δ)
    {F' G'} (f : F ≅ F') (g : G ≅ G') : Gap s A F' G' δ := by
  intro i
  obtain ⟨Q, q, a,b,w,hi,lo⟩ := h i
  exact ⟨Q,q,a,b,w,
    fun _ x y => Q.high_iso (hi y) ((underlyingIso f).app x),
    fun _ x y => Q.low_iso (lo y) ((underlyingIso g).app x)⟩

lemma Poised.iso (h : Poised s A F) (e : F ≅ G) : Poised s A G where
  bounded i := by
    obtain ⟨Q,q,b⟩ := h.bounded i
    exact ⟨Q,q,b.of_iso (underlyingIso e)⟩
  gap t := (h.gap t).iso e e

lemma ClosePair.iso (h : ClosePair s A F G)
    {F' G'} (f : F ≅ F') (g : G ≅ G') : ClosePair s A F' G' where
  first := h.first.iso f
  second := h.second.iso g
  gap := by obtain ⟨δ,l,w⟩ := h.gap; exact ⟨δ,l,w.iso f g⟩

variable {B' : SealBase}

def Covers (t : Seal B') (s : Seal B) (f : Enh t.S s.S) : Prop :=
  ∀ i, ∃ j, (t.price i).Display (s.price j) f.h

variable {t : Seal B'} {f : Enh t.S s.S}

lemma Gap.pre (h : Gap s A F G δ) (e : Covers t s f) :
    Gap t A (F.comp f) (G.comp f) δ := by
  intro i
  obtain ⟨j,d⟩ := e i
  obtain ⟨Q,q,a,b,w,hi,lo⟩ := h j
  refine ⟨Q,q,a,b,w,?_⟩
  rw [DGCat.Obj.comp_h,DGCat.Obj.comp_h]
  exact ⟨fun _ _ x => hi (d.high x), fun _ _ x => lo (d.low x)⟩

lemma Poised.pre (h : Poised s A F) (e : Covers t s f) : Poised t A (F.comp f) where
  bounded i := by
    obtain ⟨j,d⟩ := e i
    obtain ⟨Q,q,b⟩ := h.bounded j
    exact ⟨Q,q, by rw [DGCat.Obj.comp_h]; exact d.mapBounded.trans b⟩
  gap u := (h.gap u).pre e

lemma ClosePair.pre (h : ClosePair s A F G) (e : Covers t s f) :
    ClosePair t A (F.comp f) (G.comp f) where
  first := h.first.pre e
  second := h.second.pre e
  gap := by obtain ⟨δ,l,w⟩ := h.gap; exact ⟨δ,l,w.pre e⟩

variable {N : Set (Price D.triCat)} {p : Enh C D}

lemma Gap.post (h : Gap s A F G δ) (d : Displays A N p) :
    Gap s N (p.comp F) (p.comp G) δ := by
  intro i
  obtain ⟨Q,q,a,b,w,hi,lo⟩ := h i
  obtain ⟨P,r,e⟩ := d Q q
  refine ⟨P,r,a,b,w,?_⟩
  rw [DGCat.Obj.comp_h,DGCat.Obj.comp_h]
  exact ⟨fun _ _ x => e.high (hi x), fun _ _ x => e.low (lo x)⟩

lemma Poised.post (h : Poised s A F) (d : Displays A N p) :
    Poised s N (p.comp F) where
  bounded i := by
    obtain ⟨Q,q,b⟩ := h.bounded i
    obtain ⟨P,r,e⟩ := d Q q
    exact ⟨P,r, by rw [DGCat.Obj.comp_h]; exact b.trans e.mapBounded⟩
  gap u := (h.gap u).post d

lemma ClosePair.post (h : ClosePair s A F G) (d : Displays A N p) :
    ClosePair s N (p.comp F) (p.comp G) where
  first := h.first.post d
  second := h.second.post d
  gap := by obtain ⟨δ,l,w⟩ := h.gap; exact ⟨δ,l,w.post d⟩

lemma closePack {r : Type} {F : r → Enh s.S C}
    (h : ∀ q q', ClosePair s A (F q) (F q')) : ClosePack s A F :=
  ⟨fun q => (h q q).first, fun q q' => (h q q').gap⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
