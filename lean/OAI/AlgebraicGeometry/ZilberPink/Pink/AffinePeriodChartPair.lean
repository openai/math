module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AffinePeriodChart
public import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientComponentPair
public import OAI.AlgebraicGeometry.ZilberPink.Period.PairPlace

/-!
# Binary products
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG QuotientComponent Period.AffineSystem QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

/-- PointedDomain pair universal property. -/
def PointedDomain.Hom.join {a b c : PointedDomain} (f : c.Hom a) (g : c.Hom b) :
    c.Hom (a.pair b) where
  φ := f.φ.join g.φ
  plus_mem x := (a.D.plusBoth b.D (f.onPlus x) (g.onPlus x)).property
  map x := (f.map x, g.map x)
  equivariant h x := by
    rw [f.equivariant,g.equivariant]
    let w := a.D.plusBoth b.D (f.onPlus h) (g.onPlus h)
    change (f.onPlus h • _,g.onPlus h • _) =
      (a.D.plusFst b.D w • f.map x,a.D.plusSnd b.D w • g.map x)
    rw [show a.D.plusFst b.D w = f.onPlus h from Subtype.ext (fst_both ..),
      show a.D.plusSnd b.D w = g.onPlus h from Subtype.ext (snd_both ..)]
  compat x t := by
    change both (a.D.h (f.map x) t) (b.D.h (g.map x) t) = _
    rw [f.compat,g.compat]; rfl
  connected _ h := (PointedDomain.pair_mem ..).mpr ⟨f.connected h,g.connected h⟩

namespace AffinePeriodChart

section
variable {i j k : Type} (w : k ≃ i ⊕ j)

def pack (z : (i → ℂ) × (j → ℂ)) : k → ℂ := Sum.elim z.1 z.2 ∘ w

lemma pack_left (z) : cutL w (pack w z) = z.1 := by funext; simp [cutL,pack]
lemma pack_right (z) : cutR w (pack w z) = z.2 := by funext; simp [cutR,pack]
lemma pack_cut (x) : pack w (cutL w x, cutR w x) = x := cut_ext w (pack_left ..) (pack_right ..)

variable [Finite i] [Finite j] [Finite k]

lemma qmorph_pack : QMorph (pack w) := by
  apply qmorph_pi_iff.mpr
  intro a
  simp only [pack,Function.comp_apply]
  rcases w a with u|u
  · change QMorph (fun z : (i → ℂ) × (j → ℂ) => z.1 u); exact (qmorph_apply _).comp qmorph_fst
  · change QMorph (fun z : (i → ℂ) × (j → ℂ) => z.2 u); exact (qmorph_apply _).comp qmorph_snd

lemma iso_pack : IsoMorph (pack w) :=
  IsoMorph.mk (qmorph_pack w).morph (g := fun x => (cutL w x, cutR w x))
    ((morph_pi_iff.mpr fun _ => morph_apply _).prodMk
      (morph_pi_iff.mpr fun _ => morph_apply _))
    (fun z => Prod.ext (pack_left w z) (pack_right w z)) (pack_cut w)

end

variable {s : System} {i j k a : FI}
variable (l : AffinePeriodChart s i) (r : AffinePeriodChart s j) (w : k ≃ i ⊕ j)

@[implicit_reducible]
def pair : AffinePeriodChart s k where
  Y := l.Y × r.Y
  p := l.p.pair r.p
  M := l.M × r.M
  nonempty := ⟨(l.nonempty.some,r.nonempty.some)⟩
  e := Prod.map l.e r.e
  emb := l.emb.prodMap r.emb
  j := pack w ∘ Prod.map l.j r.j
  closed := (iso_pack w).closedImm.comp (l.closed.prodMap r.closed)
  cm z h := by
    have x := (l.p.left r.p).image_special h
    have y := (l.p.right r.p).image_special h
    rw [image_singleton] at x y
    exact (qmorph_pack w).map_qpt (qpt_prod_iff.mpr ⟨l.cm _ x,r.cm _ y⟩)

lemma mem_pair (x) : x ∈ (l.pair r w).base ↔ cutL w x ∈ l.base ∧ cutR w x ∈ r.base := by
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    exact ⟨⟨u,(pack_left _ (l.j u,r.j v)).symm⟩,⟨v,(pack_right _ (l.j u,r.j v)).symm⟩⟩
  · rintro ⟨⟨u,e⟩,⟨v,h⟩⟩
    exact ⟨(u,v), (congrArg (pack w) (Prod.ext e h)).trans (pack_cut ..)⟩

lemma left : Pipe (l.pair r w) l (cutL w) :=
  ⟨_,l.p.left r.p,Prod.fst,funext (fun z => pack_left w (l.j z.1,r.j z.2)),rfl⟩
lemma right : Pipe (l.pair r w) r (cutR w) :=
  ⟨_,l.p.right r.p,Prod.snd,funext (fun z => pack_right w (l.j z.1,r.j z.2)),rfl⟩

lemma pipe_pair (b : AffinePeriodChart s a) (f) :
    Pipe b (l.pair r w) f ↔ Pipe b l (cutL w ∘ f) ∧ Pipe b r (cutR w ∘ f) := by
  refine ⟨fun h => ⟨(l.left ..).comp h,(l.right ..).comp h⟩, ?_⟩
  rintro ⟨⟨g,c,u,j,e⟩,⟨h,d,v,k,m⟩⟩
  exact ⟨fun x => (g x,h x),
    ⟨c.hom.join d.hom, c.morph.prodMk d.morph,fun x => Prod.ext (c.sq x) (d.sq x)⟩,
    fun x => (u x,v x),funext fun x => cut_ext w
      ((congrFun j x).trans (pack_left w (l.j (u x),r.j (v x))).symm)
      ((congrFun k x).trans (pack_right w (l.j (u x),r.j (v x))).symm),
    funext fun x => Prod.ext (congrFun e x) (congrFun m x)⟩
