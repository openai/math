module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Track
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Seat: building a raw action compatible with the upgrades

Notation here and downstream:

* `r`: raw coefficient cells, `cpx r` their stable completion.
* `X → P ← O`: map at each pin placement from full color X to full pin P,
  and from the original pin O to P. Stage H.
* `C → E ← D`: raw action targets, *before any evaluation*. D does not
  need prices. Stage U.
* `Cadence`: input action O to D, desired values F and G on X and P,
  explicit comparison isomorphisms (here and below via their Brand signatures).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

structure Cadence (r : Type) [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {I : Type} {X P O C E D : DGCat.{0}}
    (u : I → Enh X P) (d : Enh O P) (w : I → Enh C E) (n : Enh D E) where
  h : Act (cpx r) O D
  F : r → Enh X C
  G : r → Enh P E
  yellow : I → r → Brand (Enh X E)
  green : r → Brand (Enh O E)

variable {I : Type}

namespace Cadence

section
variable {X P O C E D : DGCat.{0}}
    {u : I → Enh X P} {d : Enh O P} {w : I → Enh C E} {n : Enh D E}
    (c : Cadence r u d w n)

structure Fits : Prop where
  yellow (i q) : (c.yellow i q).Fits ((w i).comp (c.F q)) ((c.G q).comp (u i))
  green (q) : (c.green q).Fits ((c.G q).comp d) (n.comp ((cells c.h).obj q))

/-- Word on an object square at source; moves (across yellow then
green) from the desired value to the pin-action value. -/
def flash (i : I) (x : X.Obj) (o : O.Obj) (b : Brand P.Obj) (q : r) : Brand E.Obj :=
  vertex x (c.yellow i q) * push (c.G q) b * vertex o (c.green q)

def Lit (x : X.Obj) : Prop :=
  ∀ {q q' : r} (f : q ⟶ q'), ∃ a : (c.F q).ob x ⟶ (c.F q').ob x, ∀ i,
    ∃ (o : O.Obj) (b : Brand P.Obj), b.Fits ((u i).ob x) (d.ob o) ∧
      Across (c.flash i x o b q) (c.flash i x o b q')
        ((w i).h.map a) (n.h.map (atV ((cells c.h).map f) o))

variable (H : Stage u d)

/-- Corresponding word at the stage. -/
def path (i : I) (q : r) : Brand (Enh H.cat E) :=
  pre H.p (c.yellow i q) * post (c.G q) (bond H i) * pre (H.q i) (c.green q)

lemma Fits.flash {c : Cadence r u d w n} (h : c.Fits)
    (i : I) (x : X.Obj) (o : O.Obj) {b : Brand P.Obj}
    (hb : b.Fits ((u i).ob x) (d.ob o)) (q : r) :
    (c.flash i x o b q).Fits ((w i).ob ((c.F q).ob x))
      (n.ob (((cells c.h).obj q).ob o)) :=
  (((h.yellow i q).vertex x).trans (hb.push (c.G q))).trans ((h.green q).vertex o)

lemma path_vertex (i : I) (q : r) (x : H.cat.Obj) :
    vertex x (c.path H i q) =
      c.flash i (H.p.ob x) ((H.q i).ob x) (sig (H.glue i x)) q := by
  simp only [path, flash, map_mul, vertex_pre, vertex_post, bond_vertex]

lemma Fits.path {c : Cadence r u d w n} (h : c.Fits) (i : I) (q : r) :
    (c.path H i q).Fits ((w i).comp ((c.F q).comp H.p))
      (n.comp (((cells c.h).obj q).comp (H.q i))) := by
  have a := (h.yellow i q).pre H.p
  have b := (h.green q).pre (H.q i)
  simp only [DGCat.Obj.comp_assoc] at a b
  exact (a.trans ((bond_fits H i).post _)).trans b

/-- Seat's output comparisons:
`U.q i ∘ b ≅ h ∘ H.q i` as actions, and cell-level recovery of F up to iso,
with agreement over P/E witnessed by bond and path. -/
structure Carries (U : Stage w n) (b : Act (cpx r) H.cat U.cat)
    (a : r → Brand (Enh H.cat C)) (v : I → Brand (Act (cpx r) H.cat D)) : Prop where
  left (q) : (a q).Fits (U.p.comp ((cells b).obj q)) ((c.F q).comp H.p)
  right (i) : (v i).Fits (send (U.q i) b) (pull (H.q i) c.h)
  square (i q) :
    post (w i) (a q) * c.path H i q =
      pre ((cells b).obj q) (bond U i) *
        post n (vertex (cpx.single r q) (v i))

end
end Cadence

section

variable {Bx Bp : SealBase} (x : Seal Bx) (o p : Seal Bp)
    {C E D : DGCat.{0}} [Stable C] [Stable E]
    {u : I → Enh x.S p.S} {d : Enh o.S p.S}
    {w : I → Enh C E} {n : Enh D E}

/-- Price requirements. -/
structure Judging (ac : Set (Price C.triCat)) (ae : Set (Price E.triCat))
    (c : Cadence r u d w n) : Prop where
  color : Track x .full
  pin : Upgrade o p d
  finish : Finish ac
  pool : Pool ae
  displays (i) : Displays ac ae (w i)
  price : ClosePack x ac c.F
  pinPrice : ClosePack p ae c.G

def SeatGoal (H : Stage u d) (U : Stage w n) : Prop :=
  ∀ {ac : Set (Price C.triCat)} {ae : Set (Price E.triCat)}
    (c : Cadence r u d w n),
    Judging x o p ac ae c → c.Fits → (∀ j, c.Lit (x.gen.ob j)) →
      ∃ b a v, c.Carries H U b a v

end

section

variable {B : SealBase} (s : Seal B) {C E D : DGCat.{0}}
  {w : I → Enh C E} {n : Enh D E} (U : Stage w n)

/-- Given comparisons on the right and cellwise comparisons on the left,
require the square only on the level of seeds. -/
structure Refrain (b k : Act (cpx r) s.S U.cat)
    (a : r → Brand (Enh s.S C)) (v : I → Brand (Act (cpx r) s.S D)) : Prop where
  left (q) : (a q).Fits (U.p.comp ((cells b).obj q)) (U.p.comp ((cells k).obj q))
  right (i) : (v i).Fits (send (U.q i) b) (send (U.q i) k)
  square (i q j) :
    vertex (s.gen.ob j) (post (w i) (a q) * pre ((cells k).obj q) (bond U i)) =
      vertex (s.gen.ob j) (pre ((cells b).obj q) (bond U i) *
        post n (vertex (cpx.single r q) (v i)))

variable [Stable C] [Stable E]

/-- Repeat two raw actions on a source known to be a seal (direct suffices). -/
def RepeatGoal : Prop :=
  ∀ {m : Seal.Mode} {ac : Set (Price C.triCat)} {ae : Set (Price E.triCat)}
    {b k : Act (cpx r) s.S U.cat} {a v},
    Track s m → Finish ac → Finish ae → (∀ i, Displays ac ae (w i)) →
    ClosePack s ac (fun q => U.p.comp ((cells b).obj q)) →
    Refrain s U b k a v →
    ∃ z : Brand (Act (cpx r) s.S U.cat), z.Fits b k ∧
      (∀ q, post U.p (vertex (cpx.single r q) z) = a q) ∧
      (∀ i, post ((U.q i).post s.S.bar) z = v i)

end

class SeatLaw : Prop where
  seat {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r] {I : Type} [Nonempty I]
    {Bx Bp : SealBase} (x : Seal Bx) (o p : Seal Bp)
    {C E D : DGCat.{0}} [Stable C] [Stable E] [Stable D]
    {u : I → Enh x.S p.S} {d : Enh o.S p.S}
    {w : I → Enh C E} {n : Enh D E}
    (H : Stage u d) (U : Stage w n) : SeatGoal (r := r) x o p H U
  again {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r] {I : Type} [Nonempty I]
    {B : SealBase} (s : Seal B)
    {C E D : DGCat.{0}} [Stable C] [Stable E] [Stable D]
    {w : I → Enh C E} {n : Enh D E} (U : Stage w n) : RepeatGoal (r := r) s U

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
