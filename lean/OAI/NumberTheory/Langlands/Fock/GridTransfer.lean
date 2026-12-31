module

public import OAI.NumberTheory.Langlands.DG.CellAc
public import OAI.NumberTheory.Langlands.Fock.GrSym.Transfer
public import OAI.NumberTheory.Langlands.Fock.Token.GridTag

/-!
# Graded extension on passive categories

If multiplication and comparison cells realize coherent operations on
generators, the induced operations remain coherent after extension to
diagrams. No higher associativity homotopies are required: we transfer the
equations by using a separate token for each independent input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

set_option backward.isDefEq.lazyProjDelta false
open DG _root_.CategoryTheory
open DG.Anchor

variable {ι : Type} {C : Finset ι → DGCat.{0}}

abbrev GrBin (C : Finset ι → DGCat.{0}) :=
  ∀ {i j k}, PCut i j k → Bia (C i) (C j) (C k)

abbrev grMul [∀ i, Stable (C i)] (m : GrBin C) :
    GrMul (fun i => BaseAc (C i)) :=
  fun p => (m p).biaf

/-- System of comparison cells. -/
structure Ornaments (m : GrBin C) where
  braiding : ∀ {i j k} (_ : PCut i j k), Cell2 (C i) (C j) (C k)
  associator : ∀ {i j k u v w} (_ : PCut i j u) (_ : PCut u k w)
    (_ : PCut j k v) (_ : PCut i v w), Cell3 (C i) (C j) (C k) (C w)
  br : ∀ {i j k} (p : PCut i j k), BrCell (m p) (m p.flip) (braiding p)
  ass : ∀ {i j k u v w} (p : PCut i j u) (q : PCut u k w)
    (r : PCut j k v) (s : PCut i v w),
    AssCell (m p) (m q) (m r) (m s) (associator p q r s)

open DG.Shape (Spl Coassoc Cocomm)

structure Pattern (K : Finset ι → DG.Shape) where
  split : ∀ {i j k} (_ : PCut i j k), Spl (K i) (K j) (K k)
  cocomm : ∀ {i j k} (p : PCut i j k), Cocomm (split p) (split p.flip)
  coassoc : ∀ {i j k u v w} (p : PCut i j u) (q : PCut u k w)
    (r : PCut j k v) (s : PCut i v w),
    Coassoc (split p) (split q) (split r) (split s)

namespace Ornaments

variable {m : GrBin C}

section

variable [∀ i, Stable (C i)] (t : Ornaments m)

def sym : GrSym (grMul m) where
  braid p := (t.br p).ac
  assoc p q r s := (t.ass p q r s).ac

theorem natural : t.sym.Natural where
  braid_nat p := (t.br p).natural
  assoc_nat p q r s := (t.ass p q r s).natural

end

variable {K : Finset ι → DG.Shape} {A : DGCat.{0}}
    (g : Pattern K) (a : ∀ i, Anchor (C i) (K i) A)
    {n : GrBin (fun (_ : Finset ι) => A)}

def OnBin (n : GrBin (fun (_ : Finset ι) => A)) (m : GrBin C) : Prop :=
  ∀ {i j k} (p : PCut i j k), Binary (a i) (a j) (a k) (g.split p) (n p) (m p)

/-- Extend the comparison cells. -/
structure Extends (s : Ornaments n) (t : Ornaments m) : Prop where
  bin : OnBin g a n m
  br : ∀ {i j k} (p : PCut i j k),
    LiftTwo (a i) (a j) (a k) (g.split p) (s.braiding p) (t.braiding p)
  ass : ∀ {i j k u v w} (p : PCut i j u) (q : PCut u k w)
    (r : PCut j k v) (h : PCut i v w),
    LiftThree (a i) (a j) (a k) (a w) (g.split p) (g.split q)
      (s.associator p q r h) (t.associator p q r h)

theorem extend (s : Ornaments n) (l : OnBin g a n m) :
    ∃ t : Ornaments m, Extends g a s t := by
  let t : Ornaments m := {
    braiding p := liftTwo (a _) (a _) (a _) (g.split p) (s.braiding p)
    associator p q r h :=
      liftThree (a _) (a _) (a _) (a _) (g.split p) (g.split q) (s.associator p q r h)
    br p := (is_liftTwo ..).braid (g.cocomm p) (l p) (l p.flip) (s.br p)
    ass p q r h := (is_liftThree ..).assoc (g.coassoc p q r h)
      (l p) (l q) (l r) (l h) (s.ass p q r h)
  }
  exact ⟨t,l,fun _ => is_liftTwo ..,fun _ _ _ _ => is_liftThree ..⟩

variable {g a} {E : Ac.{0}} {J : E ⥤ A.Obj}
    {μ : GrMul (fun (_ : Finset ι) => E)}

abbrev Wefts (J : E ⥤ A.Obj) (μ : GrMul (fun (_ : Finset ι) => E)) :=
  ∀ {i j k} (p : PCut i j k), Weft J (μ p)

abbrev products (P : Wefts J μ) : GrBin (fun (_ : Finset ι) => A) :=
  fun p => (P p).prod

/-- Comparison cells match generator data throughout. -/
structure Matches (P : Wefts J μ) (s : Ornaments (products P)) (S : GrSym μ) : Prop where
  br : ∀ {i j k} (p : PCut i j k),
    BrMatches (P p) (P p.flip) (S.braid p) (s.braiding p)
  ass : ∀ {i j k u v w} (p : PCut i j u) (q : PCut u k w)
    (r : PCut j k v) (h : PCut i v w),
    AssMatches (P p) (P q) (P r) (P h) (S.assoc p q r h) (s.associator p q r h)

open Token

variable [∀ i, Stable (C i)] {P : Wefts J μ}
    {s : Ornaments (products P)} {t : Ornaments m}

namespace Extends

variable (h : Extends g a s t) (S : GrSym μ)

def test : t.sym.Test S (Scenario E) where
  tag U x := Tag J (a _) U (baseObj x)
  mul := fun p => fun k => fun r s => join (P p) (h.bin p) k r s
  Ar i j f := Rel i j (baseMor f)

theorem tagged (n : ℕ) {i : Finset ι} (x : BaseAc (C i)) :
    GrSym.Tagged (h.test S) n x :=
  ⟨_, Token.tagged J (a i) n (baseObj x)⟩

variable [Stable A] {S}

theorem valid (d : Detects J) (k : Matches P s S) : (h.test S).Valid where
  ext f g e := baseMor_inj (Rel.ext f g d e)
  id i := rel_id i
  seq f g := by
    change Rel _ _ (baseMor _) _
    rw [baseMor_seq]
    exact Rel.seq f g
  mul := fun p => fun q => fun f g => by
    dsimp only [test, grMul]
    rw [baseMor_biaf]
    exact Rel.twin (P p) (h.bin p) q f g
  braid := fun p => fun q => fun i j => by
    change Rel _ _ (baseMor ((t.br p).ac ..).hom) _
    rw [BrCell.baseMor_ac]
    exact rel_braid (h.bin p) q (h.bin p.flip) (g.cocomm p) (k.br p) (h.br p) i j
  assoc := fun p q r u => fun l v w z => fun i j m => by
    change Rel _ _ (baseMor ((t.ass p q r u).ac ..).hom) _
    rw [AssCell.baseMor_ac]
    exact rel_assoc (h.bin p) l (h.bin q) (h.bin r) (h.bin u)
      (g.coassoc p q r u) (k.ass p q r u) (h.ass p q r u) v w z i j m

include h in
/-- Transfer coherence from generators to all diagrams. -/
theorem coherent (d : Detects J) (k : Matches P s S) (p : S.Coherent) :
    t.sym.Coherent :=
  t.natural.transfer p fun _ _ _ _ =>
    ⟨_, _, h.valid d k, h.tagged .., h.tagged .., h.tagged .., h.tagged ..⟩

end Extends
end Ornaments
end OAI.NumberTheory.Langlands.Fock
