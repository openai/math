module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Read
public import OAI.NumberTheory.Langlands.AssemblyImage
public import OAI.NumberTheory.Langlands.Measured.Measured

/-!
# Action on syntax by reading and graph transfer

Assume a trace pairing with all graphs and congruence for arrows agreeing
after evaluation at almost every index. Use syntax also for frames, accounting
for all coherence morphisms of the row functor. This gives the law in OC Input.
Height, nonzero and calibration still need a check against the factory.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac
open Filter Graph Read OC

attribute [local instance] Measured.rows

variable {R : Arith}

variable {F : LField} {B : Type} {a : Assay F B} [DecorKit]
  {S : LMS a.fabric.C}
  (T : RowFun (decor S).C R.B) (s : Scale)

namespace Song

@[instance_reducible] def reg : R.Bundle := (T.row (parse S .reg).r).bdl

@[instance_reducible] def bundle (x : Syntax) := x.bundle (reg T)

def frame (x : Syntax) :
    (generize T).toTFun.Frame (parse S x).r.obj (bundle T x).gen :=
  Syntax.ind (.unit _) (.refl _ _) (fun _ _ _ p q => p.sum q) (fun _ _ p q => p.tensor q) x

theorem rank (x : Syntax) : (bundle T x).rank = (parse S x).r.dim :=
  (R.rank_iso (frame T x).iso).trans ((generize T).row_dim _)

theorem rank_reg : (reg T).rank = 1 :=
  (rank T .reg).trans a.dim_reg

@[instance_reducible] def over (x : Syntax) : (generize T).Over (parse S x).r where
  row :=
    { obj := (bundle T x).gen
      grade := ()
      active := show 0 < (bundle T x).rank by rw [rank]; exact Row.dim_pos _ }
  iso := ⟨(frame T x).iso, rfl⟩

end Song

variable {X : Step → LMS a.C} {Y : LMS R.G}

structure Song (P : Pairing (generize T) X Y) : Prop where
  inj : Function.Injective s.K
  total : P.AllGraphs
  congr {A D} {u : (generize T).Over A} {v : (generize T).Over D} {k}
    {f g h j} (hf : P.GraphRel u v k f h) (hg : P.GraphRel u v k g j)
    (he : ∀ᶠ i in s.U, a.ev f (size s i) = a.ev g (size s i)) : h = j

namespace Song

variable {T s} (P : Pairing (generize T) X Y)
variable {x y z : Syntax}

def Aligned (x y : Syntax) (M : Mat (x.space s) (y.space s) F)
    (h : Mor (bundle T x).gen (bundle T y).gen) : Prop :=
  ∃ k f, (parse S x).Reads (parse S y) f M ∧ P.GraphRel (over T x) (over T y) k f h

@[instance_reducible] def action (s : Scale) : SyntaxAction s F R where
  reg := reg T
  map x y M := Classical.epsilon (Aligned P x y M)

variable {P} (h : Song T s P)
  {M N : Mat (x.space s) (y.space s) F}

include h

lemma eq_of_aligned {b d} (hb : Aligned P x y M b) (hd : Aligned P x y N d)
    (he : ∀ᶠ i in s.U, M i = N i) : b = d := by
  obtain ⟨_, _, hm, hb⟩ := hb
  obtain ⟨_, _, hn, hd⟩ := hd
  exact h.congr hb hd (he.mono fun _ => hm.same hn)

lemma map_eq {b} (hb : Aligned P x y M b) : (action P s).map x y M = b :=
  h.eq_of_aligned (Classical.epsilon_spec ⟨b, hb⟩) hb (.of_forall fun _ => rfl)

lemma graph {f} (k : (parse S x).r.Same (parse S y).r)
    (hm : (parse S x).Reads (parse S y) f M) :
    P.GraphRel (over T x) (over T y) k f ((action P s).map x y M) := by
  obtain ⟨b, hb⟩ := h.total (over T x) (over T y) k (parse S x).clear (parse S y).clear f
  have he : (action P s).map x y M = b := h.map_eq ⟨k, f, hm, hb⟩
  exact he.symm ▸ hb

lemma aligned (hm : M.Integral) : Aligned P x y M ((action P s).map x y M) := by
  obtain ⟨_, hm⟩ := hm
  obtain ⟨_, hf, _⟩ := exists_read h.inj (parse S x) (parse S y) hm
  exact ⟨_, _, hf, h.graph ((parse S x).same _ hm.grade) hf⟩

lemma add (hm : M.Integral) (hn : N.Integral) :
    (action P s).map x y (M + N) = (action P s).map x y M + (action P s).map x y N := by
  obtain ⟨_, _, f, i⟩ := h.aligned hm
  obtain ⟨_, _, g, j⟩ := h.aligned hn
  exact h.map_eq ⟨_, _, f.add g, i.add h.total (parse S x).clear (parse S y).clear j⟩

lemma seq {N : Mat (y.space s) (z.space s) F} (hm : M.Integral) (hn : N.Integral) :
    (action P s).map x z (M.seq N) = (action P s).map x y M ≫ₐ (action P s).map y z N := by
  obtain ⟨_, _, f, i⟩ := h.aligned hm
  obtain ⟨_, _, g, j⟩ := h.aligned hn
  exact h.map_eq ⟨_, _, f.seq g,
    i.seq h.total (parse S x).clear (parse S y).clear (parse S z).clear j⟩

/- Small helper to phase the defeq check in tensor transfer. -/
omit h in
private lemma adjust {A D : Row (decor S).C} {b c : Row R.G} {k : A.Same D} {f}
    {i i' : b.Iso ((generize T).row A)} {j j' : c.Iso ((generize T).row D)}
    {g : Mor b.obj c.obj} (l : i = i') (r : j = j') :
    P.GraphRel ⟨b, i⟩ ⟨c, j⟩ k f g → P.GraphRel ⟨b, i'⟩ ⟨c, j'⟩ k f g := by
  rw [l, r]
  exact id

omit h in
private lemma over_tensor :
    ((over T x).mul (over T y)).iso = (over T (.tensor x y)).iso := rfl

lemma tensor {w} {N : Mat (z.space s) (Syntax.space w s) F} (hm : M.Integral) (hn : N.Integral) :
    (action P s).map (.tensor x z) (.tensor y w) (M.tensor N) =
      (action P s).map x y M ⊗ₐ (action P s).map z w N := by
  obtain ⟨k, _, f, i⟩ := h.aligned hm
  obtain ⟨l, _, g, j⟩ := h.aligned hn
  refine h.map_eq ⟨k.mul l, _, f.tensor g k l, ?_⟩
  apply adjust (over_tensor (T := T) (x := x) (y := z))
    (over_tensor (T := T) (x := y) (y := w))
  exact i.tensor h.total
    (parse S x).clear (parse S y).clear (parse S z).clear (parse S w).clear j

lemma via_lift (k : (parse S x).r.Same (parse S y).r)
    {f : Mor (parse S x).r.obj (parse S y).r.obj} {g}
    (l : (frame T x).Lifts (frame T y) f g)
    (r : (parse S x).Reads (parse S y) (bareMap f) M) :
    (action P s).map x y M = g :=
  h.map_eq ⟨k, _, r, P.graphRel_of_lifts (parse S x).clear (parse S y).clear l⟩

lemma assoc (x y z : Syntax) :
    (action P s).map (.tensor (.tensor x y) z) (.tensor x (.tensor y z)) (.assoc _ _ _) =
      (tAssoc (bundle T x).gen (bundle T y).gen (bundle T z).gen).hom :=
  h.via_lift (Row.Iso.mulAssoc (parse S x).r (parse S y).r (parse S z).r).same
    ((frame T x).lifts_tAssoc (frame T y) (frame T z))
    ((parse S x).reads_assoc s (parse S y) (parse S z))

theorem law : (action P s).Law Mat.Integral where
  congr hm hn := h.eq_of_aligned (h.aligned hm) (h.aligned hn)
  add := h.add
  seq := h.seq
  tensor {x y z w M N} hm hn := by
    have conv (x y : Syntax) (M : Mat (x.spaceRaw s) (y.spaceRaw s) F)
        (h : M.Integral) : Mat.Integral (X := x.space s) (Y := y.space s) M := by
      obtain ⟨b, h⟩ := h
      exact ⟨b, { h with grade :=
        (x.spaceRaw_grade s).symm.trans (h.grade.trans (y.spaceRaw_grade s)) }⟩
    exact h.tensor (conv x y M hm) (conv z w N hn)
  assoc := h.assoc
  id x := h.via_lift .rfl (frame T x).lifts_aid ((parse S x).reads_id s)
  braid x y := h.via_lift (Row.Iso.mulComm (parse S x).r (parse S y).r).same
    ((frame T x).lifts_tBraid (frame T y)) ((parse S x).reads_braid s (parse S y))
  lUnit x := h.via_lift (Row.Iso.oneMul (parse S x).r).same
    (frame T x).lifts_tLUnit ((parse S x).reads_left s)
  rUnit x := h.via_lift (Row.Iso.mulOne (parse S x).r).same
    (frame T x).lifts_tRUnit ((parse S x).reads_right s)
  fst x y k := h.via_lift (x := .bip x y k)
    ((parse S x).same (parse S y) k).left.symm
    ((frame T x).lifts_fst (frame T y)) ((parse S x).reads_fst s (parse S y) k)
  snd x y k := h.via_lift (x := .bip x y k)
    ((parse S x).same (parse S y) k).right.symm
    ((frame T x).lifts_snd (frame T y)) ((parse S x).reads_snd s (parse S y) k)

end Song
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Song

open scoped Ac
open Filter Graph Read OC

attribute [local instance] Measured.rows

variable {R : Arith}

section
variable {C : Ac} [Tensor C] [Rows C] {T : RowFun C R.B}
  {A D : C} {L N : R.B}

/-- Generic frame induced by some integral isomorphism of bundles. -/
def Promoted (G : (generize T).toTFun.Frame A (R.gen L)) : Prop :=
  ∃ b : T.toTFun.Frame A L, R.gen.map b.iso.hom = G.iso.hom

lemma promoted_refl (T : RowFun C R.B) (A) :
    Promoted (T := T) (L := T A) (.refl _ A) :=
  ⟨.refl _ A, R.gen.map_aid _⟩

lemma promoted_unit (T : RowFun C R.B) :
    Promoted (T := T) (L := tUnit R.B) (.unit _) := by
  refine ⟨.unit _, ?_⟩
  exact (Mor.aid_seq (R.gen.map T.unit.hom)).symm

variable {G : (generize T).toTFun.Frame A (R.gen L)}
  {H : (generize T).toTFun.Frame D (R.gen N)}

lemma Promoted.sum (g : Promoted G) (h : Promoted H) :
    Promoted (L := bip L N) (G.sum H) := by
  obtain ⟨b, hb⟩ := g
  obtain ⟨c, hc⟩ := h
  refine ⟨b.sum c, ?_⟩
  apply bip.ext_out
  · have hi : R.gen.map (bip.inl : Mor L (bip L N)) = bip.inl :=
      Arith.Bundle.map_inl L N
    erw [← (G.lifts_inl H).eq, ← hi, ← R.gen.map_seq, ← (b.lifts_inl c).eq,
      R.gen.map_seq, hb]
    rfl
  · have hi : R.gen.map (bip.inr : Mor N (bip L N)) = bip.inr :=
      Arith.Bundle.map_inr L N
    erw [← (G.lifts_inr H).eq, ← hi, ← R.gen.map_seq, ← (b.lifts_inr c).eq,
      R.gen.map_seq, hc]
    rfl

lemma Promoted.tensor (g : Promoted G) (h : Promoted H) :
    Promoted (L := L ⊗ₒ N) (G.tensor H) := by
  obtain ⟨b, hb⟩ := g
  obtain ⟨c, hc⟩ := h
  refine ⟨b.tensor c, ?_⟩
  change R.gen.map (b.iso.hom ⊗ₐ c.iso.hom ≫ₐ (T.mul _ _).hom) =
    G.iso.hom ⊗ₐ H.iso.hom ≫ₐ aid _ ≫ₐ R.gen.map (T.mul _ _).hom
  have e : R.gen.map (b.iso.hom ⊗ₐ c.iso.hom) =
      R.gen.map b.iso.hom ⊗ₐ R.gen.map c.iso.hom :=
    Arith.Bundle.map_tensor _ _ _ _ _ _
  erw [R.gen.map_seq, e, hb, hc, Mor.aid_seq]

end

variable {F : LField} {B : Type} {a : Assay F B} [DecorKit]
  {S : LMS a.fabric.C} (T : RowFun (decor S).C R.B)

lemma promoted (x : Syntax) :
    Promoted (L := (bundle T x).inB) (frame T x) := by
  induction x using Syntax.ind with
  | unit => exact promoted_unit T
  | reg => exact promoted_refl T _
  | bip _ _ _ i j => exact i.sum j
  | tensor _ _ i j => exact i.tensor j

lemma promoted_sum (x y : Syntax) (k : (parse S x).r.Same (parse S y).r) :
    ∃ e : IsoA ((bundle T x).bip (bundle T y)).inB (T.row k.sum).obj,
      R.gen.iso e = ((over T x).sum (over T y) k).iso.toIsoA := by
  have h := (promoted T x).sum (promoted T y)
  obtain ⟨e, he⟩ := h
  exact ⟨e.iso, IsoA.ext he⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Song
