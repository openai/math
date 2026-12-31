module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NarrowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MosaicChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RetractNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling.Rack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ZoomBack
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Glyphs: clearing Ink to degree tests

Reduce Sheltered despecialization recut (`NarrowAPI`) to a coherent problem
in the full arithmetic model: clear each Ink rank condition into differences
of image degrees on bundle tests (glyphs). View the tiled presentation itself
as coker of another glyph. Formulate `Want` (exact glyph tests and tiled
presentation from near solutions) and prove germ reflection of solutions.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow

open CategoryTheory.Langlands

open Law

structure Glyph (R : Arith) (ι : Type) where
  src : R.Bundle
  tgt : R.Bundle
  col : Option ι → Mor src.obj tgt.obj

variable {R S : Arith} {ι κ : Type}

namespace Glyph

variable (g : Glyph R ι)

def map (m : Map R S) : Glyph S ι :=
  ⟨m.bundle g.src, m.bundle g.tgt, fun i => m.c.map (g.col i)⟩

variable [Fintype ι] {X : R.C} (x : ι → Mor X X)

def draw : Mor (g.src.obj ⊗ₒ X) (g.tgt.obj ⊗ₒ X) :=
  ∑ i, g.col i ⊗ₐ Ink.adjoin x i

def mass : ℝ := R.deg (g.draw x).range.obj

end Glyph

theorem drange_square {A : Ac.{0}} [Abel A] {F : AF A R.C} (h : F.Exact)
    {X Y : A} {V W : R.C} (e : IsoA (F X) V) (j : IsoA (F Y) W)
    {f : Mor X Y} {g : Mor V W} (hg : F.map f ≫ₐ j.hom = e.hom ≫ₐ g) :
    R.deg (F f.range.obj) = R.deg g.range.obj := by
  apply R.deg_iso
  refine ((h.map_monic f.range.incl_monic).seq j.hom_monic).iso g.range.incl_monic ?_
  rw [Sb.range_incl, ← (h.map_epic f.factor_epic).range_seq, ← Mor.seq_assoc,
    ← F.map_seq, Mor.factor_incl, hg, e.hom_epic.range_seq]

section

variable (s : (Map.id R).Spec)

abbrev incl (R : Arith) := (Map.id R).disjIncl
abbrev rg (R : Arith) := R.ratClass.genT.toAF

private def tiltIso (X : (Map.id R).Disj) {Y : R.G} (A : R.C) (u : IsoA Y (R.η A)) :
    IsoA (incl R (s.act X Y)) (A ⊗ₒ incl R X) :=
  (((incl R).iso (s.act.iso (.refl _) u)).trans (s.tensor X A)).trans (tBraid ..)

private theorem spin (X : (Map.id R).Disj) {Y : R.G} (A B : R.C)
    (u : IsoA Y (R.η A)) (v : IsoA Y (R.η B)) (x : Mor X X)
    (b : Mor Y Y) (c : Mor A B) (h : b ≫ₐ v.hom = u.hom ≫ₐ R.η.map c) :
    (incl R).map (s.act.map x b) ≫ₐ (tiltIso s X B v).hom =
      (tiltIso s X A u).hom ≫ₐ c ⊗ₐ (incl R).map x := by
  change _ ≫ₐ ((incl R).map (s.act.map (aid X) v.hom) ≫ₐ _ ) ≫ₐ _ =
    (((incl R).map (s.act.map (aid X) u.hom) ≫ₐ _) ≫ₐ _) ≫ₐ _
  simp only [Mor.seq_assoc]
  have hs : s.act.map x b ≫ₐ s.act.map (aid X) v.hom =
      s.act.map (aid X) u.hom ≫ₐ s.act.map x (R.η.map c) := by
    rw [← BiAF.map_seq, ← BiAF.map_seq, h, Mor.aid_seq, Mor.seq_aid]
  rw [← Mor.seq_assoc, ← AF.map_seq, hs, AF.map_seq, Mor.seq_assoc]
  erw [raₐ% s.tensor_nat, tBraid_nat]
  rfl

def post {A B : Ac.{0}} (F : AF A B) {X : A} (x : ι → Mor X X) :=
  fun i => F.map (x i)

lemma adjoin_post {A B : Ac.{0}} (F : AF A B) {X : A} (x : ι → Mor X X) (i : Option ι) :
    Ink.adjoin (post F x) i = F.map (Ink.adjoin x i) := by
  cases i
  · exact (F.map_aid _).symm
  · rfl

theorem ink_glyph [Fintype ι] {Y : R.RatCat} (b : Option ι → Mor Y Y) :
    ∃ g : Glyph R ι, ∀ (X : (Map.id R).Disj) (x : ι → Mor X X),
      (len _).rk (Ink.eval s.ratAct.toBiAF x b) = g.mass (post (incl R) x) := by
  let p : Fmt R.RatCat (Option ι) := ⟨_,_,b⟩
  obtain ⟨q,⟨j⟩⟩ := portSurj_rat R p
  let e := ((Fmt.Iso.ofAI q R.genericIso).trans (j.map (rg R))).symm
  refine ⟨⟨q.src,q.tgt,fun i => R.obj.map (q.arr i)⟩, fun X x => ?_⟩
  unfold Glyph.mass Glyph.draw
  exact drange_square (f := Ink.eval s.ratAct.toBiAF x b) (F := incl R)
    ((Map.id R).freshSub.incl_exact)
    (tiltIso s X _ e.src) (tiltIso s X _ e.tgt) (by
      erw [Ink.eval, AF.map_sum, Mor.sum_seq, Mor.seq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adjoin_post]
      exact spin s X _ _ _ _ _ _ _ (e.intertwine i))

end

structure Twin (R : Arith) (ι : Type) where
  front : Glyph R ι
  back : Glyph R ι

def Twin.map (p : Twin R ι) (m : Map R S) : Twin S ι :=
  ⟨p.front.map m,p.back.map m⟩

variable [Fintype ι]

def Twin.cost (p : Twin R ι) {X : R.C} (x : ι → Mor X X) : ℝ :=
  |p.front.mass x - p.back.mass x|

section

variable (s : (Map.id R).Spec)

private theorem ink_scalar {Y : R.RatCat} (b : Mor Y Y) :
    ∃ g : Glyph R ι, ∀ (X : (Map.id R).Disj) (x : ι → Mor X X),
      (len _).rk (s.ratAct.map (aid X) b) = g.mass (post (incl R) x) := by
  let c : Option ι → Mor Y Y := fun i => Option.elim i b (fun _ => 0)
  obtain ⟨g,h⟩ := ink_glyph s c
  refine ⟨g, fun X x => ?_⟩
  rw [← h, Ink.eval,Fintype.sum_option]
  have z (f : Mor X X) : s.ratAct.map f (0 : Mor Y Y) = 0 := by
    simpa using s.ratAct.map_add f (0 : Mor Y Y) 0
  simp [c,Ink.adjoin,z]

theorem twinned {Y : R.RatCat} (k : Ink ι Y) :
    ∃ p : Bool → Twin R ι, ∀ (X : (Map.id R).Disj) (x : ι → Mor X X) (ε : ℝ),
      k.Near s.ratAct.toBiAF x ε ↔ ∀ b, (p b).cost (post (incl R) x) ≤ ε := by
  obtain ⟨a,ha⟩ := ink_glyph s k.b
  obtain ⟨b,hb⟩ := ink_glyph s k.d
  obtain ⟨c,hc⟩ := ink_scalar (ι := ι) s k.e
  obtain ⟨d,hd⟩ := ink_scalar (ι := ι) s (aid Y)
  refine ⟨fun g => if g then ⟨b,d⟩ else ⟨a,c⟩,fun X x ε => ?_⟩
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte, Twin.cost, Ink.Near,
    Ink.B, Ink.D, Ink.E, ← ha, ← hb, ← hc, ← hd, BiAF.map_aid, Length.rk_aid]

end

variable {X : R.C}

theorem Glyph.tensor (g : Glyph R ι) [IsTorsion X] (x : ι → Mor X X)
    (W : R.C) [IsBundle W] :
    g.mass (post (tRight W) x) = g.mass x * R.rk W := by
  have h := drange_square (R.exact_right W)
    (tAssoc ..) (tAssoc ..) (f := g.draw x) (g := g.draw (post (tRight W) x))
    (by
      unfold draw
      erw [AF.map_sum,Mor.sum_seq,Mor.seq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adjoin_post]
      exact tAssoc_nat ..)
  rw [mass, ← h]
  erw [R.deg_tensor_right, IsTorsion.rk_eq, zero_mul, zero_add]
  rfl

theorem Twin.tensor (p : Twin R ι) [IsTorsion X] (x : ι → Mor X X)
    (W : R.C) [IsBundle W] :
    p.cost (post (tRight W) x) = p.cost x * R.rk W := by
  unfold cost
  rw [Glyph.tensor,Glyph.tensor,← sub_mul,abs_mul,abs_of_nonneg (R.rk_nonneg _)]

def key (r : R.Radix) : Glyph R Unit where
  src := R.unit
  tgt := r.v.lineBundle 1
  col
  | none => r.b 1
  | some _ => -r.a 1

def Glyph.pulse (g : Glyph R Unit) (s : Mor X X) := g.draw (fun _ => s)

lemma key_pulse (r : R.Radix) (s : Mor X X) :
    (key r).pulse s = (tLUnit X).hom ≫ₐ r.bin 1 s := by
  unfold Glyph.pulse Glyph.draw
  rw [Fintype.sum_option, Fintype.sum_unique]
  change r.b 1 ⊗ₐ aid X + (-r.a 1) ⊗ₐ s = _
  unfold Radix.bin Radix.turn Radix.rise
  erw [Mor.seq_sub,IsoA.hom_inv_seq,raₐ% tLUnit_inv_nat s,IsoA.hom_inv_seq,
    wl_seq_wr,neg_tMap,sub_eq_add_neg]

def Opened (g : Glyph R Unit) (T : R.C) : Prop :=
  ∃ (V : R.N) (s : Mor V V), Tiling.Tiles₂ s ∧
    ∃ p : Mor (g.tgt.obj ⊗ₒ R.nObj V) T, ShortExactA (g.pulse (R.nObj.map s)) p

def Shelter (p : κ → Twin R ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (X : R.C) (x : ι → Mor X X), IsTorsion X ∧
    R.deg X = 1 ∧ Sheltered X ∧ IsZeroA (X ⊗ₒ X) ∧ ∀ i, (p i).cost x ≤ ε

def Print (g : Glyph R Unit) (p : κ → Twin R ι) : Prop :=
  ∃ (X : R.C) (x : ι → Mor X X), Opened g X ∧ R.deg X = 1 ∧ ∀ i, (p i).cost x = 0

def Want (R : Arith) : Prop :=
  ∀ (r : R.Radix) {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : κ → Twin R ι), Shelter p → Print (key r) p

section

variable [NeutralTensor R]

theorem Twin.unbase (p : Twin R.based ι) {X : R.based.C} (x : ι → Mor X X) :
    (p.map R.unbase).cost (post R.unbase.c x) = p.cost x := by
  have h (g : Glyph R.based ι) :
      (g.map R.unbase).mass (post R.unbase.c x) = g.mass x := by
    symm
    refine drange_square R.unbase.exactC (.refl _) (.refl _) (f := g.draw x) ?_
    erw [IsoA.refl_hom,IsoA.refl_hom,Mor.aid_seq,Mor.seq_aid]
    unfold Glyph.draw
    erw [AF.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjoin_post]
    rfl
  exact congrArg₂ (fun a b : ℝ => |a-b|) (h _) (h _)

theorem Shelter.unbase {p : κ → Twin R.based ι} (h : Shelter p) :
    Shelter (fun i => (p i).map R.unbase) := by
  intro ε he
  obtain ⟨X,x,t,d,⟨W,f,g⟩,z,h⟩ := h ε he
  refine ⟨_,post R.unbase.c x, ⟨R.unbase.g.map_isZero t.zero⟩,d,
    ⟨unbase_strong.neutral W,R.unbase.c.map f,R.unbase.exactC.map_epic g⟩,
    R.unbase.c.map_isZero z, fun i => ?_⟩
  rw [Twin.unbase]; exact h i

end

lemma thread {A : Ac.{0}} [Abel A] {V W T V' W' : A}
    {f : Mor V W} {p : Mor W T} {k : Mor V' W'}
    (h : ShortExactA f p) (i : IsoA V' V) (j : IsoA W' W)
    (hk : k ≫ₐ j.hom = i.hom ≫ₐ f) : ShortExactA k (j.hom ≫ₐ p) := by
  refine h.of_iso i.symm j.symm (.refl _) ?_ (by simp)
  change f ≫ₐ j.inv = i.inv ≫ₐ k
  apply j.hom_monic.cancel.mp
  simp [hk]

theorem Printed [NeutralTensor R] [Fintype κ] (w : Want R) (r : R.Radix)
    (p : κ → Twin R.based ι) (h : Shelter p) :
    ∃ (T : R.based.C) (x : ι → Mor T T), r.enter.Tiled T ∧ R.based.deg T = 1 ∧
      ∀ i, (p i).cost x = 0 := by
  obtain ⟨X,x,⟨V,s,u,q,e⟩,d,h⟩ := w r _ h.unbase
  rw [key_pulse] at e
  let W := R.baseNeutrals V
  let z := R.baseNeutrals.map s
  let f := r.enter.bin 1 (R.based.nObj.map z)
  let j := (tRight (R.nObj V)).iso (r.exitLine 1)
  have c : R.unbase.c.map f ≫ₐ j.hom = r.bin 1 (R.nObj.map s) := by
    let a := R.unbase.c.map (r.enter.a 1)
    let b := R.unbase.c.map (r.enter.b 1)
    let X := R.nObj V
    change (((tLUnit X).inv ≫ₐ b ▷ₐ X) -
      R.nObj.map s ≫ₐ (tLUnit X).inv ≫ₐ a ▷ₐ X) ≫ₐ (r.exitLine 1).hom ▷ₐ X = _
    simp only [Mor.sub_seq, Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq]
    unfold a b
    rw [r.exit_b zero_le_one, r.exit_a zero_le_one]
    rfl
  have e' := thread (k := R.unbase.c.map f) e (tLUnit _).symm j
    (c.trans (IsoA.inv_hom_seq ..).symm)
  let Y := r.enter.l 1 ⊗ₒ R.based.nObj W
  have y : Based X := (unbase_based Y).of_epi e'.epic
  let q₀ := j.hom ≫ₐ q
  let q' : Mor Y y.lift := q₀
  let x' : ι → Mor y.lift y.lift := x
  refine ⟨y.lift,x',⟨W,z,u.map R.baseNeutrals.toAF,q', ⟨e'.monic,e'.exact,e'.epic⟩⟩,d, fun i => ?_⟩
  rw [← Twin.unbase]; exact h i

private theorem holds_near {A K : Ac.{0}} [Abel K] [Measured K]
    {S : BiAF K A K} {Y : A} {T : K} {k : Ink ι Y} {x : ι → Mor T T}
    (h : k.Near S x 0) : k.Holds S x := by
  simpa [Ink.Near,Ink.Holds,sub_eq_zero] using h

theorem narrow [TileAPI] (w : ∀ (R : Arith) [Rich R] [DiagRet R], Want R) :
    NarrowAPI where
  recut {R} _ s _ _ _ _ _ k sol := by
    obtain ⟨S,_,_,rfl⟩ := HRich.model (R := R)
    obtain ⟨r⟩ := Rich.radix (R := S)
    choose p hp using fun i => twinned s (k i)
    have a : Shelter (Function.uncurry p) := by
      intro ε he
      obtain ⟨X,x,d,z,h⟩ := sol ε he
      exact ⟨_,post (incl S.based) x, inferInstance,d,z,
        ((Map.id S.based).isFresh_disjIncl X).zero_tensor (incl S.based X), fun (i,b) =>
        (hp i X x ε).mp (h i) b⟩
    obtain ⟨T,x,t,d,g⟩ := Printed (w S) r _ a
    refine ⟨r.enter, ⟨T,t.fresh⟩, x,t,d, fun i => holds_near ((hp i _ _ 0).mpr ?_)⟩
    exact fun b => (g (i,b)).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow

open Filter Tiling Law

variable {R S : Arith} {ι κ I : Type}

private lemma rack_in {n : ℕ} {V : R.N} {s : Mor V V}
    {W : R.C} {t : Mor W W} (r : Rack n (R.nObj.map s) t) :
    ∃ h : NeutralObj W, Nonempty (Rack n s (show Mor h.inN h.inN from t)) := by
  have a : r.col 0 ≫ₐ r.row 0 = aid _ := by simp [r.orth]
  have hm : (r.col 0).Monic := (show (r.col 0 ≫ₐ r.row 0).Monic from
    a.symm ▸ (IsoA.refl W).hom_monic).of_seq
  have he : (r.row 0).Epic := (show (r.col 0 ≫ₐ r.row 0).Epic from
    a.symm ▸ (IsoA.refl W).hom_epic).of_seq
  have hv := R.neutralObj_nObj V
  let p := r.row 0 ≫ₐ r.col 0
  have h : NeutralObj W :=
    (hv.range hv p).of_iso (hm.iso p.range.incl_monic (by
      rw [Sb.range_incl]
      exact (he.range_seq _).symm))
  exact ⟨h,⟨⟨r.col,r.row,r.orth,r.total,r.advance,r.wrap⟩⟩⟩

lemma tiles₂_in {V : R.N} {s : Mor V V}
    (h : Tiles₂ (R.nObj.map s)) : Tiles₂ s := by
  intro n
  obtain ⟨W,t,⟨r⟩,u⟩ := h n
  obtain ⟨e,q⟩ := rack_in r
  refine ⟨_,_,q, fun k => ?_⟩
  obtain ⟨A,b,⟨r'⟩⟩ := u k
  obtain ⟨_,z⟩ := rack_in (s := show Mor e.inN e.inN from t) r'
  exact ⟨_,_,z⟩

section

variable {l : Filter I} {m : Map R S} (e : ERet l m)

private lemma trace {X Y : S.C} (f : Mor X Y) :
    ∀ᶠ i in l, R.deg (e.c.map f i).range.obj = S.deg f.range.obj := by
  filter_upwards [e.exactC ⟨f.factor.ker.incl_monic, f.factor.exact_ker,f.factor_epic⟩,
    e.exactC f.range.short,
    e.c.map_seq f.factor f.range.incl,e.deg f.range.obj] with i a b c d
  rw [Mor.factor_incl] at c
  refine Eq.trans (R.deg_iso ((e.c.map f i).range.incl_monic.iso b.monic ?_)) d
  rw [Sb.range_incl,c,a.epic.range_seq]

private lemma sum_return {X Y : S.C} (s : Finset ι) (f : ι → Mor X Y) :
    ∀ᶠ i in l, e.c.map (∑ a ∈ s, f a) i = ∑ a ∈ s, e.c.map (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [e.c.map_add (0 : Mor X Y) 0] with i h
    simpa using h
  | @insert a s ha ih =>
    filter_upwards [ih,e.c.map_add (f a) (∑ b ∈ s, f b)] with i h k
    rw [Finset.sum_insert ha, Finset.sum_insert ha,k,h]

variable [Fintype ι] {X : S.C}

private theorem unroll (g : Glyph R ι) (x : ι → Mor X X) :
    ∀ᶠ i in l,
      ∃ (a : IsoA (g.src.obj ⊗ₒ e.c X i) (e.c (m.c g.src.obj ⊗ₒ X) i))
        (b : IsoA (g.tgt.obj ⊗ₒ e.c X i) (e.c (m.c g.tgt.obj ⊗ₒ X) i)),
        g.draw (fun j => e.c.map (x j) i) ≫ₐ b.hom =
          a.hom ≫ₐ e.c.map ((g.map m).draw x) i := by
  let A := g.src.obj
  let B := g.tgt.obj
  let c (j : Option ι) := m.c.map (g.col j) ⊗ₐ Ink.adjoin x j
  filter_upwards [e.isoC A,e.isoC B,
      e.c.iso_mul (m.c A) X,e.c.iso_mul (m.c B) X,
      eventually_all.mpr fun j => e.naturalC (g.col j),
      eventually_all.mpr fun j => e.c.mul_nat (m.c.map (g.col j)) (Ink.adjoin x j),
      e.c.map_aid X, sum_return e Finset.univ c] with i u v a b h k d t
  refine ⟨((tRight _).iso u.iso.symm).trans a.iso,
    ((tRight _).iso v.iso.symm).trans b.iso,?_⟩
  let y (j : ι) := e.c.map (x j) i
  change (∑ j, g.col j ⊗ₐ Ink.adjoin y j) ≫ₐ
    v.iso.inv ▷ₐ e.c X i ≫ₐ b.iso.hom =
    (u.iso.inv ▷ₐ e.c X i ≫ₐ a.iso.hom) ≫ₐ e.c.map (∑ j, c j) i
  rw [t,Mor.sum_seq,Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have z : Ink.adjoin y j = e.c.map (Ink.adjoin x j) i := by
    cases j
    · exact d.symm
    · rfl
  have w : e.c.map (m.c.map (g.col j)) i ≫ₐ v.iso.hom = u.iso.hom ≫ₐ g.col j := h j
  have w' : g.col j ≫ₐ v.iso.inv = u.iso.inv ≫ₐ e.c.map (m.c.map (g.col j)) i := by
    apply v.iso.hom_monic.cancel.mp
    simp [w]
  rw [z,raₐ% tMap_seq_tMap,Mor.seq_aid,w',Mor.seq_assoc]
  erw [← k j,raₐ% tMap_seq_tMap,Mor.aid_seq]
  rfl

lemma Twin.unroll (p : Twin R ι) (x : ι → Mor X X) :
    ∀ᶠ i in l, p.cost (fun j => e.c.map (x j) i) = (p.map m).cost x := by
  have h (g : Glyph R ι) :
      ∀ᶠ i in l, g.mass (fun j => e.c.map (x j) i) = (g.map m).mass x := by
    filter_upwards [Narrow.unroll e g x,trace e ((g.map m).draw x)] with i h d
    obtain ⟨a,b,h⟩ := h
    exact Eq.trans (drange_square (F := AF.id _) (fun _ _ _ _ _ z => z) a b h) d
  filter_upwards [h p.front,h p.back] with i u v
  exact congrArg₂ (fun a b : ℝ => |a-b|) u v

lemma Opened.unroll [CountableInterFilter l] {g : Glyph R Unit} (h : Opened (g.map m) X) :
    ∀ᶠ i in l, Opened g (e.c X i) := by
  obtain ⟨V,s,u,p,h⟩ := h
  let t := S.nObj.map s
  filter_upwards [Narrow.unroll e g (fun _ => t),e.exactC h,
    (u.map S.nObj).emap e.c.toEAF,e.neutral_c (S.neutralObj_nObj V)] with i j k f d
  obtain ⟨a,b,j⟩ := j
  let q : Mor d.inN d.inN := e.c.map t i
  exact ⟨_,q,tiles₂_in f,_,thread k a b j⟩

end

theorem Print.pull [Fintype ι] [Finite κ] {m : Map R S} (r : m.HasRet)
    {g : Glyph R Unit} {p : κ → Twin R ι}
    (h : Print (g.map m) (fun k => (p k).map m)) : Print g p := by
  obtain ⟨X,x,o,d,c⟩ := h
  obtain ⟨I,l,_,_,⟨e⟩⟩ := r
  suffices (∀ᶠ _ in l, Print g p) from this.exists.choose_spec
  filter_upwards [o.unroll e,e.deg X,eventually_all.mpr (fun k => (p k).unroll e x)]
    with i o u h
  exact ⟨_,_,o,u.trans d, fun k => (h k).trans (c k)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow
