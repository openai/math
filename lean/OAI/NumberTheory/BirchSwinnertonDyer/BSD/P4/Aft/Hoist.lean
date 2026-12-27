module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Heave

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {I : Type} {b : Budget I} {s t : I → Set ℝ}
variable {V : Primary} {X Y : I → Raw C.R.W.AQ}

local notation "M" => C.R.paletteAQ.live

lemma match_towed (a : b.Fits fun i => (X i).shape) (y : Seen C b s Y)
    {Z : I → Raw C.R.W.AQ} (z : Seen C b t Z)
    {A : Neg V s X Y} {B : Neg V t X Z}
    (hs : ∀ i, (s i).Countable) (ht : ∀ i, (t i).Countable)
    (l : b.Light) (h : Towed b A) (k : Towed b B) :
    Pitch.Match b A B :=
  Pitch.match_of_laced (twin (canon V)) A B a y.fits z.fits
    (Towed.bridge _ hs ht l h k (towed_N V l)) (Towed.bridge _ ht hs l k h (towed_N V l))

structure Rig (V : Primary) (b : Budget I) (s : I → Set ℝ)
    (X : I → Raw C.R.W.AQ) where
  P : I → Pool C
  disj i : Disjoint (s i) (P i).supp
  light : b.Light
  seen : Seen C b s X

namespace Rig

variable (q : Rig V b s X)

abbrev shore (i) := s i ∪ (q.P i).supp
abbrev see := seen_N V q.P q.light
lemma cross (i) : Cross (M (s i)) (M (q.P i).supp) (M (q.shore i)) :=
  (M).crossUnion (q.disj i)


abbrev pair (i) :=
  ((q.cross i).kron.obj (q.seen.lift i) (q.see.lift i)).raw
lemma pair_seen : Seen C b q.shore q.pair :=
  q.seen.tensor q.cross q.see

abbrev knot (i) : Knot (X i) (loaded V q.P i) (q.pair i) :=
  Knot.ofIso (q.cross i) (A := q.seen.lift i) (B := q.see.lift i) (Iso.refl _)

def label (i) : (q.knot i).Label :=
  Knot.label_refl ..

section
variable (i : I) (p : Nat.Primes)

abbrev cr := (Plus C p).crossUnion (q.disj i)
abbrev lx := (q.seen.over i).toFinitePlus p
abbrev ly := (q.see.over i).toFinitePlus p
abbrev st := Pool.simple_unit_finite C p
abbrev occ := (q.P i).jetN_over V p

def cols :=
  ((q.label i).tight.push _).columns ((st (C := C) p).tight _)
    (q.cr i p) (q.lx i p) (q.occ i p)

lemma lo (l x y) : ((q.cols i p).row l).matrix x y =
    ((X i).toFinite p).proj x y.1 * (((q.P i).jetN V p).row l).matrix () y.2 :=
  ((q.label i).push _).map ((st _).label _) (q.cr i p) (q.lx i p)
    ((st _).over _) (q.lx i p).id ((q.occ i p).row l) (x, ()) y


lemma hi (v y x) : ((q.cols i p).col v).matrix y x =
    ((X i).toFinite p).proj y.1 x * (((q.P i).jetN V p).col v).matrix y.2 () :=
  ((st _).label _).map ((q.label i).push _) (q.cr i p) (q.lx i p) (q.ly i p)
    (q.lx i p).id ((q.occ i p).col v) y (x, ())

lemma over : (q.cols i p).Over (Plus C p (q.shore i)) := by
  constructor
  · intro v y x
    rw [hi]
    exact mul_mem ((q.cr i p).left (q.lx i p ..)) ((q.cr i p).right ((q.occ i p).col v ..))
  · intro l x y
    rw [lo]
    exact mul_mem ((q.cr i p).left (q.lx i p ..)) ((q.cr i p).right ((q.occ i p).row l ..))

end

abbrev pitch : Neg V q.shore X q.pair := ⟨q.cols,q.over⟩

private lemma left {d} {B : Profile C d t} {A : Profile C d (waters q.P)}
    {A' : Profile C d q.shore} (h : Laced b A B)
    (f : ∀ i, A'.slot i → A.slot i)
    (r c : ∀ i, A'.slot i → (X i).shape)
    (g : ∀ i x p k, A'.vec i x p k =
      ((X i).toFinite p).proj (r i x) (c i x) * A.vec i (f i x) p k) :
    Laced b A' B := by
  intro _ z x y
  have m := sight_drops (q.seen.id.reindex z) (fun j => r _ (x j)) (fun j => c _ (x j))
  refine ((m.mono (fun _ => Set.subset_union_left.trans Set.subset_union_left)).mul
    ((h z (fun j => f _ (x j)) y).mono (fun _ =>
      Set.union_subset_union Set.subset_union_right (Set.Subset.refl _)))).congr fun j p => ?_
  simp_rw [g, mul_assoc, Finset.mul_sum]
  rfl

lemma towed : Towed b q.pitch := by
  intro R hd d e
  have h := towed_N V q.light q.P R (fun i => (hd i).mono_left Set.subset_union_right) e
  constructor
  · exact left q (A' := q.pitch.low (twin e)) h.1
      (fun _ x => ((),x.2.2)) (fun _ => Prod.fst) (fun _ x => x.2.1)
      (fun i x p _ => q.lo i p _ x.1 x.2)
  · exact left q (A' := q.pitch.high (twin e)) h.2
      (fun _ x => (x.1.2, ())) (fun _ x => x.1.1) (fun _ => Prod.snd)
      (fun i x p _ => q.hi i p _ x.1 x.2)

end Rig


theorem hoist {A : Neg V s X Y} (hs : ∀ i, (s i).Countable)
    (x : Seen C b s X) (y : Seen C b s Y)
    (l : b.Light) (h : Towed b A)
    (P : I → Pool C) (hd : ∀ i, Disjoint (s i) (P i).supp) :
    ∃ k : ∀ i, Knot (X i) (loaded V P i) (Y i),
      (∀ i, (k i).Tight) ∧
      (∀ i, (k i).Over (M (s i ∪ (P i).supp))) ∧
      Knot.Tame C.R.W.plotAQ b k ∧
      ∀ i p v, (Knot.waist _ _).map ((k i).push (C.R.af p)) (𝟙 _)
        (((P i).jetN V p).col v) = (A.cols i p).col v := by
  let q : Rig V b s X := ⟨P,hd,l,x⟩
  obtain ⟨e,a,c,d⟩ := match_towed x.fits q.pair_seen y
    (fun i => (hs i).union (P i).countable_supp) hs l q.towed h
  have eq : (fun i => q.shore i ∪ s i) = q.shore := funext fun _ =>
    Set.union_eq_self_of_subset_right Set.subset_union_left
  rw [eq] at a c
  refine ⟨_,fun i => (q.label i).tight.post (e i).hom_inv_id (e i).inv_hom_id,
    fun i => ((q.label i).over (q.pair_seen.over i)).post (a.over i) (c.over i),
    (Knot.Tame.of_label q.label q.pair_seen.good).post a.good c.good,?_⟩
  intro i p v
  have g : (((q.knot i).post (e i).hom (e i).inv).push (C.R.af p)).hom =
      ((q.knot i).push (C.R.af p)).hom ≫ (e i).hom.toFinite p :=
    Proj.Hom.ext_matrix (Matrix.map_mul (f := C.R.af p)
      (L := (e i).hom.matrix) («M» := (q.knot i).hom.matrix))
  rw [Knot.map,g, ← Category.assoc _ _ ((e i).hom.toFinite p),
    ← Category.assoc _ _ ((e i).hom.toFinite p)]
  exact d i p v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
