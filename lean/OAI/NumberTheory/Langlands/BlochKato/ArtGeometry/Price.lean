module

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.CycleData
public import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.SEPair.Turn
import OAI.NumberTheory.Langlands.AG.QC.BShortScheme
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES

/-!
# Independence of resolution

We need resolution independence for an additive function on constant-rank
bundles. An elementary variant of a K₀ resolution argument:

Call a price at length bound n the Euler sum over a resolution with at
most n terms (including degree zero).

* Extending M by a constant-rank bundle: if M has a price, at length
  bound n positive, then so does any such extension, and with the
  expected value. Indeed extend the first term by pullback.
* Hence, for a price at length bound n+1 (n positive), given by a
  resolution with term E in degree zero, we can replace E by a
  constant-rank bundle mapping onto it.
* Thus, to compare two prices, take common cover mapping onto the
  fibre product of their degree-zero terms over M. Reduce to comparing
  prices on a syzygy.
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open CategoryTheory AG Space QC Limits

set_option autoImplicit false

variable {k : Type} [CommRing k] {X : Space k} {M N : QC X}

@[expose] public def Covered (X : Space k) : Prop :=
  ∀ M : QC X, M.IsFinite → ∃ (E : Leaf X) (p : E.V ⟶ M), Epi p

public lemma rank_empty (h : IsZero M) : M.HasRank 0 := by
  intro A x
  have := zero_obj_subsingleton h x
  simpa using HasRank.of_basis (Module.Basis.empty (ι := Empty) (R := A) (M.obj x))

lemma Resolved.finite {l} (s : Resolved M l) : M.IsFinite := by
  cases s with
  | nil h => exact .zero h
  | @cons _ _ _ E _ p h =>
    have := h.epi_g
    exact E.rank.isBundle.isFinite.quotient p

variable {G : Type*} [AddCommGroup G] {f : Leaf X → G}

def Price (f : Leaf X → G) (n : ℕ) (M : QC X) (g : G) : Prop :=
  ∃ l : List (Leaf X), l.length ≤ n ∧ Resolved M l ∧ g = euler f l

def Adds (f : Leaf X → G) : Prop :=
  ∀ (E F H : Leaf X) (i : E.V ⟶ F.V) (p : F.V ⟶ H.V), BShort i p →
    f E + f H = f F

variable {g g' : G} {n : ℕ} {E : Leaf X}

lemma Price.zero (s : Price f 0 M g) : IsZero M ∧ g = 0 := by
  obtain ⟨l,len,h,rfl⟩ := s
  obtain rfl : l = [] := by simpa using len
  cases h with | nil t => exact ⟨t,rfl⟩

lemma Price.prepend {i : N ⟶ E.V} {p : E.V ⟶ M}
    (h : SEPair i p) (s : Price f n N g) :
    Price f (n+1) M (f E - g) := by
  obtain ⟨l,len,a,rfl⟩ := s
  exact ⟨_::l,Nat.succ_le_succ len,.cons h a,rfl⟩

variable [IsScheme X]

public lemma snip (h : IsZero M) {P : QC X} (p : N ⟶ P) [IsIso p] :
    SEPair (0 : M ⟶ N) p :=
  ⟨⟨zero_comp, (ShortComplex.exact_iff_mono _ rfl).mpr (inferInstanceAs (Mono p))⟩,
    h.mono _, inferInstance⟩

namespace Adds
variable (t : Adds f)
include t

lemma ses (E F H : Leaf X) {i : E.V ⟶ F.V} {p : F.V ⟶ H.V} (h : SEPair i p) :
    f E + f H = f F :=
  t E F H i p (BShort.of_sePair h E.rank.isBundle H.rank.isBundle)

lemma nil (E : Leaf X) (h : IsZero E.V) : f E = 0 :=
  add_right_cancel ((t.ses E E E (snip h (𝟙 _))).trans (zero_add _).symm)

lemma peel (s : Price f (n+1) M g) :
    ∃ (E : Leaf X) (K : QC X) (i : K ⟶ E.V) (p : E.V ⟶ M),
      SEPair i p ∧ Price f n K (f E - g) := by
  obtain ⟨l,len,h,rfl⟩ := s
  cases h with
  | @nil M z =>
    let E : Leaf X := ⟨M,0,rank_empty z⟩
    exact ⟨E,_,_,_,snip z (𝟙 M),[],Nat.zero_le _,.nil z,by rw [t.nil E z]; simp [euler]⟩
  | cons a r => exact ⟨_,_,_,_,a, _,Nat.le_of_succ_le_succ len,r,by simp [euler]⟩

lemma base (s : Price f 1 M g) :
    ∃ E : Leaf X, Nonempty (E.V ≅ M) ∧ g = f E := by
  obtain ⟨E,_,_,p,h,r⟩ := t.peel s
  obtain ⟨z,a⟩ := r.zero
  have := h.mono' z
  have := h.epi_g
  have := isIso_of_mono_of_epi p
  exact ⟨E,⟨asIso p⟩, (sub_eq_zero.mp a).symm⟩

open ZeroObject in
lemma iso (E F : Leaf X) (e : E.V ≅ F.V) : f E = f F := by
  let Z : Leaf X := ⟨0,0,rank_empty (isZero_zero _)⟩
  rw [← t.ses Z E F (snip (isZero_zero _) e.hom),t.nil Z (isZero_zero _),zero_add]

lemma extension {i : E.V ⟶ N} {p : N ⟶ M} (h : SEPair i p)
    (s : Price f (n+1) M g) : Price f (n+1) N (f E + g) := by
  obtain ⟨F,_,_,q,a,r⟩ := t.peel s
  let sq := IsPullback.of_hasPullback p q
  obtain ⟨_,b⟩ := h.exists_on_pullback sq
  have bs := BShort.of_sePair b E.rank.isBundle F.rank.isBundle
  let H : Leaf X := ⟨_, E.r+F.r, (bs.mid.hasRank_iff _).mpr fun z =>
    by rw [bs.fiberRank,E.rank.fiberRank,F.rank.fiberRank]⟩
  obtain ⟨_,c⟩ := a.exists_on_pullback sq.flip
  have := Price.prepend (E := H) c r
  rwa [← t.ses E H F b, add_sub_assoc, sub_sub_cancel] at this

lemma dominate {i : N ⟶ E.V} {p : E.V ⟶ M} (h : SEPair i p)
    (s : Price f (n+1) N (f E - g))
    (F : Leaf X) (a : F.V ⟶ E.V) [Epi a] :
    Price f (n+1) (kernel (a ≫ p)) (f F - g) := by
  have := h.epi_g
  have b := SEPair.kernel a
  have bs := BShort.of_sePair_left b F.rank.isBundle E.rank.isBundle
  let H : Leaf X := ⟨_, F.r-E.r, (bs.left.hasRank_iff _).mpr fun z => by
    rw [← F.rank.fiberRank z, bs.fiberRank, E.rank.fiberRank,Nat.add_sub_cancel]⟩
  obtain ⟨_,_,c⟩ := b.kernel_composite h (SEPair.kernel _)
  rw [← t.ses H F E b,add_sub_assoc]
  exact t.extension c s

lemma unique (cover : Covered X) (s : Price f (n+1) M g) (s' : Price f (n+1) M g') :
    g = g' := by
  induction n generalizing M g g' with
  | zero =>
    obtain ⟨E,⟨e⟩,rfl⟩ := t.base s
    obtain ⟨F,⟨e'⟩,rfl⟩ := t.base s'
    exact t.iso E F (e ≪≫ e'.symm)
  | succ n ih =>
    obtain ⟨E,K,_,p,h,r⟩ := t.peel s
    obtain ⟨F,_,_,q,h',r'⟩ := t.peel s'
    have := h.epi_g
    have := h'.epi_g
    have fin : K.IsFinite :=
      let ⟨_,_,sK,_⟩ := r
      sK.finite
    obtain ⟨_,b⟩ := h.exists_on_pullback (IsPullback.of_hasPullback p q)
    obtain ⟨B,a,_⟩ := cover _ (.extension b fin F.rank.isBundle.isFinite)
    have u := t.dominate h r B (a ≫ pullback.fst p q)
    rw [Category.assoc,pullback.condition, ← Category.assoc] at u
    have := ih u (t.dominate h' r' B _)
    exact sub_right_inj.mp this

end Adds

public lemma Covered.independent (cover : Covered X)
    (t : ∀ (E F H : Leaf X) (i : E.V ⟶ F.V) (p : F.V ⟶ H.V), BShort i p →
      f E + f H = f F)
    {l r} (hl : Resolved M l) (hr : Resolved M r) :
    euler f l = euler f r :=
  Adds.unique t (n := l.length+r.length) cover ⟨l,by omega,hl,rfl⟩ ⟨r,by omega,hr,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
