module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Heave
public import OAI.NumberTheory.BirchSwinnertonDyer.Iter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReelCore

/-!
# Lowering the cutoff

A matrix right inverse in the primary basis up to a factor
`(z^k - p)^height` gives a map rolling back across the raise
and retaining depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.MeasureTheory MeasureTheory
open scoped _root_.Matrix

namespace BSD.P4.Sense
open P2 P3 SharedCat Surf

variable {p : Nat.Primes} {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I)
variable {ps qs : List (Cut (STw p I))} {x : I}
variable (A : Primary) (m : S.Moored ps x)

lemma brume_lather (w) (a) :
    S.brume w m (Brume.ofMist p a) = S.lather w m (Mist.red p S.n a) :=
  congrArg (S.lather w m) (Brume.red_ofMist ..)

lemma puff_mist (c) (u) :
    S.puff (A.printAt x c) none (by simp) m (Brume.ofMist p ∘ u) =
      S.feather A c m (Mist.red p S.n ∘ u) := by
  refine (S.plume A c m).π_ext fun i => ?_
  refine (S.puff_π (A.printAt x c) none (by simp) m _ i).trans ?_
  exact (S.brume_lather m _ (u i)).trans (S.feather_π A c m (Mist.red p S.n ∘ u) i).symm

lemma raise_mist {c d : ℝ} (h : c ≤ d) (u) :
    S.feather A c m (Mist.red p S.n ∘ u) ≫ A.raiseNote S x ps c d =
      S.feather A d m (Mist.red p S.n ∘ ((A.obj.localRep p).phaseTau c d *ᵥ u)) := by
  rw [← puff_mist, ← puff_mist]
  have e : Brume.ofMist p ∘ ((A.obj.localRep p).phaseTau c d *ᵥ u) =
      A.raiseMatrix p c d *ᵥ (Brume.ofMist p ∘ u) :=
    funext ((Brume.ofMist p).toRingHom.map_mulVec _ _)
  rw [e]
  exact Tints.puff_comp _ _ _ (A.tints_raise S x ps h) _

lemma raise_feather {c d : ℝ} (h : c ≤ d) (u) :
    S.feather A c m u ≫ A.raiseNote S x ps c d =
      S.feather A d m (((A.obj.localRep p).phaseTau c d).map (Mist.red p S.n) *ᵥ u) := by
  obtain ⟨v, rfl⟩ := (Mist.red_surjective p S.n).comp_left u
  rw [S.raise_mist A m h]
  exact congrArg (S.feather A d m) (funext ((Mist.red p S.n).map_mulVec ((A.obj.localRep p).phaseTau c d) v))

variable (c d : ℝ) (M : Matrix A.obj.ι A.obj.ι (Mist p))

def below :
    S.slot (A.printAt x d) ps ⟶ S.slot (A.printAt x c) ps :=
  (S.plume A d m).desc fun j =>
    S.feather A c m (Mist.red p S.n ∘ fun i => M i j)

lemma res_below (r : S.Restr ps qs) :
    S.res _ r ≫ S.below A (m.res r) c d M =
      S.below A m c d M ≫ S.res _ r := by
  refine (S.plume A d m).ι_ext fun i => ?_
  have z : S.res 1 r ≫ (S.plume A d (m.res r)).ι i =
      (S.plume A d m).ι i ≫ S.res _ r :=
    S.res_white_ι (A.printAt x d) none (by simp) m r i
  rw [← reassoc_of% z, below, below, Parts.ι_desc, Parts.ι_desc_assoc,
    S.res_feather A c m]

variable {c d}

lemma below_raise (h : c ≤ d) (u : Mist p)
    (e : ∀ i j, (((A.obj.localRep p).phaseTau c d * M) i j : Mist p) =ᵐ[volume]
       (u • (1 : Matrix A.obj.ι A.obj.ι (Mist p))) i j) :
    S.below A m c d M ≫ A.raiseNote S x ps c d =
      S.brume _ m (Brume.ofMist p u) := by
  refine (S.plume A d m).ι_ext fun j => (S.plume A d m).π_ext fun i => ?_
  rw [below, Parts.ι_desc_assoc, S.raise_mist A m h, feather_π,
    brume_lather, Category.assoc, lather_plume_π, ← Category.assoc]
  have eq := S.lather_ae 1 m (a := Mist.red p S.n _) (b := Mist.red p S.n _)
    ((e i j).fun_comp (WInt.map p S.n))
  refine eq.trans ?_
  rw [Matrix.smul_apply, Matrix.one_apply]
  split
  · subst j; simp
  · simp [Parts.ι_π_ne _ (Ne.symm ‹_›)]

end BSD.P4.Sense

namespace BSD.P3.Raw.Cabin
open P4 P2 SharedCat Adic

variable {C : Context} (b : Cabin C) (p : Nat.Primes) (n : ℕ)
variable (a : Spokes) (w : Wrd Unit)

namespace Covers

variable {b a} {D : Sheet C} (h : b.Covers D a)

private lemma binom {R S : Type*} [Ring R] [Ring S] (F : R →+* S)
    (q : ℕ) (x y : R) :
    (F x - q • (1 : S)) * F y = F ((x - q) * y) := by simp
lemma tunes_binomial (k l : ℕ) :
    h.Tunes (b.mistTune p n a w ((Mist.z p ^ k - (p : ℕ)) ^ l))
      (iter ((h.capstan p n w k).hom - (p : ℕ) • 𝟙 _) l) := by
  induction l with
  | zero =>
    rw [pow_zero, iter_zero]
    refine Tunes.id.congr fun t => ?_
    rw [mistTune,map_one,map_one]; rfl
  | succ l ih =>
    rw [iter_succ, pow_succ']
    refine (ih.comp ((h.capstan_tunes p n w k).sub (Tunes.id.nsmul _))).congr fun t => ?_
    exact binom (((b.radio p n).brume (b.timbre a.root w) (b.anchor p n a t)).comp
      (Brume.ofMist p).toRingHom) _ (Mist.z p ^ k) _

lemma lower_patch (A : Primary) {c d} (cd : c ≤ d) (k l : ℕ)
    (M : Matrix A.obj.ι A.obj.ι (Mist p))
    (e : ∀ i j, (((A.obj.localRep p).phaseTau c d * M) i j : Mist p) =ᵐ[volume]
       (((Mist.z p ^ k - (p : ℕ)) ^ l) •
        (1 : Matrix A.obj.ι A.obj.ι (Mist p))) i j) :
    ∃ f : cord D a (A.pitch d) p n ⟶ cord D a (A.pitch c) p n,
      (∀ t, f.Allows t t) ∧
      f ≫ patch D D a a A c d p n =
        iter ((h.capstan p n (A.pitch d) k).hom - (p : ℕ) • 𝟙 _) l := by
  let g : b.Tune p n a (A.pitch d) (A.pitch c) :=
    fun t => (b.radio p n).below A (b.anchor p n a t) c d M
  have pg : Pluck g := fun _ r => (b.radio p n).res_below _ _ _ _ _ r
  exact ⟨_, (pg.tunes h).fits.refl,
    ((pg.tunes h).comp (h.raise_tunes A p n cd)).unique (h.tunes_binomial p n _ k l)
      fun _ => (b.radio p n).below_raise _ _ _ cd _ e⟩

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
