module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arc.Ping.Revival
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# The long arcs too

Binary Laurent detection can always be tested in a larger scene.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Arc.Ping

private lemma detect {R : Type} [Ring R] {U : Type} [Preorder U] {X : Sys R U}
    {A B C D : U} {b : B ≤ A} {c : C ≤ A} {p : D ≤ B} {q : D ≤ C}
    (h : X.Pulls b c p q) {x y}
    (l : X.res b x = X.res b y) (r : X.res c x = X.res c y) :
    x = y :=
  (h (X.res b y) (X.res c y) (by simp)).unique ⟨l,r⟩ ⟨rfl,rfl⟩

private lemma finite_low (t : ℝ) :
    Set.Finite {q : FinPlace ℚ | Real.log (q.p.val : ℝ) < t} := by
  obtain ⟨n,g⟩ := exists_nat_gt (Real.exp t)
  have m : Function.Injective (fun q : FinPlace ℚ => q.p.val) :=
    Subtype.val_injective.comp FinPlace.p_injective
  refine ((Set.finite_Iio n).preimage m.injOn).subset (fun q h => ?_)
  have k := ((Real.log_lt_iff_lt_exp (by exact_mod_cast q.p.prop.pos)).mp h).trans g
  exact (show q.p.val < n by exact_mod_cast k)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} {J : Spine S}
variable {i j : ℕ} {X Y : Test}
variable {N : Level} {P : Finset VPlace} {B : ℝ} {M : Coef}
variable (p : Ping J N P B M)

lemma big (t : ℝ) (ht : 0 < t) : ∃ Q, Scene Q t ∧ p.a.Good Q := by
  let l := (finite_low t).image FinPlace.toPlace
  refine ⟨P ∪ l.toFinset,⟨ht,fun v => Finset.mem_union_left _ (p.sc.arch v),?_⟩,
    ⟨p.good.toAction,fun q n => p.good.unram q (fun m => n (Finset.mem_union_left _ m))⟩⟩
  exact fun q n => le_of_not_gt (fun k =>
    n (Finset.mem_union_right _ (l.mem_toFinset.mpr ⟨q,k,rfl⟩)))

private lemma arc_span (A : Fan) (h : Edge A.test i j) (ne : i ≠ j) :
    ∃ t > 0, A.Short t := by
  obtain ⟨a,l⟩ := IsCompact.bddBelow (A.win j).compact
  obtain ⟨b,r⟩ := IsCompact.bddAbove (A.win j).compact
  have e : A.leaves = {j} := by
    change A.test.leaves = _
    simp [Fan.leaves,h.face,h.root,ne]
  obtain ⟨t,n,d⟩ := (exists_gt (max 0 (b-a))).imp fun _ => max_lt_iff.mp
  refine ⟨t,n,fun k m => ?_⟩
  have : k = j := by simpa [e] using m
  rw [this]
  refine ⟨a,b,d,fun x z => ?_⟩
  have s := subset_tsupport (A.win j) z.ne'
  exact ⟨l s,r s⟩

variable (ne : i ≠ j) {L : J.album.Library} (book : L.Book)
include book ne

lemma wide {δ} (pos : 0 < δ) (y) (tiny : ∀ w : Win, w.Short δ →
    p.Tuned (oarEdge i j ⊤ w) y) (A : Fan) : ∀ h : Edge A.test i j, p.Tuned h y := by
  apply A.cut_induction pos (fun A => ∀ h : Edge A.test i j, p.Tuned h y)
  · intro D _ s h
    have m : j ∈ D.test.leaves := by simp [Fan.leaves,h.face,h.root,ne.symm]
    refine p.tune_res h _ ?_ _ (tiny _ (s j m))
    exact ⟨Fan.Shrink.le ⟨h.face,h.root,fun k mk => by
      simp [Fan.leaves,h.face,h.root,ne] at mk
      subst k; simp [oar,Fan.test]⟩,fun _ _ _ _ => trivial⟩
  · intro D c _ l r _ h v
    obtain ⟨t,n,s⟩ := arc_span D h ne
    obtain ⟨_,sc,g⟩ := p.big t n
    have sub {Y : Fan} (k : Edge Y.test i j) (m : Y ≤ D) (u : p.Tuned k y) :
        (J.album.switch p.a (Fan.test_mono m)).loc v (p.gap h v) =
        (J.album.switch p.a (Fan.test_mono m)).loc v (p.whistle h v (answer N y)) := by
      rw [p.gap_res k,u,p.whistle_res k h _ v (answer_lc y)]
    exact detect (((book.chapter sc g).laurent v).cut D s c)
      (sub (Y:=c.l) ⟨h.face,h.root⟩ c.l_le (l _))
      (sub (Y:=c.r) ⟨h.face,h.root⟩ c.r_le (r _))

theorem horizon (hinge : ∀ g, S.P.Hinge (cask K N) g B)
    (cross : Mast.Cross (S.F M) i j) :
    ∃ y, ∀ X (h : Edge X i j), p.Tuned h y := by
  obtain ⟨_,d,y,t⟩ := p.tiny_tune ne hinge cross
  refine ⟨y,fun X h => ?_⟩
  exact p.tune_res (Y:=X.toFan.test) h _ ⟨le_rfl,fun _ _ _ _ => trivial⟩ _
    (p.wide ne book d y t X.toFan ⟨h.face,h.root⟩)

end Arc.Ping
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
