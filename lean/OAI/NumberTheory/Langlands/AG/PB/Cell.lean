module

public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.PB.Twist
public import OAI.NumberTheory.Langlands.AG.ProjB.ProjCell
import OAI.NumberTheory.Langlands.AG.Rep
import OAI.NumberTheory.Langlands.AG.Op.ProjLaw.ProjOpen

/-!
# Cell homotopy

A cell is the open complement in a projective bundle cut out by a nowhere
vanishing twisted vector. The flat orientation of the projection acts
bijectively. Proof by localization (input) and the projective bundle law.

The subtle half is injectivity. Use as detector the top Chern class of
the twisted tautological kernel bundle. It integrates to a unit, by
the projective formula and a linear recurrence; it vanishes at the
boundary since there the vector lands in the kernel.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC Space Grass

namespace PB

variable {k : Type} [Field k] {X Y : Space k} {n : ℕ}
  {E F G : QC X}

private lemma lift_section {i : E ⟶ F} {q : F ⟶ G} (h : Short i q)
    (s : F.Sec) (hs : ∀ ⦃A⦄ (x : X A), q.app x (s.eval x) = 0) :
    ∃ t : E.Sec, t.map i = s := by
  have ex : ∀ ⦃A⦄ (x : X A), ∃ v, i.app x v = s.eval x :=
    fun _ x => ((h x).2.1 _).mp (hs x)
  choose t ht using ex
  refine ⟨⟨@t, ?_⟩, QC.Sec.ext (fun _ x => ht x)⟩
  intro A B x y φ e
  apply (h y).1
  rw [i.naturality, ht, s.naturality, ht]

variable [ChowBM k] [Biv (Space k)] [Orientation k]

variable (k) in
/-- Localization input for a zero locus. -/
def Loc : Prop :=
  ∀ ⦃Y W : Space k⦄ ⦃L : Line Y⦄ ⦃σ : L.sheaf.Sec⦄ ⦃j : W ⟶ Y⦄,
    OpenImm j → Set.range (ptMap j) = σ.nonvanishing →
    ∀ ⦃P U D : Space k⦄ [Good P] ⦃v : P ⟶ Y⦄
      ⦃w : U ⟶ W⦄ ⦃q : U ⟶ P⦄ ⦃a : D ⟶ σ.zeros.space⦄ ⦃i : D ⟶ P⦄
      (t : IsPullback w q j v),
      IsPullback a i σ.zeros.ι v →
      Function.Surjective ((flatOp j).act t) ∧
      ∀ y, (flatOp j).act t y = 0 → ∃ d, AG.push i d = y

variable [EulerAPI k] [CycleAPI k] [FlatAPI k]

/-- A nowhere-zero vector forces vanishing. -/
lemma top_zero (he : E.HasRank n) {s : E.Sec} (hs : s.zeroSet = ∅) :
    chern E n = 0 := by
  rw [← EulerAPI.top he s]
  apply A.ext
  intro T _ u x
  obtain ⟨U,v,q,t⟩ := obtain_pb s.zeros.ι u
  have hp := s.zeros_proper he
  have := hp.rep t
  have empty (y : CH U) : y = 0 := by
    induction y using ch_induction with
    | zero => rfl
    | add | smul => simp [*]
    | cl b =>
      have : ptMap s.zeros.ι (ptMap v b) ∈ s.zeroSet := ⟨_,rfl⟩
      rw [hs] at this
      exact this.elim
  rw [A.cap_apply, Op.post_act _ hp (.id _) _ t (Category.comp_id _) t,
    empty ((euler s).act t x), map_zero, map_zero]
  rfl

variable [ChernAPI k]

lemma top_boundary {i : E ⟶ F} {q : F ⟶ G} (h : Short i q)
    (he : E.HasRank n) {s : F.Sec} (hs : s.zeroSet = ∅) :
    A.pull (s.map q).zeros.ι (chern E n) = 0 := by
  let z := (s.map q).zeros.ι
  have hz : Short ((pull z).map i) ((pull z).map q) := fun _ x => h (z.app x)
  obtain ⟨t, ht⟩ := lift_section hz (s.pull z) (fun _ x => x.2)
  have sub := t.zeroSet_map ((pull z).map i)
  rw [ht, QC.Sec.zeroSet_pull, hs, Set.preimage_empty] at sub
  rw [← chern_pull he.isBundle]
  exact top_zero (he.pull z) (Set.subset_empty_iff.mp sub)

lemma first_open (L : Line X) {σ : L.sheaf.Sec} {j : Y ⟶ X}
    (h : Set.range (ptMap j) = σ.nonvanishing) :
    A.pull j (c1 L) = 0 := by
  rw [← c1_pull]
  refine top_zero (s := σ.pull j) (L.pull j).isLine ?_
  change (σ.pull j).zeroSet = ∅
  rw [QC.Sec.zeroSet_pull, QC.Sec.zeroSet_eq, ← h]
  exact Set.eq_empty_of_forall_notMem fun x hx => hx (Set.mem_range_self _)

variable [ProjChowAPI k]

open ProjB

lemma cell (loc : Loc k)
    {g : Y ⟶ X} (hg : Cell g n)
    {T U : Space k} [Good T] {u : T ⟶ X} {w : U ⟶ Y} {b : U ⟶ T}
    (H : IsPullback w b g u) :
    Function.Bijective ((flatOp g).act H) := by
  have := hg.bsmooth.rep H
  obtain ⟨E, he, L, s, hs, j, hj, hr, rfl⟩ := hg
  let f := Grass.π E 1
  let R := L.pull f
  let K := (Grass.K E 1).tensor R.sheaf
  have hk : K.HasRank n := rank_mul (Grass.hasRank_K 1 he) R
  let F := E.tensor L.sheaf
  have hf : F.IsBundle := (rank_mul he L).isBundle
  let M := (O1 E).mul R
  have cM : c1 M = hyperplane E + A.pull f (c1 L) :=
    (c1_mul _ _).trans (congrArg (_ + ·) (c1_pull L f))
  let σ : M.sheaf.Sec := twisted L s
  have short := (short_grass E 1).tensor R

  obtain ⟨P,v,p,S⟩ := obtain_pb f u
  obtain ⟨q,t,rfl⟩ := split_pb H S
  have ff := (grass_smooth he 1).flat
  have := ff.rep S
  obtain ⟨_,_,_,r⟩ := obtain_pb σ.zeros.ι v
  obtain ⟨surj,ker⟩ := loc (L := M) (σ := σ) hj hr t r
  have eq : (flatOp (j ≫ f)).act H = ((flatOp j).act t).comp ((flatOp f).act S) := by
    rw [← flatOp_thenAs ff hj.bsmooth.flat rfl]
    exact LinearMap.ext fun x =>
      Op.thenAs_act _ _ ff.rep hj.bsmooth.rep S t rfl H x
  rw [eq]
  constructor
  · refine (projLaw he).injective_to_open (chern K) (c1 L) (chern_zero hk.isBundle)
      ?_ (σ.zeros_proper M.isLine) ?_ S t r ker
    · intro i
      refine ⟨chern F (i+1), ?_⟩
      rw [← cM, ← chern_pull hf]
      exact (chern_step M hk.isBundle (hf.pull f) short i).symm
    · exact top_boundary (s := s.pull f) short hk (by
        change (s.pull f).zeroSet = ∅
        rw [QC.Sec.zeroSet_pull, QC.Sec.zeroSet_eq, hs, Set.compl_univ, Set.preimage_empty])
  · refine (projLaw he).surjective_to_open (-c1 L) ?_ S t surj
    rw [map_neg, map_neg]
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add, ← cM]
    exact first_open M hr

end PB
end OAI.NumberTheory.Langlands.AG
