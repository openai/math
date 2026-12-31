module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Vine
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.Combinatorics.Langlands.RankUltra
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment

/-!
# Vine equations through limits
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Combinatorics.Langlands

open scoped Ac
open Filter hiding map_top map_bot
open _root_.Topology MeasureTheory Tile

variable {O : Arith} {ι : Type} {U : UFrame ι}
  {h : ι → Hub O} {H : ∀ i, (h i).R.G} {k : Hub O} {K : k.R.G}
  (L : PlateLimit U h H k K) {A : O.B}

local notation "P" => fun i => Sb (H i ⊗ₒ Hub.F (h i) A)
local notation "Q" => Sb (K ⊗ₒ k.F A)

private theorem emb {M : Type} [Lattice M] [BoundedOrder M] [Ranked M]
    (r : RankLimit U (P) (fun _ => 1) M) :
    ∃ f : RankHom Q M, f.scale = 1 ∧ ∀ p q, L.rel p q → f q = r p := by
  have rk' {p q} (hp : L.rel p q) : rk (r p) = rk q :=
    tendsto_nhds_unique (r.tendsto_rk p) ((L.rank hp).congr fun _ => (one_mul _).symm)
  have le {p p' q} (hp : L.rel p q) (hp' : L.rel p' q) : r p ≤ r p' := by
    have e : r (fun i => p i ⊓ p' i) = r p ⊓ r p' := map_inf r p p'
    rw [← gap_eq_zero, gap, ← e, sub_eq_zero,
      rk' hp, rk' (L.inf hp hp'), inf_idem]
  choose l hl using (fun q : Q => L.lift q)
  have eq (p q) (hp : L.rel p q) : r (l q) = r p :=
    le_antisymm (le (hl q) hp) (le hp (hl q))
  exact ⟨{
    toFun := fun q => r (l q)
    map_sup' a b := (eq _ _ (L.sup (hl a) (hl b))).trans (map_sup r (l a) (l b))
    map_inf' a b := (eq _ _ (L.inf (hl a) (hl b))).trans (map_inf r (l a) (l b))
    map_top' := (eq _ _ L.top).trans (map_top r)
    map_bot' := (eq _ _ L.bot).trans (map_bot r)
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' q := (rk' (hl q)).trans (one_mul _).symm }, rfl, eq⟩

private structure Watches (A : O.B) where
  rel : (∀ i, (h i).Flag (H i) A) → k.Flag K A → Prop
  exactLevels {f z} (hg : ∀ t : ℝ, L.rel (fun i => (f i : (h i).Flag (H i) A).ge t)
      ((z : k.Flag K A).ge t))
    (hm : Tendsto (fun i => (f i).pair (f i)) U.f (𝓝 (z.pair z))) : rel f z
  add {f g z w} : rel f z → rel g w → rel (fun i => f i + g i) (z + w)
  unique {f z w} : rel f z → rel f w → z = w
  pairInd {f z p q} : rel f z → L.rel p q →
    Tendsto (fun i => (f i).pair (.ind (p i))) U.f (𝓝 (z.pair (.ind q)))

private theorem watchesAux {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    (r : RankLimit U (P) (fun _ => 1) M) :
    Nonempty (Watches L A) := by
  obtain ⟨f,e,hf⟩ := emb L r
  refine ⟨⟨fun g z => r.Rep g (f.mapScore2 z), ?_, ?_, ?_, ?_⟩⟩
  · intro g z hg hm
    have ge (t : ℝ) : (f.mapScore2 z).ge t = _ := hf _ _ (hg t)
    refine ⟨⟨fun t => (Score.gt_le_ge _ t).trans (ge t).le, fun t => (ge t).ge⟩, ?_⟩
    simpa only [one_mul, RankHom.toScore_mapScore2, RankHom.pair_mapScore, e] using hm
  · intro g l z w hg hl
    have : f.mapScore2 (z + w) = f.mapScore2 z + f.mapScore2 w :=
      Score2.toScore_injective (f.mapScore_add ..)
    rw [this]
    exact hg.add hl
  · intro g z w hz hw
    exact Score2.ext (funext fun t => f.injective (by rw [e]; exact zero_lt_one)
      (congrArg (fun v : Score2 M => v.ge t) (hz.unique hw)))
  · intro g z p q hg hp
    have := hg.tendsto_pair (r.rep_ind p)
    rw [Score2.toScore_ind, RankHom.toScore_mapScore2, ← hf _ _ hp, ← f.mapScore_ind,
      f.pair_mapScore, e, one_mul] at this
    simpa only [one_mul, Score2.toScore_ind] using this

private theorem watches : Nonempty (Watches L A) := by
  have : RankUltraBound U (P) (fun _ => 1) := by
    apply RankUltraBound.of_top (.of_forall fun _ => zero_le_one)
    obtain ⟨b,gt⟩ := exists_gt (rk (⊤ : Q))
    refine ⟨b, ?_⟩
    simp only [one_mul]
    exact (L.rank L.top).eventually (ge_mem_nhds gt)
  exact watchesAux L (RankUltra.lim ..)

include L in
private theorem weight :
    Tendsto (fun i => len (h i).R.G (H i)) U.f (𝓝 (len k.R.G K)) := by
  have mass (g : Hub O) : len g.R.G (g.F (tUnit O.B)) = 1 :=
    ((len _).iso g.F.unit).symm.trans (len_tUnit _)
  have := L.rank (L.top (A := tUnit O.B))
  simpa only [Hub.Cut, Tile.rk_top, mass, mul_one] using this

variable {I : O.B → Type} {x : Run I}
  {s : ∀ i, Sheet (h i).F I (H i)} {t : Sheet k.F I K} [U.CI]
  (r : ∀ i, Reach x (h i) (@s i)) (ht : L.Pass s t)

private theorem levels (a : Leaf x A) (b : ℝ) :
    L.rel (fun i => (a.read (r i)).ge b) ((a.read (.limit L r ht)).ge b) := by
  simp only [Leaf.ge_read]
  exact ht _

private theorem mom (a : Leaf x A) :
    Tendsto (fun i => (a.read (r i)).pair (a.read (r i))) U.f
      (𝓝 ((a.read (.limit L r ht)).pair (a.read (.limit L r ht)))) := by
  simp only [Score.pair_self_eq_integral, Leaf.law_read, integral_smul_nnreal_measure]
  exact (weight L).mul tendsto_const_nhds

private theorem watch (W : Watches L A) (u : Vine x A) :
    W.rel (fun i => u.read (r i)) (u.read (.limit L r ht)) := by
  induction u with
  | atom a => exact W.exactLevels (levels L r ht a) (mom L r ht a)
  | add u v ih jh => exact W.add ih jh

private theorem watchCyl (B : O.B) (W : Watches L (B ⊗ₒ A)) (u : Vine x A) :
    W.rel (fun i => (broadcast (h i).F B).mapScore2 (u.read (r i)))
      ((broadcast k.F B).mapScore2 (u.read (.limit L r ht))) := by
  induction u with
  | atom a =>
    simp only [Vine.read]
    apply W.exactLevels (fun b => L.lcyl B (levels L r ht a b))
    have sc (g : Hub O) (D : g.R.G) :
        (broadcast g.F B (H := D) (A := A)).scale = Arith.Bundle.rank B := g.size B
    simp only [RankHom.toScore_mapScore2, RankHom.pair_mapScore, sc]
    exact tendsto_const_nhds.mul (mom L r ht a)
  | add u v ih jh =>
    have plus (g : Hub O) (D : g.R.G) (z w : g.Flag D A) :
        (broadcast g.F B).mapScore2 (z + w) =
          (broadcast g.F B).mapScore2 z + (broadcast g.F B).mapScore2 w :=
      Score2.toScore_injective (RankHom.mapScore_add ..)
    simp only [Vine.read, plus]
    exact W.add ih jh

public theorem Mirrors.limit (m : ∀ i, Mirrors (r i) A) :
    Mirrors (.limit L r ht) A where
  eq {u v} hu hv e := by
    obtain ⟨W⟩ := watches (A := A) L
    have eq i := (m i).eq hu hv e
    apply W.unique (watch L r ht W u)
    simp only [eq]
    exact watch L r ht W v
  flat {u} hu := by
    intro B q
    obtain ⟨W⟩ := watches (A := B ⊗ₒ A) L
    obtain ⟨p, hp⟩ := L.lift q
    exact le_of_tendsto' (W.pairInd (watchCyl L r ht B W u) (L.cyl A hp))
      (fun i => (m i).flat hu (p i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
