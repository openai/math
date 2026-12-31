module

public import OAI.NumberTheory.Langlands.FlagShape.Level
public import OAI.NumberTheory.Langlands.AG.FlagB.Grade
public import OAI.NumberTheory.Langlands.AG.GrassExpansion
public import OAI.NumberTheory.Langlands.AG.GrassTower.GrassProperties
import OAI.NumberTheory.Langlands.AG.FlatExpansion
import OAI.NumberTheory.Langlands.AG.Tower
import OAI.NumberTheory.Langlands.AG.FlagB.Recursion

/-!
# Expansion on flag bundles
-/

/-!
## Coordinate flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k}
  {A B : CommAlgCat.{0} k} {M : QC X} {ι : Type} [Fintype ι] {r : ℕ}

namespace Slices
open FlagShape

variable {m : ℕ} {w : Fin m → ℕ} (s : Slices M ι) (l : Level w ι)

def before (v : Fin (m+1)) : Pieces ι (Fin.partialSum w v) :=
  ⟨Finset.univ.filter (fun i => (l.level i).val < v.val), by
    rw [← l.card_lt, Fintype.card_subtype]⟩

lemma mem_before (x : X A) (v : Fin (m+1)) (y) :
    y ∈ (s.pt (before l v) x).kernel ↔
      ∀ i, (l.level i).val < v.val → (s.proj i).app x y = 0 := by
  simp [mem_pt,before]

def fp (x : X A) : FlagPoint A (M.obj x) w where
  F v := (s.pt (before l v) x).kernel
  anti _ _ h := fun _ hy => (s.mem_before ..).mpr fun i hi =>
    (s.mem_before ..).mp hy i (hi.trans_le h)
  zero := by ext; simp [mem_before]
  last := by
    refine le_bot_iff.mp fun y hy => Submodule.mem_bot _ |>.mpr
      ((s.bijective x).injective (funext fun i => ?_))
    rw [(s.mem_before ..).mp hy i (l.level i).isLt, QC.Hom.app_zero]
  hasRank v := (s.pt (before l v) x).hasRank

lemma mem_fp (x : X A) (v : Fin (m+1)) (y) :
    y ∈ (s.fp l x).F v ↔
      ∀ i, (l.level i).val < v.val → (s.proj i).app x y = 0 :=
  s.mem_before ..

/-- The coordinate flag, killing precisely earlier levels. -/
def flag : X ⟶ FlagB M w where
  app x := ⟨x,s.fp l x⟩
  naturality φ x := by
    symm
    refine congrArg (Sigma.mk _) (FlagPoint.ext (funext fun v => ?_))
    exact Grass.kernel_map_eq ((s.grass (before l v)).naturality φ x).symm

lemma flag_π : s.flag l ≫ FlagB.π M w = 𝟙 X := rfl

variable (t : Fin m)

/-- The coordinate projection on a graded piece. -/
def pieceProj (i : {i // l.level i = t}) :
    (QC.pull (s.flag l)).obj (FlagB.Gr M w t) ⟶ s.line i :=
  QC.Hom.mk'
    (fun x => ((s.fp l x).grade t).kernel.liftQ
      (((s.proj i).appL x).comp (Submodule.subtype _))
      (fun y hy => (s.mem_fp l x t.succ y.1).mp hy i (by simp [i.2])))
    (by
      intro A B x y φ h v
      obtain ⟨w,rfl⟩ := ((s.fp l x).grade t).kernel.mkQ_surjective v
      exact (s.proj i).naturality φ h w.1)

/-- Slices on the graded piece. -/
def graded : Slices ((QC.pull (s.flag l)).obj (FlagB.Gr M w t))
    {i // l.level i = t} where
  line i := s.line i
  rank i := s.rank i
  proj := s.pieceProj l t
  bijective x := by
    classical
    let K := ((s.fp l x).grade t).kernel
    let p := LinearMap.pi (fun i => (s.pieceProj l t i).appL x)
    change Function.Bijective p
    constructor
    · refine (injective_iff_map_eq_zero p).mpr ?_
      intro v hv
      obtain ⟨y,rfl⟩ := K.mkQ_surjective v
      change K.mkQ y = 0
      rw [← LinearMap.mem_ker, K.ker_mkQ]
      refine (s.mem_fp l x t.succ y.1).mpr fun i hi => ?_
      by_cases h : l.level i = t
      · exact congrFun hv ⟨i,h⟩
      · exact (s.mem_fp ..).mp y.2 i (by simp; simp at hi; omega)
    · intro f
      obtain ⟨v,h⟩ := (s.bijective x).2 (fun i => if h : l.level i = t then f ⟨i,h⟩ else 0)
      have hv := (s.mem_fp l x t.castSucc v).mpr
        (fun i hi => (congrFun h i).trans (dite_eq_right (show l.level i ≠ t from ne_of_lt hi)))
      exact ⟨K.mkQ ⟨v,hv⟩,funext fun i => (congrFun h i).trans (dite_eq_left i.2)⟩

end Slices

end OAI.NumberTheory.Langlands.AG

end
end

/-!
## Levels by their zero grade
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open FlagShape

variable {m : ℕ} {ι : Type} [Fintype ι] {K : Type 1} [Field K]

def levelStripe {w : Fin m → ℕ} (l : Level w ι) (z : ι → K) : K :=
  ∏ i, ∏ j, if l.level i < l.level j then z i - z j else 1

variable [DecidableEq ι] {w : Fin (m+1) → ℕ}

namespace LevelCons

private lemma fiber (s : Finset ι) {α : Type} [DecidableEq α]
    (f : ι → α) (t : α) (h : ∀ i ∈ s, f i ≠ t) :
    Fintype.card {i // f i = t} =
      Fintype.card {i : {i // i ∉ s} // f i = t} :=
  Fintype.card_congr
    { toFun := fun i => ⟨⟨i,fun hi => h _ hi i.2⟩, i.2⟩
      invFun := fun i => ⟨i.1,i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

abbrev Data (w : Fin (m+1) → ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Σ I : Pieces ι (w 0), Level (Fin.tail w) {i // i ∉ I.1}

def cons (u : Data w ι) : Level w ι where
  level i := if h : i ∉ u.1.1 then (u.2.level ⟨i,h⟩).succ else 0
  card i := by
    cases i using Fin.cases
    · refine (Fintype.card_congr (β := u.1.1) (Equiv.subtypeEquivRight ?_)).trans
        ((Fintype.card_coe _).trans u.1.2)
      intro i
      by_cases h : i ∈ u.1.1 <;> simp [h]
    · rename_i i
      refine (fiber u.1.1 _ i.succ (by intros; simp_all [Ne.symm i.succ_ne_zero])).trans
        ((Fintype.card_congr (Equiv.subtypeEquivRight ?_)).trans (u.2.card i))
      intro j; simp [j.2]

lemma zero (u : Data w ι) (i : ι) :
    (cons u).level i = 0 ↔ i ∈ u.1.1 := by
  by_cases h : i ∈ u.1.1 <;> simp [cons,h]

lemma succ (u : Data w ι) (i : {i // i ∉ u.1.1}) :
    (cons u).level i = (u.2.level i).succ := dite_eq_left i.2

lemma injective : Function.Injective (cons (w := w) (ι := ι)) := by
  intro u v e
  have h : u.1 = v.1 := by
    ext i
    rw [← zero, ← zero, e]
  obtain ⟨I,x⟩ := u
  obtain ⟨J,y⟩ := v
  cases h
  refine congrArg (Sigma.mk I) (Level.ext (funext fun i => ?_))
  exact Fin.succ_inj.mp (((succ ⟨I,x⟩ i).symm.trans
    (congrArg (fun l => l.level i) e)).trans (succ ⟨I,y⟩ i))

lemma surjective : Function.Surjective (cons (w := w) (ι := ι)) := by
  intro l
  let I : Pieces ι (w 0) :=
    ⟨Finset.univ.filter (l.level · = 0), by rw [← l.card, Fintype.card_subtype]⟩
  have mem i : i ∈ I.1 ↔ l.level i = 0 := by simp [I]
  let f := fun i : {i // i ∉ I.1} => (l.level i).pred (mt (mem i).mpr i.2)
  have p i : (f i).succ = l.level i := Fin.succ_pred _ _
  have card t : Fintype.card {i // f i = t} = Fin.tail w t := by
    have h : ∀ i ∈ I.1, l.level i ≠ t.succ := by
      intro i hi
      rw [(mem i).mp hi]; exact Ne.symm t.succ_ne_zero
    refine (Fintype.card_congr (Equiv.subtypeEquivRight ?_)).trans
      ((fiber _ _ _ h).symm.trans (l.card t.succ))
    intro i
    rw [← Fin.succ_inj,p]
  let u : Data w ι := ⟨I,f,card⟩
  refine ⟨u,Level.ext (funext fun i => ?_)⟩
  by_cases h : i ∈ I.1
  · exact ((zero u i).mpr h).trans ((mem i).mp h).symm
  · exact (succ u ⟨i,h⟩).trans (p _)

def equiv : Data w ι ≃ Level w ι := Equiv.ofBijective cons ⟨injective,surjective⟩

lemma weights (u : Data w ι) (z : ι → K) :
    levelStripe (cons u) z =
      stripe z u.1.1 * levelStripe u.2 (fun i => z i) := by
  unfold stripe levelStripe
  have part (g : ι → K) :
      (∏ i, g i) = (∏ i ∈ u.1.1, g i) * (∏ i : {i // i ∉ u.1.1}, g i) := by
    rw [← Finset.prod_subtype (u.1.1ᶜ) (fun _ => Finset.mem_compl) g,
        Finset.prod_mul_prod_compl]
  rw [part]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [part]
    rw [Finset.prod_eq_one (s := u.1.1) (by
      intro j hj
      rw [(zero u i).mpr hi,(zero u j).mpr hj,ite_eq_right (lt_irrefl _)])]
    rw [one_mul, Finset.prod_subtype (u.1.1ᶜ) (fun _ => Finset.mem_compl)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [(zero u i).mpr hi,succ,ite_eq_left (Fin.succ_pos _)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [part, Finset.prod_eq_one (s := u.1.1) (by
      intro j hj; rw [(zero u j).mpr hj, ite_eq_right (not_lt.mpr (Fin.zero_le _))]),
      one_mul]
    simp only [succ, Fin.succ_lt_succ_iff]

end LevelCons

end OAI.NumberTheory.Langlands.AG

end
end

/-!
## Flag expansion from Grassmann expansion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X : Space k} {M : QC X} {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {K : Type 1} [Field K] {φ : A X →+* K}

namespace Slices

open FlagShape
variable {m : ℕ} {w : Fin (m+1) → ℕ}

private def tailLift (s : Slices M ι) (u : LevelCons.Data w ι) :
    X ⟶ FlagB (Grass.K M (w 0)) (Fin.tail w) :=
  (s.rest u.1).flag u.2 ≫ (flagD (Grass.K M (w 0)) (Fin.tail w)).pullMap (s.grass u.1)

omit [ChowBM k] [Biv (Space k)] [Orientation k] in
private lemma tailLift_cons (s : Slices M ι) (u : LevelCons.Data w ι) :
    s.tailLift u ≫ FlagB.cons M w = s.flag (LevelCons.cons u) := by
  ext R x : 1
  refine congrArg (Sigma.mk x) ?_
  let y := FlagPoint.cons w (s.pt u.1 x) ((s.rest u.1).fp u.2 x)
  let z := s.fp (LevelCons.cons u) x
  change y = z
  refine FlagPoint.ext (funext fun v => ?_)
  cases v using Fin.cases with
  | zero => rw [y.zero, z.zero]
  | succ v =>
    change (y.project v.succ).kernel = (z.project v.succ).kernel
    refine congrArg QuotientPoint.kernel (grass_eq ?_)
    rintro _ ⟨a,ha,rfl⟩
    refine (s.mem_fp ..).mpr fun i hi => ?_
    by_cases h : i ∈ u.1.1
    · exact (s.mem_pt ..).mp a.2 i h
    · exact ((s.rest _).mem_fp u.2 _ _ a).mp ha ⟨i,h⟩ (by
        rwa [show i = (⟨i,h⟩ : {i // i ∉ u.1.1}).val from rfl,
          LevelCons.succ,Fin.val_succ,Fin.val_succ,Nat.add_lt_add_iff_right] at hi)

variable [ProperCancel (Space k)] [FlatBasic k] [GrassChowAPI k] [GrassExpansionAPI k]
  {s : Slices M ι} {z : ι → K}

omit [DecidableEq ι] [GrassChowAPI k] [GrassExpansionAPI k] in
private lemma nil (w : Fin 0 → ℕ) (hc : Fintype.card ι = ∑ i, w i) :
    Op.Expansion φ (flatOp (FlagB.π M w)) s.flag s.flag_π
      (fun l => (levelStripe l z)⁻¹) := by
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by simpa using hc)
  let : Unique (Level w ι) :=
    { default := Level.ofCardEq w hc
      uniq := fun _ => Level.ext (funext (isEmptyElim ·)) }
  have := FlagB.nil M w (by simpa using s.hasRank)
  exact Op.Expansion.flat_unit _ _ fun _ => by simp [levelStripe]

attribute [local irreducible] stripe levelStripe

lemma Weight.flag {w : Fin m → ℕ} (hz : s.Weight φ z) (hc : Fintype.card ι = ∑ i, w i) :
    Op.Expansion φ (flatOp (FlagB.π M w)) s.flag s.flag_π
      (fun l => (levelStripe l z)⁻¹) := by
  induction m generalizing M ι with
  | zero => exact nil w hc
  | succ m ih =>
    have hd : Fintype.card ι = w 0 + ∑ i, Fin.tail w i := by rw [hc, Fin.sum_univ_succ]; rfl
    have hm : M.HasRank (∑ i, w i) := hc ▸ s.hasRank
    have gg := (GrassChowAPI.grass_smooth s.hasRank (w 0)).flat
    have ff := (FlagB.tower _ (FlagB.hasRank_K M w hm)).flat
    have fg := (FlagB.tower w hm).flat
    have he : Op.Expansion φ (flatOp (FlagB.π (Grass.K M (w 0)) (Fin.tail w) ≫ Grass.π M _))
        (fun u : LevelCons.Data w ι => s.tailLift u) (fun _ => rfl)
        (fun u => (stripe z u.1.1)⁻¹ * (levelStripe u.2 (fun i => z i))⁻¹) := by
      refine (hz.grass (by omega)).flat_tower gg ff rfl
        (t := fun i l => s.tailLift ⟨i,l⟩) (d := fun _ _ => rfl)
        (b := fun _ l => (levelStripe l (fun i => z i))⁻¹) ?_
      intro I
      have h : Fintype.card {i // i ∉ I.1} = ∑ i, Fin.tail w i := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, I.2]
        omega
      exact Op.Expansion.flat_fiber gg ff
        ((flagD (Grass.K M (w 0)) (Fin.tail w)).pull_square (s.grass I))
        (ih (hz.rest I) h) (fun _ => rfl)
    refine (he.flat_iso fg (FlagB.cons M w) rfl).reindex LevelCons.equiv (s.tailLift_cons) ?_
    intro u
    change _ = (levelStripe (LevelCons.cons u) z)⁻¹
    rw [LevelCons.weights, mul_inv]

end Slices

end OAI.NumberTheory.Langlands.AG

end
end
