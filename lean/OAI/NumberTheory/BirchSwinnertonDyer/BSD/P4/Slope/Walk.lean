module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Atlas

/-!
# Testing walks

Go from vanishing of the marked track along any walk to path
vanishing. This is where we use the transfer property from the
atlas construction.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect Canvas P3.Global

universe r
variable {I : Type} {R : Type r} [Ring R] {n : ℕ}

def zone (s : PathShape I n) : Zig n → Block I
  | .base i => s.v i
  | .left i => s.v i.castSucc
  | .right i => s.v i.succ
  | .both i => (s.v i.castSucc).union (s.v i.succ)

lemma zone_le (s : PathShape I n) {i j} (a : i ⟶ j) :
    (zone s j).s ⊆ (zone s i).s := by
  cases a with
  | back => exact Set.subset_union_left
  | next => exact Set.subset_union_right
  | f | g => exact Set.Subset.refl _

structure Walk (σ : Supports I R) (s : PathShape I n) where
  base : ∀ i, σ.Mod (s.v i).s
  link : ∀ i : Fin n, σ.Link (s.v i.castSucc) (s.a i) (s.v i.succ)
    (base i.castSucc) (base i.succ)

namespace Walk

variable {σ : Supports I R} {s : PathShape I n} (W : Walk σ s)

@[instance_reducible]
def member : ∀ i, σ.Mod (zone s i).s
| .base i => W.base i
| .both i => σ.res (W.link i).N (Set.union_subset_union_left _ Set.subset_union_left)
| .left i => σ.res (W.link i).N (Set.subset_union_left.trans Set.subset_union_left)
| .right i => σ.res (W.link i).N Set.subset_union_right

def pass {i j} (a : i ⟶ j) : σ.res (W.member i) (zone_le s a) ⟶ W.member j :=
  match a with
  | .f i => (W.link i).f
  | .back _ | .next _ => 𝟙 _
  | .g i => (W.link i).g

attribute [local instance] Abelian.hasFiniteBiproducts

variable {p : Cfg} {M : Type} {ν : Block I → Set ℝ} (T : Atlas p M ν σ)

abbrev location (i) := T.office (zone s i) (W.member i)

def move {i j} (a : i ⟶ j) : (W.location T i).ink ⟶ (W.location T j).ink :=
  match a with
  | .f i => (T.door _).panel.ink.whisker (RObj.evalPMap (W.link i).f)
  | .g i => (T.door _).panel.ink.whisker (RObj.evalPMap (W.link i).g)
  | .back i =>
    (T.hinge (zone_le s (.back i))).edge.post (W.member (.both i)).evalP
  | .next i =>
    (T.hinge (zone_le s (.next i))).edge.post (W.member (.both i)).evalP

@[instance_reducible]
def roster : Roster n p M AddCommGrpCat.{max 1 r} where
  axes i := ν (zone s i)
  le a := (T.hinge (zone_le s a)).le
  paint := W.location T
  move := W.move T
  clear i := (T.hinge (zone_le s (.back i))).clear.post (W.member (.both i)).evalP

end Walk

open Category

section
variable {C D : Type*} [Category* C] [Category* D]

/-- Paste five squares (locally, inside one link). -/
private lemma paste
    {B L P U V : D} {f : B ⟶ L} {b : P ⟶ L} [IsIso b]
    {f' : P ⟶ U} {g : U ⟶ V}
    {B' L' U' V' : C} (i : B' ⟶ L') (j : L' ⟶ U') (k : U' ⟶ V')
    (F : C ⥤ D)
    {x : B ⟶ F.obj B'} {l : L ⟶ F.obj L'} {r : U ⟶ F.obj U'}
    {y : V ⟶ F.obj V'}
    (s : f ≫ l = x ≫ F.map i)
    (m : b ≫ l ≫ F.map j = f' ≫ r)
    (t : g ≫ y = r ≫ F.map k) :
    (f ≫ inv b ≫ f' ≫ g) ≫ y = x ≫ F.map (i ≫ j ≫ k) := by
  rw [assoc, assoc, assoc, t, ← assoc f', ← m, assoc, assoc,
    IsIso.inv_hom_id_assoc, ← assoc f, s, assoc, F.map_comp, F.map_comp]

private lemma gone [Abelian D]
    {X : Track n D} (h : Van n X)
    (F : AddCommGrpCat ⥤ D) [F.Faithful] [F.PreservesZeroMorphisms]
    (Y : Fin (n+1) → AddCommGrpCat) (f : ∀ i : Fin n, Y i.castSucc ⟶ Y i.succ)
    (p : ∀ i, X.obj (.base i) ⟶ F.obj (Y i))
    (s : ∀ i, Epi (p i))
    (m : ∀ i, h.back.step i ≫ p i.succ = p i.castSucc ≫ F.map (f i))
    (z : ∀ i, Y i) (t : ∀ i : Fin n, (f i) (z i.castSucc) = z i.succ) :
    z (Fin.last n) = 0 := by
  have go (j) : ∃ a : Y 0 ⟶ Y j, a (z 0) = z j ∧
      h.back.across (Fin.zero_le j) ≫ p j = p 0 ≫ F.map a := by
    induction j using Fin.induction with
    | zero =>
      exact ⟨𝟙 _, rfl, by simp [Back.across_same]⟩
    | succ i ih =>
      obtain ⟨a,e,g⟩ := ih
      refine ⟨a ≫ f i, ?_, ?_⟩
      · change f i (a (z 0)) = _
        rw [e, t]
      rw [h.back.across_comp (Fin.zero_le i.castSucc) Fin.castSucc_lt_succ.le,
        Back.across_succ, assoc, m, ← assoc, g, assoc, F.map_comp]
  obtain ⟨a,e,g⟩ := go (Fin.last n)
  have za : a = 0 := by
    apply F.map_injective
    rw [← cancel_epi (p 0), ← g, h.zero _ (by simp), zero_comp, F.map_zero, comp_zero]
  rw [← e, za]
  rfl

end

variable {p : Cfg} {M : Type} [Finite M] [Nontrivial R]
    {σ : Supports I R} {s : PathShape I n} {ν : Block I → Set ℝ} (T : Atlas p M ν σ)

lemma vanishes (m : ℤ) (h : ∀ W : Walk σ s, Van n (H (W.roster T).marked m)) :
    T.system.Vanishes m s := by
  intro Y L z t
  let W : Walk σ s := ⟨Y,L⟩
  refine gone (h W) PIP.const (fun i => (T.system.H (s.v i) m).obj (Y i))
    (fun i => T.system.linkH (L i) (s.vv_succ i) m)
    (fun i => T.report (s.v i) (Y i) m)
    (fun i => inferInstanceAs (Epi (T.report _ (Y i) m))) ?_ z t
  intro i
  have := (h W).back i
  unfold Back.step System.linkH
  exact paste _ _ _ _ (T.report_nat (L i).f m)
    (T.report_transfer (s.vv_succ i) (W.member (.both i)) m)
    (T.report_nat (L i).g m)

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
