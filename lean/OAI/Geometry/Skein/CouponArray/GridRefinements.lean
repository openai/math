import OAI.CategoryTheory.DG.SimplexTest
import OAI.Geometry.Skein.CouponArray.GridPartitions
import OAI.Topology.PrismDescent.Deformations

/-!
Refinements of an ordered grid induce maps on rows and preserve the resolution criterion.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function _root_.CategoryTheory Functor Opposite OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.SimplicialHomotopy OAI.Topology.PrismDescent

variable {P Q : Topology.Prism}

namespace RefinementSystem
variable {X D : PrismPresheaf} (b : RefinementSystem X D)

/-! Application of open descent. -/

def file : LabelSystem X where
  labels := {
    obj A := b.Flag A.unop 0
    map r := ↾fun s => s.pull r.unop
    map_id _ := ConcreteCategory.hom_ext _ _ Flag.pull_id
    map_comp _ _ := ConcreteCategory.hom_ext _ _ fun s => s.pull_comp ..
  }
  «over» := {app := fun _ => ↾Flag.x, naturality := fun _ _ _ => rfl}
  rel s t := s.x = t.x ∧ b.rel (s.tag 0) (t.tag 0)
  refl _ := ⟨rfl, b.refl _⟩
  trans h k := ⟨h.1.trans k.1, b.trans h.2 k.2⟩
  same h := h.1
  mono r _ _ h := ⟨congrArg (X.map r.op) h.1, b.rel_pull r h.2⟩

def single {x : X.obj (op P)} {d} (h : b.test x d) : b.Flag P 0 :=
  ⟨x, fun _ => d, fun _ => h, fun _ => b.refl _⟩

def Refining : Prop :=
  ∀ (P : Topology.Prism) (x : X.obj (op P)) (l : List (D.obj (op P))),
    (∀ d ∈ l, b.test x d) →
    ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
      ∀ (Q : Topology.Prism) (r : Q ⟶ P), range r ⊆ U →
        ∃ e, b.test (X.map r.op x) e ∧
          ∀ d ∈ l, b.rel (D.map r.op d) e

lemma local_file (h : b.Refining) : b.file.Local := by
  intro P x l s p
  change List (b.Flag P 0) at l
  change ∀ a ∈ l, a.x = x at s
  have valid : ∀ d ∈ l.map (fun a => a.tag 0), b.test x d := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact s a ha ▸ a.valid 0
  obtain ⟨U, hU, hp, r⟩ := h P x _ valid p
  refine ⟨U, hU, hp, fun Q t k => ?_⟩
  obtain ⟨e, v, m⟩ := r Q t k
  exact ⟨b.single v, rfl, fun a ha =>
    ⟨congrArg (X.map t.op) (s a ha), m _ (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩⟩

def expand :
    b.diag ⟶ (𝟭 SimplexCategoryᵒᵖ).prod' Topology.Prism.simplexFunctor.op ⋙ b.file.flags where
  app _ := ↾fun s => ⟨fun i => b.single (s.valid i), fun _ _ h => ⟨rfl, s.mono h⟩⟩
  naturality _ _ _ := rfl

lemma expand_iso : IsIso b.expand := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro s t e
    have k (i) : b.single (s.valid i) = b.single (t.valid i) :=
      congrFun (congrArg Subtype.val e) i
    exact Flag.ext (congrArg (Flag.x (n := 0)) (k 0)) (funext fun i =>
      congrFun (congrArg Flag.tag (k i)) 0)
  · rintro ⟨s, h⟩
    change Fin (n.unop.len+1) → b.Flag (Topology.Prism.simplexFunctor.obj n.unop) 0 at s
    have k (i) : (s 0).x = (s i).x := (h 0 i (Fin.zero_le i)).1
    refine ⟨⟨_, _, fun i => show b.test (s 0).x ((s i).tag 0) from
      (k i).symm ▸ (s i).valid 0,
      fun g => (h _ _ g).2⟩, Subtype.ext (funext fun i => Flag.ext (k i) ?_)⟩
    exact funext fun j => congrArg (s i).tag (Subsingleton.elim (α := Fin 1) ..)

theorem resolves_of_refining [Descent] (h : b.Refining) : b.Resolves :=
  haveI := b.expand_iso
  (WeakEq.iso (C := SmallSSet) b.expand).comp
    ((homotopyFinal_prism_pair.test_over base homotopyFinal_prism b.file.aug).mp
      (Descent.flags _ (b.local_file h)))

variable {b} {E : PrismPresheaf} {d : RefinementSystem X E}

structure RefinementMap (b : RefinementSystem X D) (d : RefinementSystem X E) (i : D ⟶ E) :
    Prop where
  send {P : Topology.Prism} {a c} : b.rel a c →
    d.rel (i.app (op P) a) (i.app (op P) c)
  valid {P : Topology.Prism} {x a} : b.test x a → d.test x (i.app (op P) a)

def RefinementMap.map {i : D ⟶ E} (h : RefinementMap b d i) : b.diag ⟶ d.diag where
  app _ := ↾fun s => ⟨s.x, fun j => i.app _ (s.tag j),
    fun _ => h.valid (s.valid _), fun g => h.send (s.mono g)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => by
    apply Flag.ext
    · rfl
    · exact funext fun j => ConcreteCategory.congr_hom
        (i.naturality (Topology.Prism.simplexFunctor.map f.unop).op) (x.tag (f.unop j))

open Category in
private lemma cancel {U V Z : SmallSSet} (f : U ⟶ Z) (g : V ⟶ Z)
    (i : U ⟶ V) (r : V ⟶ U)
    (h : i ≫ g = f) (k : r ≫ f = g)
    (e : i ≫ r = 𝟙 _) (w : WeakEq g) :
    WeakEq f := by
  have : IsIso (ho g) := w.isIso
  refine sat f ⟨inv (ho g) ≫ ho r, ?_, ?_⟩
  · rw [← h, ho_comp, assoc, IsIso.hom_inv_id_assoc, ← ho_comp, e, ho_id]
  · rw [assoc, ← ho_comp (f := r), k, IsIso.inv_hom_id]

theorem retract (i : D ⟶ E) (r : E ⟶ D) (e : ∀ (P : Topology.Prism) a,
    r.app (op P) (i.app (op P) a) = a)
    (g : RefinementMap b d i) (k : RefinementMap d b r) (v : d.Resolves) :
    b.Resolves :=
  cancel b.aug d.aug g.map k.map rfl rfl
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
      apply Flag.ext
      · rfl
      · exact funext fun j => e _ (x.tag j))) v

/-! Finite deformation criterion. -/

open OAI.Topology.Prism (interval fst onLeft prodMap simplexFunctor)

variable {Y : PrismPresheaf}

def Fits {m : ℕ} (b : RefinementSystem X D) (x : X.obj (op P))
    (l : Fin m → D.obj (op P)) : Prop :=
  ∀ j, b.test x (l j)

def Good {m : ℕ} (f : Y ⟶ X) (a : RefinementSystem Y D) (x : X.obj (op P))
    (l : Fin m → D.obj (op P)) : Prop :=
  ∃ y, f.app _ y = x ∧ a.Fits y l

structure DeformationComparison (a : RefinementSystem Y D) (b : RefinementSystem X D) (f : Y ⟶ X) :
    Prop where
  inj (P : Topology.Prism) : Injective (f.app (op P))
  test {P : Topology.Prism} {y d} : a.test y d → b.test (f.app (op P) y) d
  rel {P : Topology.Prism} {d e : D.obj (op P)} : a.rel d e ↔ b.rel d e

  exists_homotopies (m : ℕ) {I : Type} [Finite I] (P : I → Topology.Prism)
    (x : ∀ i, X.obj (op (P i)))
    (l : ∀ i, Fin m → D.obj (op (P i))) (h : ∀ i, b.Fits (x i) (l i)) :
    ∃ w : ∀ i, X.obj (op ((P i).prod interval)),
      (∀ i j (r : P i ⟶ P j), X.map r.op (x j) = x i →
        (∀ k, D.map r.op (l j k) = l i k) →
        X.map (prodMap r (𝟙 interval)).op (w j) = w i) ∧
      (∀ i, b.Fits (w i) (fun k => D.map (fst ..).op (l i k))) ∧
      (∀ i, X.map (onLeft _ 0).op (w i) = x i) ∧
      (∀ i, Good f a (X.map (onLeft _ 1).op (w i)) (l i)) ∧
      ∀ i, Good f a (x i) (l i) → Good f a (w i)
        (fun k => D.map (fst ..).op (l i k))

def row (b : RefinementSystem X D) (n : ℕ) : PrismPresheaf where
  obj A := b.Flag A.unop n
  map r := ↾fun s => s.pull r.unop
  map_id _ := ConcreteCategory.hom_ext _ _ Flag.pull_id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun s => s.pull_comp ..

def rows (b : RefinementSystem X D) : SimplexCategoryᵒᵖ ⥤ SmallSSet where
  obj n := simplexFunctor.op ⋙ b.row n.unop.len
  map f := {app := fun _ => ↾fun s => s.sub f.unop, naturality := fun _ _ _ => rfl}
  map_id _ := rfl
  map_comp _ _ := rfl

namespace DeformationComparison
variable {a : RefinementSystem Y D} {f : Y ⟶ X} (h : DeformationComparison a b f)
include h

lemma base_shrinks : ShrinksIntoImage f := by
  intro I _ P x
  obtain ⟨w, u, _, s, t, v⟩ :=
    h.exists_homotopies 0 P x (fun _ => (fun i => Fin.elim0 i)) (fun _ => (fun i => Fin.elim0 i))
  exact ⟨{
    T := interval
    s := 0
    t := 1
    deform := w
    natural i j r e := u i j r e (fun i => Fin.elim0 i)
    start := s
    finish i := let ⟨_, e, _⟩ := t i; ⟨_, e⟩
    keep i := fun ⟨_, e⟩ => let ⟨_, k, _⟩ := v i ⟨_, e, (fun i => Fin.elim0 i)⟩; ⟨_, k⟩
  }⟩

def rowMap (n : ℕ) : a.row n ⟶ b.row n where
  app _ := ↾fun s => ⟨f.app _ s.x, s.tag, fun i => h.test (s.valid i),
    fun e => h.rel.mp (s.mono e)⟩
  naturality _ _ r := ConcreteCategory.hom_ext _ _ fun s => by
    apply Flag.ext
    · exact ConcreteCategory.congr_hom (f.naturality r) s.x
    · rfl

def rowsMap : a.rows ⟶ b.rows where
  app n := whiskerLeft _ (h.rowMap n.unop.len)
  naturality _ _ _ := rfl

lemma row_inj (n) (P : Topology.Prism) : Injective ((h.rowMap n).app (op P)) := by
  intro s t e
  exact Flag.ext (h.inj P (congrArg Flag.x e)) (congrArg (Flag.tag (b := b)) e)

lemma hit {n : ℕ} (s : b.Flag P n) : InImage (h.rowMap n) _ s ↔ Good f a s.x s.tag := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, rfl, t.valid⟩
  · rintro ⟨y, e, m⟩
    refine ⟨⟨y, s.tag, m, fun k => h.rel.mpr (s.mono k)⟩, ?_⟩
    apply Flag.ext
    · exact e
    · rfl

lemma row_shrinks (n : ℕ) : ShrinksIntoImage (h.rowMap n) := by
  intro I _ P x
  change ∀ i, b.Flag (P i) n at x
  obtain ⟨w, u, m, s, t, v⟩ := h.exists_homotopies _ P (fun i => (x i).x) (fun i => (x i).tag)
    (fun i => (x i).valid)
  let d (i) : b.Flag ((P i).prod interval) n :=
    ⟨w i, _, m i, fun e => b.rel_pull _ ((x i).mono e)⟩
  have tag (i) (p : interval) :
      ((d i).pull (onLeft _ p)).tag = (x i).tag :=
    funext fun k => (D.map_comp_apply _ _ _).symm.trans
      (show D.map (𝟙 _) ((x i).tag k) = _ from D.map_id_apply _ _)
  refine ⟨⟨interval, 0, 1, d, ?_, ?_, ?_, ?_⟩⟩
  · intro i j r e
    have g (k) : D.map r.op ((x j).tag k) = (x i).tag k :=
      congrFun (congrArg Flag.tag e) k
    apply Flag.ext
    · exact u i j r (congrArg Flag.x e) g
    funext k
    exact (D.map_comp_apply _ _ _).symm.trans
      ((D.map_comp_apply r.op _ _).trans (congrArg (D.map (fst ..).op) (g k)))

  · intro i
    apply Flag.ext
    · exact s i
    · exact tag i 0
  · intro i
    change InImage (h.rowMap n) _ ((d i).pull (onLeft _ 1))
    rw [hit, tag]
    exact t i
  · exact fun i e => (h.hit _).mpr (v i ((h.hit _).mp e))

theorem iff_resolves [Descent] : a.Resolves ↔ b.Resolves := by
  have wx := (homotopyFinal_prism.test _).mp
    (Descent.shrinking _ h.inj h.base_shrinks)
  have w (n) := (homotopyFinal_prism.test _).mp
    (Descent.shrinking _ (h.row_inj n) (h.row_shrinks n))
  have wb := @diagonal_homotopical _ _ h.rowsMap (fun n => w n.unop.len)
  exact (wx.left (f := a.aug)).symm.trans (wb.right (g := b.aug))

end DeformationComparison
end RefinementSystem

namespace GridCompatibility

open CouponArray SSet MonoidalCategory Limits Simplicial

variable {D X : ArraySystem} {R : OrderedGrids D} (W : GridCompatibility R X)
  {u : ArrayIdx} (x : X.atP P u)

lemma contract (d : D.atP P u) (v : W.test x d)
    (m : ∀ e, W.test x e → R.rel d e) :
    WeakEq (terminal.from (ArraySystem.lifts W.aug x)) := by
  let c : ⊤_ SmallSSet ⟶ ArraySystem.lifts W.aug x := {
    app := fun _ => ↾fun _ =>
      ⟨⟨x, fun _ => d, fun _ => v, fun _ => R.refl d⟩, rfl⟩
    naturality := fun _ _ _ => rfl
  }
  let g : ArraySystem.lifts W.aug x ⊗ Δ[1] ⟶ ArraySystem.lifts W.aug x := {
    app := fun _ => ↾fun z =>
      let s := z.1.val
      let t := stdSimplex.asOrderHom z.2
      have h : s.x = x := z.1.property
      have good (i) : W.test x (s.tag i) := h ▸ s.valid i
      ⟨⟨x, fun i => if t i = 0 then d else s.tag i,
        fun i => by split; exact v; exact good i, by
          intro i j e
          split
          · split
            · exact R.refl d
            · exact m _ (good j)
          · rename_i ne
            rw [ite_eq_right (ne_of_gt ((lt_of_le_of_ne (Fin.zero_le _) (Ne.symm ne)).trans_le
              (t.monotone e)))]
            exact s.mono e⟩, rfl⟩
    naturality := fun _ _ _ => rfl
  }

  refine sat _ ⟨ho c, ?_, ?_⟩
  · rw [← ho_comp, ← ho_id]
    refine ho_homotopy (homotopy g rfl ?_)
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => by
      apply Subtype.ext; apply RefinementSystem.Flag.ext
      · exact z.property.symm
      · rfl)
  · rw [← ho_comp, ← ho_id]
    exact congrArg ho (terminal.hom_ext ..)

end GridCompatibility

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
