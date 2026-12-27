module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Sparse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl

/-!
# Long products on bands

A chain of polynomial length, with each edge costing a shift
bounded moderately. If edges pass tame tests jointly and start and
end points have tame frames, then the full composite passes as well.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory

universe v u₀

namespace BSD.P4.Wide.Band

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type u₀} [Category.{v} C] [Preadditive C]

section
variable {n : ℕ} {X : Fin (n+1) → Band C}
variable (f : ∀ j, X (src j) ⟶ X (tgt j))
variable {k l : Fin (n+1) → ℝ}

lemma allows_chain (h : ∀ j, (f j).Allows (k (src j)) (k (tgt j))) :
    (chain f).Allows (k fstV) (k lastV) := by
  induction n with
  | zero => exact Hom.Allows.id _ le_rfl
  | succ n ih => exact (h _).comp (ih (k:=k ∘ tgt) _ (fun j => h (tgt j)))

lemma app_chain (h : ∀ j, (f j).Allows (k (src j)) (k (tgt j)))
    (e : ∀ j, (f j).Allows (l (src j)) (l (tgt j))) :
    chain (X:=fun j => (X j).B (k j) (l j)) (fun j => (f j).app (h j) (e j)) =
      (chain f).app (allows_chain _ h) (allows_chain _ e) := by
  induction n with
  | zero => exact (Hom.app_id_self ..).symm
  | succ n ih =>
    rw [chain_cons]
    refine (congrArg ((f fstV).app (h _) (e _) ≫ ·) (ih (X:=X ∘ tgt) (k:=k ∘ tgt) (l:=l ∘ tgt) (fun j => f (tgt j))
      (fun j => h (tgt j)) (fun j => e (tgt j)))).trans ?_
    exact Hom.app_app ..

end

variable {I : Type} {u : I → ℝ}
variable {T : TameSys C} [T.Law]
variable {n : I → ℕ} {X : ∀ i, Fin (n i+1) → Band C}
variable {f : ∀ i j, X i (src j) ⟶ X i (tgt j)}
variable {F : ∀ i, (X i fstV).Frame} {G : ∀ i, (X i lastV).Frame}

private lemma index_mod (hn : Poly u (fun i => (n i : ℝ))) :
    Moderate (fun ij : Σ i, Fin (n i + 1) => u ij.1) (fun ij => (ij.2.val : ℝ)) :=
  (hn.moderate.comp Sigma.fst).of_le' fun ij => by
    simpa using Nat.lt_succ_iff.mp ij.2.isLt

theorem MapTest.telescope' (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (hn : Poly u (fun i => (n i : ℝ))) (hp : ∀ i, 0 < n i)
    (hf : MapTest T (fun ij : Σ i, Fin (n i) => u ij.1) (fun ij => f ij.1 ij.2))
    {M : I → ℝ} (hM : Moderate u M) (fit : ∀ i j, (f i j).Fits (.shift (M i))) :
    MapTest T u (fun i => chain (f i)) := by
  refine of_tests hF hG (fun {a b} ma mb => ?_)
  let c i := b i + n i * M i
  let post (z : I → ℝ) i (j : Fin (n i + 1)) := z i - j.val * M i
  let k := post a
  let l := post c
  have m {z} (mz : Moderate u z) :
      Moderate (fun ij : Σ i, Fin (n i+1) => u ij.1) (fun ij => post z ij.1 ij.2) :=
    (mz.comp Sigma.fst).sub ((index_mod hn).mul (hM.comp Sigma.fst))
  have mk := m ma
  have ml := m (z:=c) (mb.add (hn.moderate.mul hM))
  have g z i j : (f i j).Allows (post z i (src j)) (post z i (tgt j)) :=
    (fit i j).allows (by
      rw [Toll.shift_edge]
      dsimp [post]
      push_cast
      exact le_of_eq (by ring))
  have a₁ : a = fun i => k i fstV := funext fun _ => by simp [k,post]
  have b₁ : b = fun i => l i lastV := funext fun _ => by simp [l,post,c]
  rw [a₁,b₁]
  refine ⟨_,_,mk.comp (fun i => ⟨i,lastV⟩),ml.comp (fun i => ⟨i,fstV⟩),
    fun i => allows_chain _ (g a i),fun i => allows_chain _ (g c i),?_⟩
  refine TameSys.GoodMap.congr ?_ (fun i => app_chain (f i) (g a i) (g c i))
  refine TameSys.GoodMap.chain_pos (X:=fun i j => (X i j).B (k i j) (l i j)) hn hp ?_
  let r (ij : Σ i, Fin (n i)) : Σ i, Fin (n i+1) := ⟨ij.1,src ij.2⟩
  let s (ij : Σ i, Fin (n i)) : Σ i, Fin (n i+1) := ⟨ij.1,tgt ij.2⟩
  exact hf.app (mk.comp r) (ml.comp r) (mk.comp s) (ml.comp s)
    (fun ij => g a ij.1 ij.2) (fun ij => g c ij.1 ij.2)

/-- Long chain of band maps, jointly tested; each fits a shift. -/
theorem MapTest.telescope (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (hn : Poly u (fun i => (n i : ℝ))) (hp : ∀ i, 0 < n i)
    (hf : MapTest T (fun ij : Σ i, Fin (n i) => u ij.1) (fun ij => f ij.1 ij.2))
    {M} (hM : Moderate (fun ij : Σ i, Fin (n i) => u ij.1) M)
    (fit : ∀ i j, (f i j).Fits (.shift (M ⟨i,j⟩))) :
    MapTest T u (fun i => chain (f i)) := by
  have hpos (i) : Nonempty (Fin (n i)) := ⟨⟨0,hp i⟩⟩
  choose r hr using fun i => Finite.exists_max (fun j : Fin (n i) => M ⟨i,j⟩)
  exact telescope' hF hG hn hp hf (hM.comp (fun i => ⟨i,r i⟩))
    (fun i j => (fit i j).mono (fun x => add_le_add le_rfl (hr i j)))

theorem MapTame.telescope (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (hn : Poly u (fun i => (n i : ℝ))) (hp : ∀ i, 0 < n i)
    (hf : MapTame T (fun ij : Σ i, Fin (n i) => u ij.1) (fun ij => f ij.1 ij.2))
    {M} (hM : Moderate (fun ij : Σ i, Fin (n i) => u ij.1) M)
    (fit : ∀ i j, (f i j).Fits (.shift (M ⟨i,j⟩))) :
    MapTame T u (fun i => chain (f i)) := by
  intro J w r e
  let s (ij : Σ i, Fin (n (r i))) : Σ i, Fin (n i) := ⟨r ij.1,ij.2⟩
  exact MapTest.telescope (X:=fun i => X (r i)) ((hF.reindex r).mono e) ((hG.reindex r).mono e)
    ((hn.comp r).mono e) (fun i => hp (r i)) (hf s (e.comp Sigma.fst))
    ((hM.comp s).mono (e.comp Sigma.fst)) (fun i j => fit (r i) j)

end BSD.P4.Wide.Band

end

/-!
# Dialling in one leaf at a time

Common geometry for restriction and reset. Dead-mask-target
restrictions are the exception to individual spoke comparison;
we stratify them off before using this geometric telescope.
-/

@[expose] public noncomputable section

namespace BSD.P4.Ribbon.Dial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Stars

variable {X Y Z : Ribbon} {s t : Set ℝ} {x : ℝ}

/-- Axis data align. -/
structure Twin (X Y : Ribbon) (x : ℝ) : Prop where
  root : X.star.root = Y.star.root
  base : X.base x = Y.base x
  face : x ∈ X.star.face ↔ x ∈ Y.star.face
  wind : X.star.wind x = Y.star.wind x

namespace Twin

lemma leaf (h : Twin X Y x) : x ∈ X.leaves ↔ x ∈ Y.leaves := by
  simp only [leaves,Finset.mem_erase,h.face,h.root]

lemma width (h : Twin X Y x) : X.width x = Y.width x :=
  congrArg _ h.base

lemma spoke (h : Twin X Y x) : X.star.spoke x = Y.star.spoke x := h.wind

lemma edge (h : Twin X Y x) : X.edge x = Y.edge x := by
  simp only [Ribbon.edge,h.leaf,h.spoke]

lemma refl (X x) : Twin X X x := ⟨rfl,rfl,.rfl,rfl⟩

lemma symm (h : Twin X Y x) : Twin Y X x :=
  ⟨h.root.symm,h.base.symm,h.face.symm,h.wind.symm⟩

lemma trans (i : Twin X Y x) (j : Twin Y Z x) : Twin X Z x :=
  ⟨i.root.trans j.root,i.base.trans j.base,i.face.trans j.face,i.wind.trans j.wind⟩

lemma live (h : Twin X Y x) {d} : x ∈ X.live d ↔ x ∈ Y.live d := by
  simp only [mem_live,h.face,h.base]

end Twin

lemma same (hc : X.coeff = Y.coeff) (hs : X.scale = Y.scale) (h : ∀ x, Twin X Y x) :
    X = Y :=
  Ribbon.ext (Aster.ext (Finset.ext (fun x => (h x).face))
    (h 0).root (funext (fun x => (h x).wind))) (funext (fun x => (h x).base)) hc hs

open Classical

/-- Select Y on s, X elsewhere. At malformed pairs of roots may have
an extra leaf. -/
@[instance_reducible] def mix (X Y : Ribbon) (s : Set ℝ) : Ribbon where
  star := {
    root := X.star.root
    face := insert X.star.root ((X.star.face.filter (· ∉ s)) ∪ (Y.star.face.filter (· ∈ s)))
    root_mem := Finset.mem_insert_self ..
    wind := s.piecewise Y.star.wind X.star.wind }
  base := s.piecewise Y.base X.base
  coeff := X.coeff
  scale := if X.star.root ∈ s then Y.scale else X.scale


lemma left (X Y : Ribbon) (m : x ∉ s) : Twin (mix X Y s) X x := by
  refine ⟨rfl,Set.piecewise_eq_of_notMem _ _ _ m,?_,Set.piecewise_eq_of_notMem _ _ _ m⟩
  simp [mix,m]
  rintro rfl; exact X.star.root_mem

lemma right (e : X.star.root = Y.star.root) (m : x ∈ s) : Twin (mix X Y s) Y x := by
  refine ⟨e,Set.piecewise_eq_of_mem _ _ _ m,?_,Set.piecewise_eq_of_mem _ _ _ m⟩
  simp [mix,m,e]
  rintro rfl; exact Y.star.root_mem

lemma empty (X Y : Ribbon) : mix X Y ∅ = X :=
  same rfl (by simp [mix]) (fun _ => left _ _ (Set.notMem_empty _))

lemma univ (e : X.star.root = Y.star.root) (c : X.coeff = Y.coeff) : mix X Y Set.univ = Y :=
  same c (by simp [mix]) (fun _ => right e (Set.mem_univ _))


lemma axes {C : Context} (e : X.star.root = Y.star.root) :
    (mix X Y s).axes C ⊆ X.axes C ∪ Y.axes C :=
  fun x hx => if m : x ∈ s then .inr ((right e m).live.mp hx)
    else .inl ((left X Y m).live.mp hx)

lemma valid {C : Context} (hx : X.Valid C) (hy : Y.Valid C)
    (e : X.star.root = Y.star.root) (s) :
    (mix X Y s).Valid C := by
  have pick x : ∃ z : Ribbon, z.Valid C ∧ Twin (mix X Y s) z x :=
    if m : x ∈ s then ⟨Y,hy,right e m⟩ else ⟨X,hx,left _ _ m⟩
  refine ⟨(hx.finite.union hy.finite).subset (axes e),
    (axes e).trans (Set.union_subset hx.subset hy.subset),?_,?_,?_⟩
  · intro x i
    obtain ⟨z,hz,j⟩ := pick x
    rw [j.spoke]
    exact hz.spoke (j.leaf.mp (mem_leaves _ |>.mpr i))
  · intro x i
    obtain ⟨z,hz,j⟩ := pick x
    rw [j.width]
    exact hz.spectator x (j.face.not.mp i)
  · simp only [mix]
    split
    · exact hy.pos
    exact hx.pos

lemma ctrl {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon}
    (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (e : ∀ i, (X i).star.root = (Y i).star.root) (s : I → Set ℝ) :
    Ctrl C u (fun i => mix (X i) (Y i) (s i)) := by
  have v i := valid (hx.valid i) (hy.valid i) (e i) (s i)
  let p i := (X i).star.root ∈ s i
  refine ⟨⟨hy.bases.ite hx.bases (fun j => j.2 ∈ s j.1),
    (hy.edges.ite hx.edges (fun j => j.2 ∈ s j.1)).congr ?_,
    hx.coeff,hy.scale.ite p hx.scale,
    (hy.inv_scale.ite p hx.inv_scale).congr ?_⟩,v,(hx.card.add hy.card).of_le' ?_⟩
  · intro j
    split
    next m => exact (right (e _) m).edge.symm
    next m => exact (left _ _ m).edge.symm
  · intro i; simp only [p,mix]; split <;> rfl
  · intro i
    rw [abs_of_nonneg (by positivity),← Nat.cast_add,Nat.cast_le]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le ..)
    rw [← Finset.coe_subset,Finset.coe_union,(v i).coe_support,
      (hx.valid i).coe_support,(hy.valid i).coe_support]
    exact axes (e i)


inductive Kind
| restriction
| reset

def Axis (k : Kind) (v : Place ℚ) (X Y : Ribbon) (x : ℝ) : Prop :=
  match k with
  | .restriction =>
    (x ∈ X.leaves → x ∈ Y.leaves) ∧
      (x ∈ X.leaves → Y.star.wind x ≤ X.star.wind x) ∧ X.base x ≤ Y.base x
  | .reset =>
    (x ∈ X.leaves ↔ x ∈ Y.leaves) ∧
      X.star.wind x = Y.star.wind x ∧
      (x ∉ X.leaves → X.base x = Y.base x) ∧
      Y.base x = X.base x + (Y.width x - X.width x) • P2.Pole.atBase v

/-- Axis-wise relation for dialling steps. -/
structure Step (k : Kind) (v : Place ℚ) (X Y : Ribbon) : Prop where
  root : X.star.root = Y.star.root
  coeff : X.coeff = Y.coeff
  axis : ∀ x, Axis k v X Y x

variable {k : Kind} {v : Place ℚ}


lemma Axis.congr {W} (a : Axis k v Y Z x) (h : Twin X Y x) (g : Twin W Z x) :
    Axis k v X W x := by
  cases k
  · unfold Axis; rw [h.leaf,h.wind,h.base,g.leaf,g.wind,g.base]; exact a
  · unfold Axis; rw [h.leaf,h.wind,h.base,h.width,g.leaf,g.wind,g.base,g.width]; exact a

lemma Axis.refl (k v X x) : Axis k v X X x := by
  cases k <;> simp [Axis]

namespace Step

lemma restriction (h : Restrict X Y) (j : Y.star.mask.Nonempty) (v) :
    Step .restriction v X Y :=
  ⟨h.root,h.coeff,fun x => ⟨fun i => h.leaves i,fun i =>
      Aster.wind_le_of_le h.star h.root j ((X.mem_leaves).mp i),h.base x⟩⟩

lemma of_reset (h : Reset X Y v) : Step .reset v X Y :=
  ⟨by rw [h.star],h.coeff,fun x => ⟨by rw [h.leaves],by rw [h.star],h.fixed x,h.shift x⟩⟩

lemma leaves (h : Step k v X Y) : X.leaves ⊆ Y.leaves :=
  fun x hx => by
    cases k
    · exact (h.axis x).1 hx
    · exact (h.axis x).1.mp hx

lemma restrict (h : Step .restriction v X Y) : Restrict X Y :=
  ⟨Aster.le_root
      (by rw [← X.insert_leaves,← Y.insert_leaves,h.root]; exact Finset.insert_subset_insert _ h.leaves)
      h.root (fun x i => (h.axis x).2.1 ((X.mem_leaves).mpr i)),
    h.root,h.coeff,fun x => (h.axis x).2.2⟩

lemma reset (h : Step .reset v X Y) : Reset X Y v := by
  have e := Finset.ext (fun x => (h.axis x).1)
  exact ⟨Aster.ext (by rw [← X.insert_leaves,← Y.insert_leaves,e,h.root]) h.root
    (funext (fun x => (h.axis x).2.1)),h.coeff,fun x => (h.axis x).2.2.1,
    fun x => (h.axis x).2.2.2⟩

lemma path (h : Step k v X Y) (j : s ⊆ t) :
    Step k v (mix X Y s) (mix X Y t) := by
  refine ⟨rfl,rfl,fun x => ?_⟩
  by_cases i : x ∈ s
  · exact (Axis.refl ..).congr (right h.root i) (right h.root (j i))
  by_cases l : x ∈ t
  · exact (h.axis x).congr (left _ _ i) (right h.root l)
  exact (Axis.refl ..).congr (left _ _ i) (left _ _ l)

lemma to_end (h : Step k v X Y) (s) : Step k v (mix X Y s) Y := by
  simpa only [univ h.root h.coeff] using h.path (Set.subset_univ s)

end Step


def Mark (X Y : Ribbon) (u : Set ℝ) : Prop :=
  ∀ x ∈ Y.leaves, x ∉ u → Twin X Y x

lemma Step.path_marks (h : Step k v X Y) (j : s ⊆ t) {u}
    (m : ∀ x ∈ Y.leaves, x ∈ t → x ∉ s → x ∈ u) :
    Mark (mix X Y s) (mix X Y t) u := by
  intro x i n
  by_cases b : x ∈ s
  · exact (right h.root b).trans (right h.root (j b)).symm
  refine (left _ _ b).trans (left _ _ ?_).symm
  exact fun a => n (m x ((h.to_end t).leaves i) a b)

lemma twin_ghost (w : Place ℚ) (j : x ∈ X.leaves → x ∈ s) : Twin (X.ghost w s) X x := by
  have e : X.patchWidth s x = X.width x :=
    if hx : x ∈ X.leaves then patchWidth_mem _ _ (j hx) else patchWidth_off _ _ hx
  refine ⟨rfl,by simp [base_reset,e],?_,rfl⟩
  simp
  intro h
  exact or_iff_not_imp_left.mpr (fun n => j (X.mem_leaves.mpr ⟨h,n⟩))

lemma Step.ghost (h : Step k v X Y) (m : Mark X Y s) (w) :
    Step k v (X.ghost w s) (Y.ghost w s) := by
  refine ⟨h.root,h.coeff,fun x => ?_⟩
  by_cases j : x ∈ Y.leaves → x ∈ s
  · exact (h.axis x).congr (twin_ghost w (fun i => j (h.leaves i))) (twin_ghost w j)
  obtain ⟨i,n⟩ := Classical.not_imp.mp j
  have g := m x i n
  refine (Axis.refl ..).congr ?_ (Twin.refl ..)
  refine ⟨h.root,?_,?_,g.wind⟩
  · simp only [Ribbon.ghost,base_keep,base_reset,
      patchWidth_leaf X s (g.leaf.mpr i) n,patchWidth_leaf Y s i n,g.spoke,g.base,g.width]
  · simp [g.face,h.root]

lemma sparse {I : Type} (X : I → Ribbon) (w : I → Place ℚ) (m : I → ℝ) :
    Sparse (fun i => (X i).ghost (w i) {m i}) :=
  (Log.BoundedCard.ofSingle m).mono (fun _ x h => by
    have := Finset.mem_coe.mp h
    simp at this
    exact this.2)

section
variable (Y : Ribbon)

abbrev length := Y.leaves.card + 1

def index (x : ℝ) : Fin (length Y) :=
  if i : x ∈ Y.leaves then src (Y.leaves.equivFin ⟨x,i⟩) else lastV

def name (j : Fin (length Y)) : ℝ :=
  if i : j.val < Y.leaves.card then Y.leaves.equivFin.symm ⟨j.val,i⟩ else 0

lemma decoded (i : x ∈ Y.leaves) : name Y (index Y x) = x := by simp [name,index,i]

def pages (k : Fin (length Y + 1)) : Set ℝ :=
  {x | (index Y x).val < k.val}

lemma pages_step (j) : pages Y (src j) ⊆ pages Y (tgt j) :=
  fun _ i => Nat.lt_succ_of_lt i

lemma blank : pages Y fstV = ∅ := by ext; simp [pages]

lemma done : pages Y lastV = Set.univ := Set.eq_univ_of_forall (fun _ => (index Y _).isLt)
end

lemma Step.marks (h : Step k v X Y) (j) :
    Mark (mix X Y (pages Y (src j))) (mix X Y (pages Y (tgt j))) {name Y j} := by
  refine h.path_marks (pages_step _ _) (fun x hx i n => ?_)
  have e : index Y x = j :=
    Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i) (not_lt.mp n))
  simp [← e,decoded Y hx]

end BSD.P4.Ribbon.Dial

end

/-!
# Band costs in restriction and reset

Arbitrary controlled arity. The long telescope reduces this to
the case of a bounded number of active spokes, thanks to ghosting
of everything unchanged at a single step.

No estimates yet needed on high sections of the stars treated
by this argument.
-/

public noncomputable section

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}
variable {X Y : I → Ribbon} {v w : I → Place ℚ}

lemma Ctrl.band_frame (hx : Ctrl C u X) (mw : Studio.Free u w) :
    ∃ F : ∀ i, (((X i).wide C).band (w i)).Frame, Wide.Band.Frame.Tame C.tame u F := by
  have k : Sparse (fun i => (X i).mirror (w i)) :=
    sparse_iff.mpr ⟨0,by simp⟩
  have e := funext (fun i => ((hx.valid i).mirror_eq (w i)).obj)
  exact show ∃ F : ∀ i, ((fun j => ((X j).wide C).band (w j)) i).Frame,
      Wide.Band.Frame.Tame C.tame u F from
    e ▸ ⟨_, (k.frame_tame (hx.mirror w)).band mw⟩

abbrev LocalTest (C : Context) (u : I → ℝ) (X Y : I → Ribbon) (w : I → Place ℚ) :=
  Wide.Band.MapTame C.tame u (fun i => (res C (X i) (Y i)).localMap (w i))

namespace Dial

variable {k : Kind}

/-- Local estimates in sparse cases (e.g., via windows and peel). -/
@[expose] def Audible (C : Context) (k : Kind) :=
  ∀ {I u} {X Y : I → Ribbon} {v w : I → Place ℚ},
    Ctrl C u X → Ctrl C u Y → Sparse X → Sparse Y →
    (∀ i, Step k (v i) (X i) (Y i)) → Studio.Free u w → LocalTest C u X Y w

lemma Step.link {X Y v} (h : Step k v X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y := by
  cases k
  · exact h.restrict.link hx hy
  exact h.reset.link hx hy


lemma marked (ok : Audible C k) (hx : Ctrl C u X) (hy : Ctrl C u Y) (mw : Studio.Free u w)
    (h : ∀ i, Step k (v i) (X i) (Y i))
    {m : I → ℝ} (g : ∀ i, Mark (X i) (Y i) {m i}) :
    LocalTest C u X Y w := by
  let hg i := (h i).ghost (g i) (w i)
  let sx := hx.ghost w (fun i => {m i})
  let sy := hy.ghost w (fun i => {m i})
  exact (ok sx sy (sparse ..) (sparse ..) hg mw).same
    (fun i => ((h i).link (hx.valid i) (hy.valid i)).ghost_same _ _ _
      ((hg i).link (sx.valid i) (sy.valid i)))


lemma cost (hx : Ctrl C u X) (hy : Ctrl C u Y) (w : I → Place ℚ)
    (h : ∀ i, Step k (v i) (X i) (Y i)) :
    ∃ M, Moderate u M ∧ ∀ i, ((res C (X i) (Y i)).localMap (w i)).Fits (.shift (M i)) := by
  cases k
  · exact ⟨_,Moderate.const _ 0, fun i => by
      rw [Wide.Toll.shift_zero]
      exact (h i).restrict.fits (hx.valid i) (hy.valid i) _⟩
  exact ⟨_, ((hx.resetCost hy (fun i => (h i).reset)).2.eval w).moderate,
    fun i => (h i).reset.fits (hx.valid i) (hy.valid i) _⟩

private lemma tag {n : ℕ} (Z : Fin (n+1) → Ribbon) (w : Place ℚ)
    (hz : ∀ j, (Z j).Valid C) (h : ∀ j, Link C (Z (src j)) (Z (tgt j))) :
    Link C (Z fstV) (Z lastV) ∧
    chain (X:=fun j => ((Z j).wide C).band w)
      (fun j => (res C (Z (src j)) (Z (tgt j))).localMap w) =
    (res C (Z fstV) (Z lastV)).localMap w := by
  induction n with
  | zero =>
    exact ⟨Link.refl (hz _), (congrArg (fun r => Wide.Hom.localMap r w) (res_self (hz fstV))).symm⟩
  | succ n ih =>
    obtain ⟨g,e⟩ := ih (Z ∘ tgt) (fun _ => hz _) (fun j => h (tgt j))
    exact ⟨(h _).trans g, (congrArg ((res C _ _).localMap w ≫ ·) e).trans
      ((h fstV).band_comp g w)⟩

private lemma walk (ok : Audible C k) (mw : Studio.Free u w)
    {n : I → ℕ} (hn : Poly u (fun i => (n i : ℝ))) (hp : ∀ i, 0 < n i)
    (Z : ∀ i, Fin (n i+1) → Ribbon)
    (hz : Ctrl C (fun ij : Σ i, Fin (n i+1) => u ij.1) (fun ij => Z ij.1 ij.2))
    (h : ∀ i j, Step k (v i) (Z i (src j)) (Z i (tgt j)))
    {m : ∀ i, Fin (n i) → ℝ}
    (g : ∀ i j, Mark (Z i (src j)) (Z i (tgt j)) {m i j}) :
    LocalTest C u (fun i => Z i fstV) (fun i => Z i lastV) w := by
  obtain ⟨_,a⟩ := (hz.comp (fun i => ⟨i,fstV⟩)).band_frame mw
  obtain ⟨_,b⟩ := (hz.comp (fun i => ⟨i,lastV⟩)).band_frame mw
  let J := Σ i, Fin (n i)
  let x := hz.comp (fun j : J => ⟨j.1,src j.2⟩)
  let y := hz.comp (fun j : J => ⟨j.1,tgt j.2⟩)
  obtain ⟨M,hm,fit⟩ := cost x y (w ∘ Sigma.fst) (fun j => h j.1 j.2)
  let val i j := hz.valid ⟨i,j⟩
  refine Wide.Band.MapTame.congr ?_
    (fun i => (tag (Z i) (w i) (val i)
      (fun j => (h i j).link (val _ _) (val _ _))).2)
  refine Wide.Band.MapTame.telescope
    (X:=fun i j => ((Z i j).wide C).band (w i))
    a b hn hp ?_ hm (fun i j => fit ⟨i,j⟩)
  exact marked ok x y (mw.comp Sigma.fst) (fun j => h j.1 j.2) (fun j => g j.1 j.2)

theorem Audible.level (ok : Audible C k) (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (h : ∀ i, Step k (v i) (X i) (Y i)) (mw : Studio.Free u w) :
    LocalTest C u X Y w := by
  let Z i j := mix (X i) (Y i) (pages (Y i) j)
  have e : X = fun i => Z i fstV := funext fun i => by simp only [Z,blank,empty]
  have d : Y = fun i => Z i lastV := funext fun i => by
    simp only [Z,done,univ (h i).root (h i).coeff]
  have len : Poly u (fun i => (length (Y i) : ℝ)) := by
    simpa [length] using hy.leaves_card.add (.const _ 1)
  rw [d,e]
  exact walk ok mw len (fun _ => Nat.succ_pos _) Z
    (ctrl (hx.comp Sigma.fst) (hy.comp Sigma.fst) (fun j => (h j.1).root) _)
    (fun i j => (h i).path (pages_step _ _)) (fun i j => (h i).marks j)

private lemma split_local
    (h : Locally (fun a => LocalTest C (u ∘ a) (X ∘ a) (Y ∘ a) (w ∘ a))) :
    LocalTest C u X Y w := by
  intro J z r e
  refine ⟨?_⟩
  intro k l k' l' mk ml mk' ml' hk hl
  exact TameSys.GoodMap.locally ((h.reindex r).mono (fun s hs =>
    (hs id (e.comp s)).app (mk.comp s) (ml.comp s)
      (mk'.comp s) (ml'.comp s) (fun i => hk (s i)) (fun i => hl (s i))))

lemma Audible.restrict (ok : Audible C .restriction)
    (hx : Ctrl C u X) (hy : Ctrl C u Y) (mw : Studio.Free u w)
    (h : ∀ i, Restrict (X i) (Y i)) :
    LocalTest C u X Y w := by
  refine split_local ((Locally.by_cases (fun i => (Y i).star.mask.Nonempty)).mono ?_)
  rintro _ _ r (g|g)
  · exact ok.level (hx.comp r) (hy.comp r)
      (v:=fun _ => .two) (fun i => Step.restriction (h _) (g i) _) (mw.comp r)
  · refine Wide.Band.MapTame.zero.congr (fun i => ?_)
    simp only [Function.comp_apply]
    rw [(isZero_of_dead (hy.valid _) (g i)).eq_of_tgt (res C _ _) 0, Wide.Hom.localMap_zero]

lemma Audible.reset (ok : Audible C .reset)
    (hx : Ctrl C u X) (hy : Ctrl C u Y) (mw : Studio.Free u w)
    (h : ∀ i, Reset (X i) (Y i) (v i)) :
    LocalTest C u X Y w :=
  ok.level hx hy (fun i => Step.of_reset (h i)) mw

end Dial
end BSD.P4.Ribbon

end

/-!
# From compact to sparse estimates by peeling

And from sparse to arbitrary estimates on bands only (for
restriction and reset), before general wide tameness.
-/

public section

namespace BSD.P4.Ribbon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon}

namespace Sparse

variable (kx : Sparse X) (ky : Sparse Y) (cx : Ctrl C u X) (cy : Ctrl C u Y)

include kx ky cx cy

lemma switch_tame (h : ∀ i, Switch (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) := by
  let s i := ((Y i).star.face : Set ℝ)
  have xs i : ((X i).star.face : Set ℝ) ⊆ s i := (h i).star.1
  have ys i : ((Y i).star.face : Set ℝ) ⊆ s i := .rfl
  let x := cx.crop s
  let y := cy.crop s
  let h' i := (h i).crop C (s i)
  refine More.Moves.map_tame
    (fun i => (h i).moves_crop (cx.valid i) (cy.valid i) (xs i) (ys i))
    (cx.good_specs_inc cy (fun i => (cx.valid i).more (xs i))
      (fun i => (cy.valid i).more (ys i)) _) (kx.frame_tame cx) (ky.frame_tame cy)
    ((Compact.of_crop ky.face xs).switch_tame (Compact.of_crop ky.face ys) x y h')
    (x.switchFee_tame y.toGeo (fun i => (h' i).star)) (fun i => (h' i).fits (x.valid i) (y.valid i))

lemma reset_tame {v : I → Place ℚ} (h : ∀ i, Reset (X i) (Y i) (v i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) := by
  let s i := ((Y i).star.face : Set ℝ)
  have xs i : ((X i).star.face : Set ℝ) ⊆ s i := by rw [(h i).star]
  have ys i : ((Y i).star.face : Set ℝ) ⊆ s i := .rfl
  let x := cx.crop s
  let y := cy.crop s
  let h' i := (h i).crop C (s i)
  refine More.Moves.map_tame
    (fun i => (h i).moves_crop (cx.valid i) (cy.valid i) (xs i) (ys i))
    (cx.good_specs_inc cy (fun i => (cx.valid i).more (xs i))
      (fun i => (cy.valid i).more (ys i)) _)
    (kx.frame_tame cx) (ky.frame_tame cy)
    ((Compact.of_crop ky.face xs).reset_tame (Compact.of_crop ky.face ys) x y h')
    (.shift (x.resetCost y h').2.smallPole)
    (fun i => (h' i).fits (x.valid i) (y.valid i))

end Sparse

theorem Dial.audible (C : Context) (k) : Audible C k := by
  intro I u X Y v w cx cy kx ky h mw
  cases k
  · exact (kx.switch_tame ky cx cy (fun i => (h i).restrict.switch)).localMap mw
  · exact (kx.reset_tame ky cx cy (fun i => (h i).reset)).localMap mw

end BSD.P4.Ribbon

end
end OAI.NumberTheory.BirchSwinnertonDyer
