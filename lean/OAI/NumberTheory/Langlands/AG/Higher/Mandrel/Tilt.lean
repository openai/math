module

public import OAI.NumberTheory.Langlands.AG.Higher.Mandrel

/-!
# Dimension conditions in the chart

Jigs means a dimension bound even on fibers over the free ray
variables in a lens. The pullthrough of any weft along x has
this property: with those free variables fixed, x is a rescaling
of v, possibly collapsing onto a face via zero factors. Rescale
nonzero factors and reduce to a vertex-merging map.

Guard a singular simplex against rays turning off on subsimplices
unexpectedly creating support: require either some ray is identically
zero or the support where any ray is zero has a strict dimension
bound. Generic fillings preserve this. For the interior, the absolute
strict bound on a chart when no ray is pinned to zero follows directly
from jigs. On facets, even if a ray had turned off there, just use the
ordinary dimension bound (one degree lower than in the interior).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open _root_.Topology simplex
open scoped RatTopology
variable {k : Type} [Field k] {t : ℕ} {F : Set (Chord (Fin (t+1)))} {b : Band F}
variable {X : Space k} {i : ℤ}

namespace Mandrel

open Langlands

def Bad (k : Type) [Field k] (b : Band F) : Set (Mandrel k b).BasePts :=
  {q | ∃ j, y.app q j = 0}

def hull (b : Band F) (s : Set (pad X (t+1)).BasePts) : Set (X ×ₛ Mandrel k b).BasePts :=
  (post X x).app ⁻¹' s

namespace Lens

variable (c : Lens b)

/-- Move marked vertices to the pivot. -/
private def merge (M : Fin t → k) : Fin (t+1) → Fin (t+1) := by
  classical
  exact c.i.insertNth c.i (fun j => if M j = 0 then c.i else c.i.succAbove j)

open Classical in
private lemma merge_app (M : Fin t → k) (z : (simplex k (t+1)).BasePts)
    (j : Fin t) :
    ((arrow (c.merge M)).app z).val (c.i.succAbove j) =
      (if M j = 0 then 0 else z.val (c.i.succAbove j)) := by
  rw [arrow_coord, Fin.sum_univ_succAbove _ c.i]
  rw [Finset.sum_eq_single j]
  · by_cases h : M j = 0 <;> simp [merge,h]
  · intro a _ ne; by_cases h : M a = 0 <;> simp [merge,h,ne]
  · simp

open Classical

set_option backward.isDefEq.respectTransparency.types false in
private def treat (M : Fin t → k) : seat k c ⟶ plane k (Fin t) where
  app {A} p j := p (.inr j) * algebraMap k A (if M j = 0 then 1 else M j)
  naturality f p := funext fun j => by simp

private def skew (M : Fin t → k) :=
  c.treat M ≫ inv (drop c.i)

private lemma skew_app (M : Fin t → k) (p : (seat k c).BasePts) (j) :
    ((c.skew M).app p).val (c.i.succAbove j) =
      p (.inr j) * (if M j = 0 then 1 else M j) :=
  congrArg (fun f => f.app p j)
    (show c.skew M ≫ drop c.i = c.treat M by simp [skew])

def spool (X : Space k) := (prod.snd : X ×ₛ seat k c ⟶ _) ≫ c.freeMap

private lemma twist (a : (plane k c.free).BasePts) :
    ∃ (M : Fin t → k), ∀ p : (seat k c).BasePts, c.freeMap.app p = a →
      (x.app (c.seatMap.app p)) = (arrow (c.merge M)).app ((c.skew M).app p) := by
  let M (j : Fin t) : k := glaze b (c.scale.app a) (note (c.i.succAbove j))
  refine ⟨M, fun p hp => drop_inj c.i (funext fun j => ?_)⟩
  rw [drop_app,drop_app,merge_app,skew_app,base_out,hp]
  change _ * M j = _
  by_cases h : M j = 0 <;> simp [h]

lemma seat_ext {p q : (seat k c).BasePts} (h : c.freeMap.app p = c.freeMap.app q)
    (e : ∀ j, p (.inr j) = q (.inr j)) : p=q :=
  funext fun a => by cases a; exact congrFun h _; exact e _

private lemma twist_inj (M : Fin t → k) {p q : (seat k c).BasePts}
    (h : c.freeMap.app p = c.freeMap.app q)
    (e : (c.skew M).app p = (c.skew M).app q) : p=q := by
  refine seat_ext _ h fun j => ?_
  have a : (if M j = 0 then 1 else M j) ≠ 0 := by split; simp; assumption
  change (p (.inr j) : k) = q (.inr j)
  exact mul_right_cancel₀ a ((c.skew_app M p j).symm.trans
    ((congrArg (fun z => z.val (c.i.succAbove j)) e).trans (c.skew_app M q j)))

/-- Good dimension in this chart even keeping free scalars fixed. -/
def Jigs (s : Set (X ×ₛ Mandrel k b).BasePts) (i : ℤ) : Prop :=
  ∀ a : (plane k c.free).BasePts,
    Thin ((post X c.seatMap).app ⁻¹' s ∩ (c.spool X).app ⁻¹' {a}) (i+t)

end Lens

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X]

lemma bad_closed : IsClosed (Bad k b) := by
  simp only [Bad,Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun j => ?_
  convert k_eql ((y (b:=b)) ≫ plane.eval j)
    (baseConst _ (show (axis k).BasePts from (0:k))) using 1
  ext; simp; rfl

namespace Lens

variable (c : Lens b)

lemma hull_jigs {s} (cs : IsConstructible s) (h : Weft i s) : c.Jigs (X:=X) (hull b s) i := by
  intro a
  obtain ⟨M,e⟩ := c.twist a
  rw [Thin, hull, ← wt_inj (post X (c.skew M))
    ((c_pre _ (c_pre _ cs)).inter (c_pre _ isClosed_singleton.cstr))]
  · refine ((h.any (c.merge M)).mono (by omega)).sub ?_
    rintro _ ⟨⟨u,p⟩,⟨q,hp⟩,rfl⟩
    change (u,(arrow (c.merge M)).app ((c.skew M).app p)) ∈ s
    rw [← e p hp]
    exact q
  · rintro ⟨_,p⟩ ⟨-,hp⟩ ⟨_,q⟩ ⟨-,hq⟩ t
    obtain ⟨v,w⟩ := Prod.mk.inj t
    exact Prod.ext v (twist_inj c M ((show c.freeMap.app p = a from hp).trans
      (show c.freeMap.app q = a from hq).symm) w)

variable {c} {s : Set (X ×ₛ Mandrel k b).BasePts}

lemma Jigs.total (cs : IsConstructible s) (h : c.Jigs s i) :
    Thin ((post X c.seatMap).app ⁻¹' s) (i+Nat.card c.index) :=
  thin_fiber (c.spool X) (c_pre _ cs)
    ((wt_mono (Set.subset_univ _)).trans (plane_body k c.free).eq.le)
    (fun _ _ => h _)
    (by rw [index,Nat.card_sum,Nat.card_fin]; omega)

lemma Jigs.strict (cs : IsConstructible s) (h : c.Jigs s i) (e : c.Z = ∅) :
    Thin ((post X c.seatMap).app ⁻¹' (s ∩ prod.snd.app ⁻¹' Bad k b))
      (i-1+Nat.card c.index) := by
  let B := {a : (plane k c.free).BasePts | ∃ j, c.scale.app a j = 0}
  have bc : IsClosed B := by
    simp only [B, Set.ofPred_exists]
    refine isClosed_iUnion_of_finite fun j => ?_
    convert k_eql (c.scale ≫ plane.eval j)
      (baseConst _ (show (axis k).BasePts from (0:k))) using 1
    ext; simp; rfl
  have bh : Thin B ((Nat.card c.free : ℤ)-1) := by
    apply (plane_body k c.free).goner (Set.subset_univ _)
    rw [bc.closure_eq]
    intro g
    let a : (plane k c.free).BasePts := fun _ => 1
    obtain ⟨j,t⟩ := g (Set.mem_univ a)
    apply one_ne_zero (α:=k)
    by_cases w : j ∈ c.S
    · exact (c.scale_free a ⟨j,w,by rw [e]; simp⟩).symm.trans t
    · exact (c.scale_idle a w).symm.trans t
  refine thin_fiber (c.spool X) (c_pre _ (cs.inter (c_pre _ bad_closed.cstr)))
    (bh.sub ?_) (fun _ _ => (h _).sub (fun _ g => ⟨g.1.1,g.2⟩))
    (by rw [index,Nat.card_sum,Nat.card_fin]; omega)
  rintro _ ⟨_,⟨-,bad⟩,rfl⟩
  exact bad

end Lens

/-- Guard on a simplex. Recur on facets to keep it face-stable. -/
def guard (s : Set (X ×ₛ Mandrel k b).BasePts) (i : ℤ) : Listello (Mandrel k b)
  | 0 => Set.univ
  | n+1 => {q |
      ((muted q).Nonempty ∨
        Thin ((post X q).app ⁻¹' (s ∩ prod.snd.app ⁻¹' Bad k b)) (i+n-1)) ∧
      ∀ j, facet j ≫ q ∈ guard s i n}

def guarded (s : Set (X ×ₛ Mandrel k b).BasePts) (i : ℤ) :=
  warp i s ⊓ guard s i

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] in
lemma guard_succ (s : Set (X ×ₛ Mandrel k b).BasePts) (i : ℤ) {n}
    (q : Sig (Mandrel k b) (n+1)) :
    q ∈ guard s i (n+1) ↔
      ((muted q).Nonempty ∨
        Thin ((post X q).app ⁻¹' (s ∩ prod.snd.app ⁻¹' Bad k b)) (i+n-1)) ∧
      ∀ j, facet j ≫ q ∈ guard s i n := by rw [guard]; rfl

lemma guarded_light {c : Lens b} {s} (cs : IsConstructible s) (h : c.Jigs (X:=X) s i) :
    Light (guarded s i) c.seatMap c.index := by
  have l := warp_light s c.seatMap (c_pre _ cs) (h.total cs)
  refine ⟨fun _ q hq j => ⟨l.stable hq.1 j,((guard_succ _ _ q).mp hq.2).2 j⟩,?_⟩
  intro n f σ hf
  have e := l.move σ (fun j => (hf j).1)
  have edge (a) (j) : facet j ≫ σ.fill a ≫ c.seatMap ∈ guard s i n := by
    rw [← Category.assoc,σ.fill_edge]
    exact (hf j).2
  obtain t|⟨j,hj⟩ := c.Z.eq_empty_or_nonempty
  · have d := σ.moves (c_pre _ (cs.inter (c_pre _ bad_closed.cstr)))
      (h.strict cs t) (fun j => by
        have u : Weft i ((post X (f j ≫ c.seatMap)).app ⁻¹' s) := (hf j).1
        exact (u.thin.mono (by omega)).sub (fun _ hx => hx.1))
    exact (e.and d).mono fun a ha => ⟨ha.1,(guard_succ ..).mpr
      ⟨.inr (ha.2.mono (by omega)),edge a⟩⟩
  · exact e.mono fun a ha => ⟨ha,(guard_succ ..).mpr
      ⟨.inl ⟨j,(c.tuned.pre _).muted hj⟩,edge a⟩⟩
