module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Free
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# A graph-cover criterion for free fundamental group

We embed π₁ as a retract of a free group of finite rank using
transition loops of an open cover with no triple intersections.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph
open Common TruncPath Set Path.Homotopic.Quotient


namespace GraphCover

open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {D : Type}

section Cocycle

variable {U : D → Set X}

structure Cocycle (U : D → Set X) (G : Type) [Group G] where
  make ::
  o : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  c : D → D → X → G
  comp : ∀ {i j k x}, x ∈ U i → x ∈ U j → x ∈ U k →
    c i j x * c j k x = c i k x
  locally : ∀ {i j x}, x ∈ U i → x ∈ U j →
    ∀ᶠ y in nhds x, c i j y = c i j x

theorem arc_induction (o : ∀ i, IsOpen (U i))
    (cover : ∀ x, ∃ i, x ∈ U i)
    {P : ∀ x y : X, Arc x y → Prop}
    (piece : ∀ i {x y} (p : Path x y), range p ⊆ U i → P _ _ (mk p))
    (comp : ∀ {x y z} (p : Arc x y) (q : Arc y z),
      P _ _ p → P _ _ q → P _ _ (p.trans q))
    {x y} (p : Arc x y) : P _ _ p := by
  induction p using Path.Homotopic.Quotient.ind with
  | _ p =>
    obtain ⟨t,t0,tm,⟨n,tn⟩,r⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i ↦ (o i).preimage p.continuous)
      (fun z _ ↦ mem_iUnion.mpr (cover (p z)))
    have go (m) : P _ _ (mk (p.subpath 0 (t m))) := by
      induction m with
      | zero =>
        rw [t0,p.subpath_self]
        obtain ⟨i,h⟩ := cover (p 0)
        exact piece i _ (range_subset_iff.mpr fun _ ↦ h)
      | succ m ih =>
        obtain ⟨i,hi⟩ := r m
        have h₁ := piece i (p.subpath (t m) (t (m+1)))
          (by rw [Path.range_subpath_of_le _ _ _ (tm m.le_succ)]; exact image_subset_iff.mpr hi)
        have e : _ = mk (p.subpath 0 (t (m+1))) :=
          Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p 0 (t m) _⟩
        rw [← e,mk_trans]
        exact comp _ _ ih h₁
    have hh := go n
    rw [tn n le_rfl,p.subpath_zero_one] at hh
    suffices ∀ u v (hx : u = x) (hy : v = y),
        P _ _ (mk (p.cast hx hy)) → P _ _ (mk p) from this _ _ _ _ hh
    rintro _ _ rfl rfl
    exact id

namespace Cocycle
variable {G : Type} [Group G] (C : Cocycle U G)
  {i j k : D} {x y z : X}

def idx (x) := (C.cover x).choose

theorem mem (x) : x ∈ U (C.idx x) := (C.cover x).choose_spec

theorem self (hx : x ∈ U i) : C.c i i x = 1 := by simpa using C.comp hx hx hx

variable [TopologicalSpace G] [DiscreteTopology G]

def bundle : FiberBundleCore D X G where
  baseSet := U
  isOpen_baseSet := C.o
  indexAt := C.idx
  mem_baseSet_at := C.mem
  coordChange i j x g := g * C.c i j x
  coordChange_self _ _ hx _ := by rw [C.self hx,mul_one]
  continuousOn_coordChange i j p hp := by
    have hc : ContinuousAt (fun q : X × G ↦ C.c i j q.1) p :=
      continuousAt_const.congr (continuous_fst.continuousAt.eventually
        (C.locally hp.1.1 hp.1.2) |>.mono fun _ h ↦ h.symm)
    exact (continuous_snd.continuousAt.mul hc).continuousWithinAt
  coordChange_comp _ _ _ _ hx _ := by rw [mul_assoc,C.comp hx.1.1 hx.1.2 hx.2]

theorem cov : IsCoveringMap C.bundle.proj := FiberBundle.isCoveringMap

def atX (x) (g : G) : C.bundle.proj ⁻¹' {x} := ⟨⟨x,g⟩,rfl⟩

def t (p : Arc x y) (g : G) : G := ((C.cov.monodromy p (C.atX x g)).val.2 : G)

theorem t_trans (p : Arc x y) (q : Arc y z) (g : G) :
    C.t (p.trans q) g = C.t q (C.t p g) := by
  unfold t
  rw [C.cov.monodromy_trans_apply]
  have e {u} (a : C.bundle.proj ⁻¹' {u}) : C.atX u a.val.2 = a := by
    rcases a with ⟨⟨v,h⟩,hv⟩
    change v = u at hv
    subst u; rfl
  rw [e]

theorem piece (p : Path x y) (hp : range p ⊆ U i) (g : G) :
    C.t (mk p) g = g * C.c (C.idx x) i x * C.c i (C.idx y) y := by
  let a := g * C.c (C.idx x) i x
  let l := fun t ↦ (C.bundle.localTriv i).toOpenPartialHomeomorph.symm (p t,a)
  have ll : l = C.cov.liftPath p (C.atX x g).val p.source := by
    rw [C.cov.eq_liftPath_iff]
    refine ⟨(C.bundle.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (p.continuous.prodMk continuous_const)
      (fun t ↦ (C.bundle.mem_localTriv_target ..).mpr (hp ⟨t,rfl⟩)),
      rfl,?_⟩
    dsimp only [l]
    rw [p.source]
    change (C.atX x (a * C.c i (C.idx x) x)).val = _
    dsimp only [a]
    rw [mul_assoc,C.comp (C.mem _) (hp ⟨_,p.source⟩) (C.mem _),C.self (C.mem _),mul_one]

  change (C.cov.liftPath p (C.atX x g).val p.source 1).2 = _
  rw [← ll]
  dsimp only [l]
  rw [p.target]
  rfl

theorem translate (p : Arc x y) : ∀ g, C.t p g = g * C.t p 1 := by
  induction p using arc_induction C.o C.cover with
  | piece i p hp => intro g; rw [C.piece p hp,C.piece p hp,one_mul,mul_assoc]
  | comp p q hp hq =>
    intro g; rw [C.t_trans,C.t_trans,hq,hp g,hq (C.t p 1),mul_assoc]

theorem t_one (p : Arc x y) (q : Arc y z) :
    C.t (p.trans q) 1 = C.t p 1 * C.t q 1 := by
  rw [C.t_trans,C.translate q]

def rep (a : X) : Loop a →* G where
  toFun l := C.t (Loop.arc l) 1
  map_one' := by rw [Loop.arc_one,t,C.cov.monodromy_refl]; rfl
  map_mul' _ _ := C.t_one _ _

end Cocycle
end Cocycle

/-- Any cocycle of finite range on a cover of multiplicity ≤ 2
lifts to one valued in a free group of finite rank. -/
theorem cocycle_lift {G : Type} [Group G] {U : D → Set X}
    [Finite D] [LinearOrder D] (C : Cocycle U G)
    (fin : ∀ i j, (C.c i j '' (U i ∩ U j)).Finite)
    (low : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → i = j ∨ j = k ∨ i = k) :
    ∃ (S : Type) (_ : Finite S) (B : Cocycle U (FreeGroup S)) (f : FreeGroup S →* G),
      ∀ i j x, x ∈ U i → x ∈ U j → f (B.c i j x) = C.c i j x := by
  classical
  let S := ⋃ i, ⋃ j, C.c i j '' (U i ∩ U j)
  have hS : S.Finite := finite_iUnion fun i ↦ finite_iUnion (fin i)
  let f := FreeGroup.lift (Subtype.val : S → G)
  let l (x : G) : FreeGroup S := if h : x ∈ S then .of ⟨x,h⟩ else 1
  have hl {i j x} (hi : x ∈ U i) (hj : x ∈ U j) : f (l (C.c i j x)) = C.c i j x := by
    have : C.c i j x ∈ S := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,x,⟨hi,hj⟩,rfl⟩⟩
    simp [l,this,f]
  let c i j x := if i < j then l (C.c i j x) else if j < i then (l (C.c j i x))⁻¹ else 1
  have comp {i j k x} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      c i j x * c j k x = c i k x := by
    rcases low i j k ⟨x,⟨hi,hj⟩,hk⟩ with rfl|rfl|rfl
    · simp [c]
    · simp [c]
    · rcases lt_trichotomy i j with h|rfl|h
      · simp [c,h,not_lt.mpr h.le]
      · simp [c]
      · simp [c,h,not_lt.mpr h.le]
  refine ⟨S,hS,⟨C.o,C.cover,c,@comp,?_⟩,f,?_⟩
  · intro i j x hi hj
    filter_upwards [C.locally hi hj,C.locally hj hi] with _ h k
    simp only [c,h,k]
  intro i j x hi hj
  change f (c i j x) = _
  rcases lt_trichotomy i j with h|rfl|h
  · simp [c,h,hl hi hj]
  · simp [c,C.self hi]
  · simpa [c,h,not_lt.mpr h.le,hl hj hi] using
      inv_eq_of_mul_eq_one_right ((C.comp hj hi hj).trans (C.self hj))

theorem finite_of_epi {S T : Type} [Finite S]
    (g : FreeGroup S →* FreeGroup T) (hg : Function.Surjective g) : Finite T := by
  classical
  obtain ⟨a,b,h⟩ := exists_pair_ne (Equiv.Perm Bool)
  let c (i j : T) := if i = j then a else b
  apply Finite.of_injective
    (fun i ↦ FreeGroup.lift.symm ((FreeGroup.lift (c i)).comp g))
  intro i j e
  have e' := FreeGroup.lift.injective
    ((MonoidHom.cancel_right hg).mp (FreeGroup.lift.symm.injective e))
  by_contra ne
  exact h (by simpa [c,Ne.symm ne] using congrFun e' i)

/-- A retract of a free group of finite rank. -/
theorem retract {S G : Type} [Finite S] [Group G]
    (p : G →* FreeGroup S) (f : FreeGroup S →* G) (a : G)
    (e : ∀ g, f (p g) = MulAut.conj a g) :
    ∃ n, Nonempty (FreeGroup (Fin n) ≃* G) := by
  have hp : Function.Injective p :=
    fun _ _ h ↦ (MulAut.conj a).injective (by rw [← e,← e,h])
  have hf : Function.Surjective f := by
    rintro y
    obtain ⟨g,rfl⟩ := (MulAut.conj a).surjective y
    exact ⟨_,e g⟩
  let d := (MonoidHom.ofInjective hp).trans (IsFreeGroup.mulEquiv p.range).symm
  have := finite_of_epi (d.toMonoidHom.comp f) (d.surjective.comp hf)
  obtain ⟨n,⟨l⟩⟩ := Finite.exists_equiv_fin (IsFreeGroup.Generators p.range)
  exact ⟨n,⟨(FreeGroup.freeGroupCongr l.symm).trans d.symm⟩⟩

/-- The set deforms in itself to a finite subset (not requiring
relative deformation). -/
@[expose] public def Deforms (U : Set X) :=
  ∃ (g : C(U,X))
    (H : ContinuousMap.Homotopy (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)) g),
    (range g).Finite ∧ ∀ t, H t ∈ U

variable [T2Space X]

theorem Deforms.piece {U} (h : Deforms U) (o : IsOpen U)
    {S : Type} (f : X → S) (respect : ∀ x y, JoinedIn U x y → f x = f y) :
    (f '' U).Finite ∧ ∀ x ∈ U, ∀ᶠ y in nhds x, f y = f x := by
  obtain ⟨g,H,fin,m⟩ := h
  have eq (x : U) : f x = f (g x) := respect _ _ ⟨H.evalAt x, fun _ ↦ m _⟩
  refine ⟨(fin.image f).subset (image_subset_iff.mpr ?_), fun x hx ↦ ?_⟩
  · exact fun x hx ↦ ⟨_,⟨_,rfl⟩,(eq ⟨x,hx⟩).symm⟩
  let a : U := ⟨x,hx⟩
  change ∀ᶠ y in nhds (a:X), f y = f a
  rw [← o.isOpenEmbedding_subtypeVal.map_nhds_eq,Filter.eventually_map]
  have op := (fin.sdiff (t:={g a})).isClosed.isOpen_compl
  filter_upwards [(op.preimage g.continuous).mem_nhds
    (show a ∈ _ from fun bad ↦ bad.2 rfl)] with b hb
  have e : g b = g a := by_contra fun n ↦ hb ⟨⟨b,rfl⟩,n⟩
  rw [eq,eq a,e]

variable [PathConnectedSpace X]

omit [T2Space X] [PathConnectedSpace X] in
theorem finish_const {a x y : X} (s : ∀ x, Arc a x) (p : Path x y)
    (hp : ∀ t, p t = x) :
    (s x).trans (mk p) = s y := by
  have : y = x := p.target.symm.trans (hp 1)
  subst y
  rw [show p = .refl x by ext; exact hp _]
  simp

theorem Deforms.sect {U} (h : Deforms U) (a : X) :
    ∃ s : ∀ x, Arc a x, ∀ x y (p : Path x y), range p ⊆ U →
      (s x).trans (mk p) = s y := by
  classical
  obtain ⟨g,H,fin,-⟩ := h
  let d x := mk (PathConnectedSpace.somePath a x)
  let r (x : U) : Arc a x.val := (d (g x)).trans (mk (H.evalAt x)).symm
  have hr (x) : (r x).trans (mk (H.evalAt x)) = d (g x) := by
    simp [r,trans_assoc]
  refine ⟨fun x ↦ if hx : x ∈ U then r ⟨x,hx⟩ else d x,?_⟩
  intro x y p hp
  let u : U := ⟨x,hp ⟨_,p.source⟩⟩
  let v : U := ⟨y,hp ⟨_,p.target⟩⟩
  dsimp only
  rw [_root_.dite_eq_left u.prop,_root_.dite_eq_left v.prop]
  let q : Path u v := {
    toFun := fun t ↦ ⟨p t,hp ⟨_,rfl⟩⟩
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target
    continuous_toFun := by fun_prop
  }
  let b := q.map g.continuous
  have nat : (mk p).trans (mk (H.evalAt v)) = (mk (H.evalAt u)).trans (mk b) :=
    Path.Homotopic.Quotient.eq.mpr (.map_trans_evalAt H q)
  have e : ((r u).trans (mk p)).trans (mk (H.evalAt v)) = d (g v) := by
    rw [trans_assoc,nat,← trans_assoc,hr]
    apply finish_const
    have : Finite (range g) := fin
    let l : I → range g := fun t ↦ ⟨b t,q t,rfl⟩
    have hl : Continuous l := b.continuous.subtype_mk _
    intro t
    exact (congrArg Subtype.val
      ((isPreconnected_range hl).subsingleton ⟨t,rfl⟩ ⟨0,rfl⟩)).trans b.source
  change (r u).trans (mk p) = r v
  simpa [trans_assoc] using congrArg (·.trans (mk (H.evalAt v)).symm) (e.trans (hr v).symm)

/-- Graph-cover criterion. -/
public theorem free (U : D → Set X) [Finite D] [LinearOrder D]
    (o : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (low : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → i = j ∨ j = k ∨ i = k)
    (deform : ∀ i j, Deforms (U i ∩ U j)) (a : X) :
    ∃ n, Nonempty (FreeGroup (Fin n) ≃* Loop a) := by
  choose s hs using fun i ↦
    Deforms.sect (U:=U i) (by simpa using deform i i) a
  let c i j x := Loop.arc.symm ((s i x).trans (s j x).symm)
  have respect (i j) (x y) (h : JoinedIn (U i ∩ U j) x y) :
      c i j x = c i j y := by
    obtain ⟨p,hp⟩ := h
    dsimp only [c]
    rw [← hs i _ _ p (range_subset_iff.mpr fun t ↦ (hp t).1),
      ← hs j _ _ p (range_subset_iff.mpr fun t ↦ (hp t).2)]
    have e := congrArg ((s j x).symm.trans ·) (trans_symm ((s j x).trans (mk p)))
    simp only [trans_assoc] at e
    simp at e
    simp [trans_assoc,e]
  have piece i j := (deform i j).piece ((o i).inter (o j)) _ (respect i j)
  let C : Cocycle U (Loop a) := {
    o := o
    cover := cover
    c := c
    comp := by intros; apply Loop.arc.injective; simp [c,trans_assoc]
    locally := fun hi hj ↦ (piece _ _).2 _ ⟨hi,hj⟩
  }
  obtain ⟨S,_,B,f,hf⟩ := cocycle_lift C (fun _ _ ↦ (piece _ _).1) low
  let : TopologicalSpace (FreeGroup S) := ⊥
  let : DiscreteTopology (FreeGroup S) := ⟨rfl⟩
  have eq {x y} (p : Arc x y) :
      Loop.arc (f (B.t p 1)) =
        ((s (B.idx x) x).trans p).trans (s (B.idx y) y).symm := by
    induction p using arc_induction o cover with
    | piece i p hp =>
      rw [B.piece p hp,one_mul,map_mul,hf _ _ _ (B.mem _) (hp ⟨_,p.source⟩),
        hf _ _ _ (hp ⟨_,p.target⟩) (B.mem _)]
      simp [C,c,← hs i _ _ p hp,trans_assoc]
    | comp p q hp hq =>
      rw [B.t_one,map_mul,Loop.arc_mul,hp,hq]
      simp [trans_assoc]
  let r := Loop.arc.symm (s (B.idx a) a)
  refine retract (B.rep a) f r (fun g ↦ Loop.arc.injective ?_)
  simpa [Cocycle.rep,r] using eq (Loop.arc g)

omit [T2Space X] [PathConnectedSpace X] in
/-- A strip cover criterion: finite open cover in two colors, each color
pairwise disjoint, all double intersections deform to a finite subset. -/
@[expose] public def HasStrips (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (D : Type) (_ : Finite D) (_ : LinearOrder D) (U : D → Set X) (col : D → Bool),
    (∀ i, IsOpen (U i)) ∧
    (∀ x, ∃ i, x ∈ U i) ∧
    (∀ ⦃x i j⦄, x ∈ U i → x ∈ U j → col i = col j → i = j) ∧
    (∀ i j, Deforms (U i ∩ U j))

public theorem HasStrips.free (h : HasStrips X) (a : X) :
    ∃ n, Nonempty (FreeGroup (Fin n) ≃* Loop a) := by
  obtain ⟨D,_,_,U,col,o,c,e,d⟩ := h
  refine GraphCover.free U o c ?_ d a
  rintro i j k ⟨x,⟨hi,hj⟩,hk⟩
  refine Or.imp (e hi hj) (Or.imp (e hj hk) (e hi hk)) ?_
  cases col i <;> cases col j <;> cases col k <;> decide

end GraphCover

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph
