module

public import OAI.NumberTheory.Langlands.AG.SupOp
public import OAI.NumberTheory.Langlands.AG.Excision
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.Op.RightFactor
public import OAI.NumberTheory.Langlands.AG.LanternCriterion
public import OAI.NumberTheory.Langlands.AG.Bright
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.ChargeWork

/-!
# A cycle comparison on smaller supports

Situation:

* Span X ← D → Y via q and p.
* For s closed in X, take D(s) = D over s.
  Known comparison CH(s) ↔ ops on D(s) → Y (`Mirror`).
* Piece: Z in D over A in X, with enveloping factorization Z → E → Y.

`compare`: the comparison transports on s inside A to ops on E with the
corresponding support (`frame`), via a comparison through Z(s):

* Z(s) → D(s) is a BEquiv, so op post is bijective (`back`).
* Z(s) → E carries the desired support, and we have pick for the envelope
  (so ops on Z(s) → Y correspond to ops on E with support: `forward`).

`beam`: if on each smaller support we have a WK whose charge has essential
support even on forgetting equivariance, essential spanning gives WK
representatives on Z's marking support for arbitrary EO, provided EO
there are determined by ordinary op.
-/

@[expose] public section
noncomputable section

/-! ## Transport an operational comparison to smaller supports -/

namespace OAI.NumberTheory.Langlands.AG.Slide

open Set _root_.CategoryTheory AG Space

open locus

variable {k : Type} [Field k] {X D Y Z E : Space k}
  [ChowBM k]
  {s t A : Set X.Pt}

abbrev fiber (q : D ⟶ X) (s : Set X.Pt) := pb.fst q (incl s)

abbrev insert (q : D ⟶ X) (h : s ⊆ t) : pb q (incl s) ⟶ pb q (incl t) :=
  pb.lift (fiber q s) (pb.snd .. ≫ sub h) (pb.condition ..)

def Mirror [Biv (Space k)] (q : D ⟶ X) (p : D ⟶ Y) : Prop :=
  ∃ c : ∀ t, CH (locus t) →ₗ[ℚ] Op (fiber q t ≫ p),
    (∀ t, IsClosed t → Function.Bijective (c t)) ∧
    ∀ {s t}, IsClosed s → IsClosed t → ∀ (h : s ⊆ t) x,
      c t (push (sub h) x) = (c s x).post (insert q h) rfl

/-- A subbranch over a portion of X. -/
structure Piece (A : Set X.Pt) (q : D ⟶ X) (p : D ⟶ Y)
    (i : Z ⟶ D) (m : Z ⟶ E) (g : E ⟶ Y) : Prop where
  closed : ClosedImm i
  saturated : range (ptMap i) = ptMap q ⁻¹' A
  env : IsEnvelope (i ≫ p) m g
  proper : BProper p

def frame (q : D ⟶ X) (i : Z ⟶ D) (m : Z ⟶ E) (s : Set X.Pt) : Set E.Pt :=
  ptMap m '' ((ptMap (i ≫ q)) ⁻¹' s)

omit [ChowBM k] in
lemma frame_mono (q : D ⟶ X) (i : Z ⟶ D) (m : Z ⟶ E) :
    Monotone (frame q i m) := fun _ _ h => image_mono (preimage_mono h)

variable {q : D ⟶ X} {p : D ⟶ Y} {i : Z ⟶ D} {m : Z ⟶ E} {g : E ⟶ Y}

namespace Piece

lemma top (b : Piece A q p i m g) :
    frame q i m A = range (ptMap m) := by
  refine Subset.antisymm (image_subset_range ..) ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨z,by simpa [ptMap_comp] using b.saturated.subset (mem_range_self z), rfl⟩

lemma reflect (b : Piece A q p i m g) (surj : Function.Surjective (ptMap q))
    (hs : s ⊆ A) (h : frame q i m s ⊆ frame q i m t) : s ⊆ t := by
  intro x hx
  obtain ⟨d,rfl⟩ := surj x
  obtain ⟨z,rfl⟩ := b.saturated.symm.subset (show d ∈ _ from hs hx)
  obtain ⟨z', hz',eq⟩ := h (show ptMap m z ∈ _ from ⟨z,by simpa [ptMap_comp], rfl⟩)
  obtain rfl := b.env.closedImm.pt.injective eq
  simpa [ptMap_comp] using hz'

lemma frame_closed (b : Piece A q p i m g) (cl : IsClosed s) :
    IsClosed (frame q i m s) :=
  b.env.closedImm.pt.isClosedMap _ (cl.preimage (continuous_ptMap _))

end Piece

abbrev lift (q : D ⟶ X) (i : Z ⟶ D) (s : Set X.Pt) :
    pb (i ≫ q) (incl s) ⟶ pb q (incl s) :=
  pb.lift (fiber _ _ ≫ i) (pb.snd ..) (pb.condition ..)

variable [BMLaws (Space k)] [CarrierAPI k]

namespace Piece

lemma carries (b : Piece A q p i m g) (cl : IsClosed s) :
    Carries (fiber (i ≫ q) s ≫ m) (frame q i m s) := by
  have c := (Carries.of_closed cl).base (pb.isPullback (i ≫ q) (incl s)).flip
  have eq : ptMap m ⁻¹' (frame q i m s) = _ :=
    preimage_image_eq _ b.env.closedImm.pt.injective
  have a := b.env.closedImm.carries.comp (b.frame_closed cl)
    (g := fiber (i ≫ q) s) (by rw [eq]; exact c)
  unfold frame at a
  rwa [inter_eq_self_of_subset_right (image_subset_range ..)] at a

lemma lift_equiv (b : Piece A q p i m g) (sub : s ⊆ A) :
    BEquiv (lift q i s) := by
  have sq : IsPullback (fiber (i ≫ q) s) (lift q i s) i (fiber q s) :=
    .of_bot (by exact pb.isPullback ..) rfl (pb.isPullback ..)
  have c := b.closed.carries.base sq
  have all : ptMap (fiber q s) ⁻¹' range (ptMap i) = univ := by
    rw [b.saturated]
    exact eq_univ_of_forall fun x =>
      sub (show ptMap q (ptMap (pb.fst q (incl s)) x) ∈ s by
        rw [← ptMap_comp, pb.condition, ptMap_comp]
        exact locus.mem _)
  rw [all] at c
  exact c.bequiv.comp (.iso (incl univ))

variable [CycleAPI k] (b : Piece A q p i m g)
include b

omit [CarrierAPI k] in
lemma rep (cl : IsClosed s) : BRep (fiber q s ≫ p) :=
  (((locus.proper cl).base (pb.isPullback ..).flip).comp b.proper).rep

omit b [CarrierAPI k] in
lemma transition (q : D ⟶ X) (cl : IsClosed s) (h : s ⊆ t) :
    BProper (insert q h) := by
  suffices IsPullback (pb.snd q (incl s)) (insert q h) (locus.sub h) (pb.snd q (incl t))
    from (proper_sub cl h).base this
  exact .of_bot (by exact (pb.isPullback q (incl s)).flip) rfl
    ((pb.isPullback ..).flip)

abbrev leaf (q : D ⟶ X) (i : Z ⟶ D) (p : D ⟶ Y) (s : Set X.Pt) :=
  lift q i s ≫ fiber q s ≫ p

lemma leafRep (cl : IsClosed s) (hs : s ⊆ A) :
    BRep (leaf q i p s) :=
  (b.lift_equiv hs).proper.rep.comp (b.rep cl)

omit [BMLaws (Space k)] [CarrierAPI k] [CycleAPI k] in
lemma eqn (s : Set X.Pt) :
    (fiber (i ≫ q) s ≫ m) ≫ g = leaf q i p s := by rw [Category.assoc,b.env.w]; rfl

variable [Biv (Space k)]

def back (cl : IsClosed s) (hs : s ⊆ A) :
    Op (leaf q i p s) ≃ₗ[ℚ] Op (fiber q s ≫ p) :=
  LinearEquiv.ofBijective (Op.postₗ (lift q i s) rfl)
    (Op.post_bijective (b.rep cl) (b.lift_equiv hs) rfl)

variable (cs : IsClosed s) (ct : IsClosed t) (hs : s ⊆ A) (ht : t ⊆ A)
  (h : s ⊆ t)

lemma back_nat (x : Op (leaf q i p s)) :
    b.back ct ht (x.post (insert (i ≫ q) h) rfl) =
      (b.back cs hs x).post (insert q h) rfl := by
  exact (x.post_post (transition _ cs h) (b.lift_equiv ht).proper (b.rep ct)
    rfl rfl rfl).trans (x.post_post (b.lift_equiv hs).proper (transition q cs h)
    (b.rep ct) rfl rfl rfl).symm

variable [Orientation k] [BranchExcisionAPI k]

def forward (cl : IsClosed s) (hs : s ⊆ A) :
    Op (leaf q i p s) ≃ₗ[ℚ] SupOp (frame q i m s) :=
  (LinearEquiv.ofBijective (Op.pickₗ (b.eqn s))
    (BranchExcisionAPI.bijective b.env (fiber (i ≫ q) s) rfl _ (b.leafRep cl hs))).trans
      (LinearEquiv.ofBijective (Op.postₗ (b.carries cl).map rfl)
        (Op.post_bijective (locus.proper (b.frame_closed cl)).rep (b.carries cl).bequiv rfl))

variable [FlatBasic k]

lemma forward_nat (x : Op (leaf q i p s)) :
    b.forward ct ht (x.post (insert (i ≫ q) h) rfl) =
      SupOp.enlarge (frame_mono q i m h) (b.forward cs hs x) := by
  change (Op.pick _ (b.eqn t)).post (b.carries ct).map rfl = _
  have rt := transition (i ≫ q) cs h
  erw [Op.post_pick _ _ (b.leafRep ct ht) b.env.diagonal rt _ (b.eqn s) rfl]
  let y := x.pick (b.eqn s)
  have f := (locus.proper (b.frame_closed ct)).rep
  exact (y.post_post rt (b.carries ct).bequiv.proper f rfl rfl rfl).trans
    (y.post_post (b.carries cs).bequiv.proper
      (proper_sub (b.frame_closed cs) (frame_mono q i m h)) f rfl rfl rfl).symm

theorem compare (mirror : Mirror q p) :
    ∃ e : ∀ s, IsClosed s → s ⊆ A → CH (locus s) ≃ₗ[ℚ] SupOp (frame q i m s),
      ∀ s t cs ct hs ht (h : s ⊆ t) x,
        e t ct ht (push (locus.sub h) x) = SupOp.enlarge (frame_mono q i m h) (e s cs hs x) := by
  obtain ⟨c,bij,nat⟩ := mirror
  refine ⟨fun s cs hs =>
    ((LinearEquiv.ofBijective (c s) (bij _ cs)).trans
      (b.back cs hs).symm).trans (b.forward cs hs), ?_⟩
  intro s t cs ct hs ht h x
  have inv : (b.back ct ht).symm (c t (push (locus.sub h) x)) =
      ((b.back cs hs).symm (c s x)).post (insert (i ≫ q) h) rfl := by
    apply (b.back ct ht).injective
    rw [LinearEquiv.apply_symm_apply, back_nat b cs ct hs ht h, LinearEquiv.apply_symm_apply]
    exact nat cs ct h x
  exact (congrArg _ inv).trans (b.forward_nat cs ct hs ht h _)

end Piece

end OAI.NumberTheory.Langlands.AG.Slide

/-! ## Generation by essential equivariant charges -/

namespace OAI.NumberTheory.Langlands.AG.Slide

open Set _root_.CategoryTheory AG Space

open locus

variable {k : Type} [Field k] {X D Y Z E : Space k}
  [ChowBM k] [Biv (Space k)] [ChowCharge k]
  [BMLaws (Space k)] [CycleAPI k] [Orientation k] [CarrierAPI k]
  [FlatBasic k] [BranchExcisionAPI k]
  {q : D ⟶ X} {p : D ⟶ Y} {i : Z ⟶ D} {m : Z ⟶ E} {g : E ⟶ Y}
  {G : GD E}
  {A : Set X.Pt} [Good X]
  {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] [PerfectRing k ℓ]

lemma beam [ChargeAPI k] [WK.StackAPI k]
    (b : Piece A q p i m g) (cl : IsClosed A)
    (surj : Function.Surjective (ptMap q)) (mirror : Mirror q p)
    (stable : ∀ s, G.Stable (frame q i m s))
    {v} (eq : range (ptMap m) = v)
    (br : BrightSupport ℓ G v)
    (inj : Function.Injective (EO.op : EO G v →ₗ[ℚ] _)) :
    Function.Surjective (EO.charge : _ →ₗ[ℚ] EO G v) := by
  obtain rfl := (b.top.trans eq).symm
  obtain ⟨e,nat⟩ := b.compare mirror
  have supp (s) (cs : IsClosed s) : EO.Support G (frame q i m s) :=
    ⟨b.frame_closed cs,stable s⟩
  let e₀ := e A cl Subset.rfl
  let L := (EO.op : EO G (frame q i m A) →ₗ[ℚ] _).comp EO.charge
  intro a
  suffices (e₀.symm (EO.op a)) ∈ (LinearMap.range L).comap e₀.toLinearMap by
    obtain ⟨x,hx⟩ := this
    exact ⟨x, inj (hx.trans (e₀.apply_symm_apply _))⟩
  apply essential_span cl
  intro s cs _ hs
  have inc := frame_mono q i m hs
  obtain ⟨x,hx⟩ := br.glows inc (b.frame_closed cs) (stable _)
  let z := EO.op (EO.charge x)
  refine ⟨(e s cs hs).symm z, ⟨WK.enlarge inc x,?_⟩, ?_⟩
  · change EO.op (EO.charge _) = e A cl _ _
    rw [nat s A cs cl hs, LinearEquiv.apply_symm_apply, EO.charge_enlarge (supp s cs) (supp A cl),
      EO.op_enlarge (supp s cs) (supp A cl)]
  · rintro u cu h ⟨a,r⟩
    have hu : u ⊆ A := h.1.trans hs
    refine h.2 (b.reflect surj hs
      (hx (b.frame_closed cu) (stable _) (frame_mono q i m h.1) (e u cu hu a) ?_))
    rw [← nat _ _ cu cs hu hs h.1, r, LinearEquiv.apply_symm_apply]

end OAI.NumberTheory.Langlands.AG.Slide
