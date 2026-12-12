import OAI.Geometry.Skein.SignedDisk.MovieMap.ArbitraryEnds
import OAI.Geometry.Skein.SignedDisk.MovieMap.Endpoints

/-!
Endpoint colorings characterize the web represented by a crossing-free tangle.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B : OrientedBoundary} {p q : Boundary}

abbrev BoundaryWeb (A B : OrientedBoundary) :=
  Web (ResolutionCube.rowModel.degree A) (ResolutionCube.rowModel.degree B)

def AdmitsOrientation (A B : OrientedBoundary) (w : BoundaryWeb A B) : Prop :=
  ∃ s : w.BinaryColoring, leftBoundary s = orientedBoundaryColors A ∧ rightBoundary s = orientedBoundaryColors B

/-- The arc-matching and circle-count test, expressed as a bijection on colorings commuting at
feet. -/
def RepresentsColorings (X : Tangle A B) (w : BoundaryWeb A B) : Prop :=
  ∃ e : w.BinaryColoring ≃ C(TangleSupport X, Bool), ∀ s,
    leftBoundary s = List.ofFn (fun i => e s (leftEndpoint X i)) ∧
    rightBoundary s = List.ofFn (fun i => e s (rightEndpoint X i))

/-- Pure in h, with no negative q. -/
def NonnegHom {S : CategoryTheory.BigradedDG.Morita.BundledCategory} (x y : S) : Prop :=
  ∀ d (f : S.cohomology x y), CategoryTheory.BigradedDG.Morita.Homogeneous d f → f ≠ 0 → d.1 = 0 ∧
    0 ≤ d.2

def GradedBrick {S : CategoryTheory.BigradedDG.Morita.BundledCategory} (x : S) : Prop :=
  S.one x ≠ 0 ∧ NonnegHom x x ∧
    ∀ (f : S.cohomology x x), CategoryTheory.BigradedDG.Morita.Homogeneous 0 f → ∃ c : ℂ,
      f = c • S.one x

def BrickAtBothBases (X : BasedTangle p q) : Prop :=
  GradedBrick X.formalComplex ∧ GradedBrick (ResolutionCube.reduce X.formalComplex)

inductive GeneratedByCones {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {I : Type}
    (x : I → S) :
    S → Prop
  | start (i) : GeneratedByCones x (x i)
  | zero (a) : S.one a = 0 → GeneratedByCones x a
  | shift {a b d} : GeneratedByCones x a → S.ShiftedIso a b d → GeneratedByCones x b
  | cone {a b c} {f : S.homComplex a b} :
    CategoryTheory.DGCat.TwistedComplex.ExtensionData S.underlying.toCategory a b c f → GeneratedByCones x a → GeneratedByCones x b → GeneratedByCones x c

structure GeneratingFamily (p q : Boundary) where
  Index : Type
  finite_index : Finite Index
  tangle : Index → BasedTangle p q
  formal : ∀ i j, NonnegHom (tangle i).formalComplex (tangle j).formalComplex
  special : ∀ i j, NonnegHom (ResolutionCube.reduce (tangle i).formalComplex) (ResolutionCube.reduce (tangle j).formalComplex)
  scalar : ∀ i, BrickAtBothBases (tangle i)
  gen : ∀ z, GeneratedByCones (fun i => (tangle i).formalComplex) z
  gen_special : ∀ z, GeneratedByCones (fun i => ResolutionCube.reduce (tangle i).formalComplex) z
  span : ∀ i j,
    Submodule.span ℂ (Set.range (fun m : BasedMovie (tangle i) (tangle j) => m.formalMap)) = ⊤
  surj : ∀ i j, Function.Surjective (reduceMap (u := (tangle i).formalComplex) (u' := (tangle j).formalComplex))

structure GeneratorData where
  planar : ∀ {A B} (X : Tangle A B), InjectiveProjection X →
    (∃ w, RepresentsColorings X w ∧ AdmitsOrientation A B w) ∧
    (∀ w, RepresentsColorings X w → Nonempty (HomologyIso X.formalComplex (webObject .formal w)))
  draw : ∀ (p q : Boundary), PlanarFeet p → PlanarFeet q →
    ∀ (w : BoundaryWeb p.boundary q.boundary), CircleFree w → AdmitsOrientation p.boundary q.boundary w →
    ∃ X : BasedTangle p q, PlanarFramed X.toTangle ∧ RepresentsColorings X.toTangle w
  array : ∀ p q, GeneratingFamily p q

  connect : ∀ {p q} (X Y : BasedTangle p q), ∃ (X' Y' : BasedTangle p q) (m : BasedMovie X' Y'),
    EquivalentFrame X.toTangle X'.toTangle ∧ EquivalentFrame Y.toTangle Y'.toTangle ∧ m.BoundaryDetermined

  all (P : ∀ {p q}, BasedTangle p q → Prop)
    (link : ∀ {p q} (X Y : BasedTangle p q), Isotopic X Y → P Y → P X)
    (stack : ∀ {p q r} (X : BasedTangle p q) (Y : BasedTangle q r) (Z : BasedTangle p r),
      Z.toTangle = X.toTangle.stack Y.toTangle (X.rhs.trans Y.lhs.symm) AdjacentIntervals.mid →
      P X → P Y → P Z)
    (pearl : ∀ {p q} (X : BasedTangle p q), BrickAtBothBases X → P X) :
    ∀ {p q} (X : BasedTangle p q), P X

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

lemma emblem_of_bool {x y : Web a b} (e : x.BinaryColoring ≃ y.BinaryColoring)
    (w : ∀ s, leftBoundary (e s) = leftBoundary s)
    (z : ∀ s, rightBoundary (e s) = rightBoundary s) :
    Nonempty (WebIso x y) := by
  obtain ⟨V, hV, ⟨f⟩⟩ := x.hasUnderlyingMatching
  obtain ⟨W, hW, ⟨g⟩⟩ := y.hasUnderlyingMatching
  have r : WebSector.ExtendsColors x y := fun s =>
    ⟨_, (WebSector.aligned_iff ..).mpr ⟨(w s).symm, (z s).symm⟩⟩
  rw [r.root] at f
  have card := Nat.card_congr
    (((f.coloringEquiv Bool).trans e).trans (g.coloringEquiv Bool).symm)
  rw [Nat.card_prod, Nat.card_prod] at card
  have size := Nat.eq_of_mul_eq_mul_left Nat.card_pos card
  rw [Nat.card_fun, Nat.card_fun, Nat.pow_right_inj
    (by simp [Nat.card_eq_fintype_card])] at size
  obtain ⟨v⟩ := Finite.card_eq.mp size
  exact ⟨.ofRelabeling (f.ofLoopEquiv g v)⟩

variable {S T U I : Type} [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace U] {m n j : ℕ}

structure UnionAlongBoundary (f : C(S, U)) (g : C(T, U)) (r : I → S) (l : I → T) : Prop where
  left : Injective f
  right : Injective g
  cover : ∀ x, x ∈ range f ∨ x ∈ range g
  weld : ∀ a b, f a = g b ↔ ∃ i, r i = a ∧ l i = b

namespace UnionAlongBoundary

variable {f : C(S, U)} {g : C(T, U)} {r : I → S} {l : I → T}
  (e : UnionAlongBoundary f g r l)

include e

lemma weld_eq (i) : f (r i) = g (l i) := (e.weld ..).mpr ⟨_, rfl, rfl⟩

lemma ext {c d : C(U, Bool)} (h : c.comp f = d.comp f) (k : c.comp g = d.comp g) :
    c = d := by
  refine ContinuousMap.ext fun x => ?_
  rcases e.cover x with ⟨a,rfl⟩|⟨b,rfl⟩
  · exact congrArg (fun z => z a) h
  · exact congrArg (fun z => z b) k

lemma sew [CompactSpace S] [CompactSpace T] [T2Space U]
    (a : C(S, Bool)) (b : C(T, Bool)) (h : ∀ i, a (r i) = b (l i)) :
    ∃ c : C(U, Bool), c.comp f = a ∧ c.comp g = b := by
  have surj : Surjective (Sum.elim f g) := fun x => by
    rcases e.cover x with ⟨s,rfl⟩ | ⟨t,rfl⟩
    · exact ⟨.inl s, rfl⟩
    · exact ⟨.inr t, rfl⟩
  have c := f.continuous.sumElim g.continuous
  have q := c.isClosedMap.isQuotientMap c surj
  choose σ hσ using surj
  have mid {s t} (i : f s = g t) : a s = b t := by
    obtain ⟨_, rfl, rfl⟩ := (e.weld ..).mp i
    exact h _

  have rel {x y} (p : Sum.elim f g x = Sum.elim f g y) :
      Sum.elim a b x = Sum.elim a b y := by
    cases x <;> cases y
    · exact congrArg a (e.left p)
    · exact mid p
    · exact (mid p.symm).symm
    · exact congrArg b (e.right p)
  let d := Sum.elim a b ∘ σ
  have dd : d ∘ Sum.elim f g = Sum.elim a b :=
    funext fun _ => rel (hσ _)
  exact ⟨⟨d, q.continuous_iff.mpr (dd.symm ▸ (a.continuous.sumElim b.continuous))⟩,
    ContinuousMap.ext (fun x => congrFun dd (.inl x)),
    ContinuousMap.ext (fun x => congrFun dd (.inr x))⟩

end UnionAlongBoundary

/-- `RepresentsColorings` on an arbitrary space with endpoints. -/
def ModelsColorings (w : Fin m → S) (z : Fin n → S) (x : Web a b) : Prop :=
  ∃ e : x.BinaryColoring ≃ C(S, Bool), ∀ s,
    leftBoundary s = List.ofFn (fun i => e s (w i)) ∧
    rightBoundary s = List.ofFn (fun i => e s (z i))

namespace ModelsColorings

variable {w : Fin m → S} {z : Fin n → S} {x y : Web a b}

lemma via (h : ModelsColorings w z x) (e : WebIso x y) : ModelsColorings w z y := by
  obtain ⟨f, p⟩ := h
  exact ⟨e.symm.colorEquiv.trans f, fun s =>
    ⟨(e.symm.leftBoundary s).symm.trans (p _).1, (e.symm.rightBoundary s).symm.trans (p _).2⟩⟩

lemma emblem (h : ModelsColorings w z x) (k : ModelsColorings w z y) :
    Nonempty (WebIso x y) := by
  obtain ⟨f, p⟩ := h
  obtain ⟨g, q⟩ := k
  refine emblem_of_bool (f.trans g.symm) (fun s => ?_) (fun s => ?_)
  · rw [(q _).1, (p _).1, Equiv.trans_apply, Equiv.apply_symm_apply]
  · rw [(q _).2, (p _).2, Equiv.trans_apply, Equiv.apply_symm_apply]

lemma homeo (h : ModelsColorings w z x) (e : S ≃ₜ T)
    {v : Fin m → T} {u : Fin n → T}
    (l : ∀ i, e (w i) = v i) (r : ∀ i, e (z i) = u i) :
    ModelsColorings v u x := by
  obtain ⟨f, p⟩ := h
  let g : C(S, Bool) ≃ C(T, Bool) :=
    { toFun := fun a => ⟨a ∘ e.symm, by fun_prop⟩
      invFun := fun a => ⟨a ∘ e, by fun_prop⟩
      left_inv := fun a => ContinuousMap.ext fun s =>
        congrArg a (e.symm_apply_apply s)
      right_inv := fun a => ContinuousMap.ext fun s =>
        congrArg a (e.apply_symm_apply s) }
  refine ⟨f.trans g, fun s => ?_⟩
  rw [(p s).1, (p s).2]
  exact ⟨congrArg _ (funext fun i => congrArg (f s)
    (e.eq_symm_apply.mpr (l i))), congrArg _ (funext fun i =>
    congrArg (f s) (e.eq_symm_apply.mpr (r i)))⟩

lemma stack [CompactSpace S] [CompactSpace T] [T2Space U]
    {f : C(S, U)} {g : C(T, U)} {v : Fin n → T} {u : Fin j → T}
    {y : Web b c}
    (h : ModelsColorings w z x) (k : ModelsColorings v u y) (e : UnionAlongBoundary f g z v) :
    ModelsColorings (f ∘ w) (g ∘ u) (x.stack y) := by
  obtain ⟨a, p⟩ := h
  obtain ⟨b, q⟩ := k
  have patch (s : (x.stack y).BinaryColoring) :=
    e.sew (a (leftColors s)) (b (rightColors s)) (by
      have h := seam s
      rw [(p _).2, (q _).1, List.ofFn_inj] at h
      exact congrFun h)
  choose k L R using patch
  have i : Injective k := by
    intro s t h
    exact stack_ext (a.injective (by rw [← L, ← L, h]))
      (b.injective (by rw [← R, ← R, h]))
  have j : Surjective k := by
    intro d
    obtain ⟨s, hs⟩ := a.surjective (d.comp f)
    obtain ⟨t, ht⟩ := b.surjective (d.comp g)
    refine ⟨glueColors s t ?_, e.ext (by rw [L, leftColors_glueColors, hs])
        (by rw [R, rightColors_glueColors, ht])⟩
    rw [(p s).2, (q t).1, hs, ht, List.ofFn_inj]
    exact funext fun i => congrArg d (e.weld_eq i)
  refine ⟨Equiv.ofBijective k ⟨i, j⟩, fun s => ?_⟩
  rw [leftBoundary_stack, rightBoundary_stack, (p _).1, (q _).2, ← L, ← R]
  exact ⟨rfl, rfl⟩

end ModelsColorings

section
variable {X : Tangle A B} {x y : BoundaryWeb A B}

lemma RepresentsColorings.modelsColorings (h : RepresentsColorings X x) :
    ModelsColorings (leftEndpoint X) (rightEndpoint X) x := h

lemma RepresentsColorings.via (h : RepresentsColorings X x) (e : WebIso x y) :
    RepresentsColorings X y := h.modelsColorings.via e

lemma RepresentsColorings.emblem (h : RepresentsColorings X x) (k : RepresentsColorings X y) :
    Nonempty (WebIso x y) :=
  h.modelsColorings.emblem k

lemma AdmitsOrientation.stack {z : BoundaryWeb B C} (h : AdmitsOrientation A B x)
    (k : AdmitsOrientation B C z) :
    AdmitsOrientation A C (x.stack z) := by
  obtain ⟨s, p, q⟩ := h
  obtain ⟨t, r, u⟩ := k
  refine ⟨glueColors s t (q.trans r.symm), ?_, ?_⟩
  · rw [leftBoundary_stack, leftColors_glueColors, p]
  · rw [rightBoundary_stack, rightColors_glueColors, u]

end

lemma boundary_size (A : OrientedBoundary) : (ResolutionCube.rowModel.degree A).size = A.n := by
  rw [rowModel_orientedModel]; rfl

lemma find_ofFn {α : Type} (w : List α) (h : w.length = n) :
    ∃ f : Fin n → α, List.ofFn f = w := by
  subst n
  exact ⟨_, List.ofFn_get _⟩

lemma of_style {x : Web a b} {p} (h : HasSmoothingType j p x.diagram)
    {w z : List Bool} (l : w.length = a.size) (r : z.length = b.size)
    (d : Fits j p w z) :
    ∃ s : x.BinaryColoring, leftBoundary s = w ∧ rightBoundary s = z := by
  obtain ⟨u, rfl⟩ := find_ofFn w l
  obtain ⟨v, rfl⟩ := find_ofFn z r
  obtain ⟨⟨t, h₁, h₂⟩⟩ :=
    Lee.Diagram.counts_pos_iff.mp
      ((h.support u v).mpr d)
  exact ⟨t, congrArg List.ofFn h₁, congrArg List.ofFn h₂⟩

lemma true_step (s : Step A B) {x : BoundaryWeb A B}
    (h : HasSmoothingType (offset s) (smoothingType s (orientedVertex s)) x.diagram) :
    AdmitsOrientation A B x := by
  refine of_style h ((orientedColoring_length A).trans (boundary_size A).symm)
    ((orientedColoring_length B).trans (boundary_size B).symm) ?_
  rw [← leftColors_orientedStepColor s, ← rightColors_orientedStepColor s]
  exact (hasSmoothingType_face ..).fits _

lemma true_through (A : OrientedBoundary) :
    AdmitsOrientation A A (through (ResolutionCube.rowModel.degree A)) := by
  refine ⟨throughColors _ _ ((orientedColoring_length A).trans (boundary_size A).symm),
      leftBoundary_throughColors .., ?_⟩
  rw [through_RightBoundary, leftBoundary_throughColors]

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

variable {l r t : ℝ} {S : OrientedCurve}

def postW (r) {w} (h : OrderedFiber S l A w) (i : Fin A.n) : S.band l r :=
  ⟨(l, w i), h.mem i, left_mem_uIcc⟩

def postE (l) {z} (h : OrderedFiber S r B z) (i : Fin B.n) : S.band l r :=
  ⟨(r, z i), h.mem i, right_mem_uIcc⟩

structure RepresentsBand (S : OrientedCurve) (l r : ℝ) (x : BoundaryWeb A B) : Prop where
  compact : IsCompact (S.band l r)
  modelsColorings : ∀ {w z} (h : OrderedFiber S l A w) (k : OrderedFiber S r B z),
    ModelsColorings (postW r h) (postE l k) x

lemma RepresentsBand.stack {x : BoundaryWeb A B} {y : BoundaryWeb B C}
    (a : RepresentsBand S l t x) (b : RepresentsBand S t r y)
    (hl : l < t) (hr : t < r) {m} (p : OrderedFiber S t B m) :
    RepresentsBand S l r (x.stack y) := by
  have cover : S.band l r = S.band l t ∪ S.band t r := by
    unfold OrientedCurve.band OrientedCurve.restrict
    rw [uIcc_of_lt (hl.trans hr), uIcc_of_lt hl, uIcc_of_lt hr,
      ← Icc_union_Icc_eq_Icc hl.le hr.le, preimage_union, inter_union_distrib_left]
  refine ⟨cover.symm ▸ (a.compact.union b.compact), fun h k => ?_⟩
  have pL : S.band l t ⊆ S.band l r := cover.symm ▸ subset_union_left
  have pR : S.band t r ⊆ S.band l r := cover.symm ▸ subset_union_right

  let f : C(S.band l t, S.band l r) := ⟨_, continuous_inclusion pL⟩
  let g : C(S.band t r, S.band l r) := ⟨_, continuous_inclusion pR⟩
  have := isCompact_iff_compactSpace.mp a.compact
  have := isCompact_iff_compactSpace.mp b.compact
  refine (a.modelsColorings h p).stack (b.modelsColorings p k) (f := f) (g := g) ?_
  refine ⟨inclusion_injective pL, inclusion_injective pR, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    rw [cover] at hv
    rcases hv with h|h
    · exact .inl ⟨⟨v, h⟩, rfl⟩
    · exact .inr ⟨⟨v, h⟩, rfl⟩
  · rintro ⟨⟨v, z⟩, hz⟩ ⟨u, hu⟩
    constructor
    · intro h
      have : (v, z) = u := congrArg Subtype.val h
      subst u
      have h₁ : v ∈ Icc l t := by rw [← uIcc_of_lt hl]; exact hz.2
      have h₂ : v ∈ Icc t r := by rw [← uIcc_of_lt hr]; exact hu.2
      have := h₁.2.antisymm h₂.1
      subst v
      obtain ⟨i, rfl⟩ : z ∈ range m := p.range_eq_fiber ▸ hz.1
      exact ⟨i, rfl, rfl⟩
    · rintro ⟨i, hL, hR⟩
      rw [← hL, ← hR]; rfl

lemma representsBand_of_style {j p} {x : BoundaryWeb A B} (h : HasSmoothingType j p x.diagram)
    {ds : (Fin A.n → Bool) → (Fin B.n → Bool) → Prop}
    (d : ColorCorrespondence S l r A B ds)
    (same : ∀ a b, ds a b ↔ Fits j p (List.ofFn a) (List.ofFn b)) :
    RepresentsBand S l r x := by
  refine ⟨d.compact, fun {w z} u v => ?_⟩
  have pick (s : x.BinaryColoring) :
      ∃ f : Space → Bool, ContinuousOn f (S.band l r) ∧
      List.ofFn (fiberColors S l A f) = leftBoundary s ∧
      List.ofFn (fiberColors S r B f) = rightBoundary s := by
    obtain ⟨a, ha⟩ := find_ofFn _ ((leftBoundary_length s).trans (boundary_size A))
    obtain ⟨b, hb⟩ := find_ofFn _ ((rightBoundary_length s).trans (boundary_size B))
    have : ds a b := (same _ _).mpr (by rw [ha, hb]; exact h.fits s)
    obtain ⟨f, c, l, r⟩ := d.exists_coloring this
    exact ⟨f, c, l.symm ▸ ha, r.symm ▸ hb⟩
  choose f hf L R using pick
  let g : x.BinaryColoring → C(S.band l r, Bool) :=
    fun s => ⟨_, continuousOn_iff_continuous_domRestrict.mp (hf s)⟩
  have left s : leftBoundary s = List.ofFn (fun i => g s (postW r u i)) := by
    rw [← L s]; unfold fiberColors; rw [u.orderedPoint_eq]; rfl
  have right s : rightBoundary s = List.ofFn (fun i => g s (postE l v i)) := by
    rw [← R s]; unfold fiberColors; rw [v.orderedPoint_eq]; rfl

  have i : Injective g := by
    intro s t e
    exact h.thin ((WebSector.aligned_iff ..).mpr ⟨by rw [left, left, e], by rw [right, right, e]⟩)
  have k : Surjective g := by
    intro c
    let a (x : Space) := if h : x ∈ S.band l r then c ⟨x, h⟩ else false
    have e : (S.band l r).domRestrict a = c :=
      funext fun x => dite_eq_left x.2
    have ha : ContinuousOn a (S.band l r) :=
      continuousOn_iff_continuous_domRestrict.mpr (e.symm ▸ c.continuous)
    obtain ⟨s, ws, es⟩ := of_style h
      (List.length_ofFn.trans (boundary_size A).symm)
      (List.length_ofFn.trans (boundary_size B).symm)
      ((same _ _).mp (d.color_relation ha))
    refine ⟨s, ContinuousMap.ext fun v =>
      (d.unique_coloring (hf s) ha ?_ ?_ v.2).trans (congrFun e v)⟩
    · exact List.ofFn_inj.mp ((L s).trans ws)
    · exact List.ofFn_inj.mp ((R s).trans es)
  exact ⟨Equiv.ofBijective g ⟨i, k⟩, fun s => ⟨left s, right s⟩⟩

lemma representsBand_wire (f : RegularStrip S l r A) :
    RepresentsBand S l r (through (ResolutionCube.rowModel.degree A)) :=
  representsBand_of_style (straight_id 0 _) f.colorCorrespondence fun _ _ => List.ofFn_inj.symm

lemma cup_style {n} (i : Position n) (a b) :
    FoldColors i a b ↔ Fits i.val .cup (List.ofFn a) (List.ofFn b) := by
  rw [Fits, dyad_ofFn, removePair_ofFn, List.ofFn_inj, FoldColors, and_comm]

def NoncrossingStep : Step A B → Prop
  | .cross .. => False
  | _ => True

lemma representsBand_box {c : ℝ} {f : SingularFiber S l c r A B} {s : Step A B}
    (o : RealizesStep s f) (n : NoncrossingStep s) {x : BoundaryWeb A B}
    (h : HasSmoothingType (offset s) (smoothingType s (orientedVertex s)) x.diagram) :
    RepresentsBand S l r x := by
  refine representsBand_of_style h o.colorCorrespondence ?_
  cases s with
  | cup i => exact cup_style i
  | cap i => exact fun a b => cup_style i b a
  | cross => exact n.elim

lemma noncrossingStep_of_inj {c : ℝ} {f : SingularFiber S l c r A B} {s : Step A B}
    (o : RealizesStep s f) (h : InjOn (fun p : Space => (p.1, p.2.1)) S.support) :
    NoncrossingStep s := by
  cases s with
  | cup => trivial
  | cap => trivial
  | cross i =>
    change CrossingLimits i _ _ _ at o
    have p (j) : (c, f.left.graph c j) ∈ S.support := f.left.limit_mem j
    have e := h (p i.top) (p i.bot) (Prod.ext rfl o.eq_y)
    have d := congrArg Fin.val (o.inj (congrArg Prod.snd e))
    change i.val = i.val + 1 at d
    omega

def xSeed (t : Base) (x : Web a b) (y : Web b c) :
    ChainIso (WebComplexes t a c) (webObject t (x.stack y)) (ResolutionCube.stack (webObject t x)
        (webObject t y)) :=
  CategoryTheory.TwistedComplex.componentIso₂ (stackBase t) x y

lemma modelsColors_of_scan (h : InjOn (fun p : Space => (p.1, p.2.1)) S.support)
    {w : Word A B} {g m} (read : ReadsStates S g l r w m) :
    ∃ x : BoundaryWeb A B, RepresentsBand S l r x ∧ AdmitsOrientation A B x ∧
      Nonempty (ChainIso (ResolutionCube.rowModel.complexes A B) (structureData.cube w)
          (webObject .formal x)) := by
  induction read with
  | box a =>
    cases a with
    | regularStrip f => exact ⟨_,representsBand_wire f,true_through _,⟨(structureData.unitIso _).symm⟩⟩
    | @box _ c f s o =>
      have n := noncrossingStep_of_inj o h
      cases s with
      | cup i x y e =>
        let p := turnLayouts.cup i x y e
        exact ⟨p.web, representsBand_box o n p.hasSmoothingType,
          true_step (.cup i x y e) p.hasSmoothingType, ⟨p.layout⟩⟩
      | cap i x y e =>
        let p := turnLayouts.cap i x y e
        exact ⟨p.web, representsBand_box o n p.hasSmoothingType,
          true_step (.cap i x y e) p.hasSmoothingType, ⟨p.layout⟩⟩
      | cross => exact n.elim
  | chain a b u v =>
    obtain ⟨x, p, t, ⟨f⟩⟩ := u
    obtain ⟨y, q, s, ⟨g⟩⟩ := v
    obtain ⟨_, e⟩ := a.ends.2.2
    exact ⟨_, p.stack q a.ends.1 b.ends.1 e, t.stack s,
      ⟨((structureData.stackIso _ _).symm.trans (stackMap f g)).trans (xSeed _ x y).symm⟩⟩

lemma sorted_leftEndpoint (X : Tangle A B) :
    OrderedFiber X.leaf.curve (-1) A X.source.pts := by
  obtain ⟨w, h⟩ := X.sortedWest
  have e : X.leaf.curve.fiber (-1) = MovieMap.support X.source.field :=
    Set.ext fun _ => (X.tangleFamily.productEnds.end_hold false 0).mem
  have := eq_of_ordered_range h.strictMono_y X.source.increasing
    (by rw [← h.range_eq_fiber, e, X.source.marked])
  exact this ▸ h

lemma sorted_rightEndpoint (X : Tangle A B) :
    OrderedFiber X.leaf.curve 1 B X.target.pts := by
  obtain ⟨z, k⟩ := X.sortedEast
  have e : X.leaf.curve.fiber 1 = MovieMap.support X.target.field :=
    Set.ext fun _ => (X.tangleFamily.productEnds.end_hold true 0).mem
  have := eq_of_ordered_range k.strictMono_y X.target.increasing
    (by rw [← k.range_eq_fiber, e, X.target.marked])
  exact this ▸ k

lemma tangleSupport_band (X : Tangle A B) :
    X.leaf.curve.band (-1) 1 = TangleSupport X := by
  rw [OrientedCurve.band, uIcc_of_lt (by norm_num)]
  rfl

lemma RepresentsBand.representsColorings {X : Tangle A B} {x : BoundaryWeb A B}
    (p : RepresentsBand X.leaf.curve (-1) 1 x) : RepresentsColorings X x :=
  (p.modelsColorings (sorted_leftEndpoint X) (sorted_rightEndpoint X)).homeo
    (Homeomorph.setCongr (tangleSupport_band X))
    (v := leftEndpoint X) (u := rightEndpoint X) (fun _ => rfl) (fun _ => rfl)

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Unary equivalences. Invertible slab gives an x-equivalence. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {t : Base} {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory}

section

variable {x y : S} {u v : T}

lemma h_joinFn (F : S ⥤₀ T) (G : T ⥤₀ U) (a : S.cohomology x y) :
    StrictFunctor.mapCohomology (compFunctor G F) a = StrictFunctor.mapCohomology G
      (StrictFunctor.mapCohomology F a) := by
  obtain ⟨b, h⟩ := rep a
  exact (h.map _).unique ((h.map F).map G)

abbrev fixLeft (F : S.tensorProduct T ⥤₀ U) (x : S) : T ⥤₀ U := compFunctor F (fixL x T)

abbrev fixRight (F : S.tensorProduct T ⥤₀ U) (u : T) : S ⥤₀ U := compFunctor F (fixR S u)

lemma h_fixLeft (F : S.tensorProduct T ⥤₀ U) (x : S) (a : T.cohomology u v) :
    StrictFunctor.mapCohomology (fixLeft F x) a = StrictFunctor.mapCohomology₂ F (S.one x) a := by
  obtain ⟨b, h⟩ := rep a
  apply (h.map (fixLeft F x)).unique
  rw [map_compFunctor, map_fixL]
  exact (Represents.unit ..).binary F h

lemma h_fixRight (F : S.tensorProduct T ⥤₀ U) (a : S.cohomology x y) (u : T) :
    StrictFunctor.mapCohomology (fixRight F u) a = StrictFunctor.mapCohomology₂ F a (T.one u) := by
  obtain ⟨b, h⟩ := rep a
  apply (h.map (fixRight F u)).unique
  rw [map_compFunctor, map_fixR]
  exact h.binary F (.unit ..)

structure EquivalenceOnHomology (F : S ⥤₀ T) : Prop where
  bij (x y : S) : Bijective (StrictFunctor.mapCohomology F (x := x) (y := y))
  dense (u : T) : ∃ x, Nonempty (T.Iso (F.obj x) u)

/-- G after F is the identity, up to isomorphism. -/
def LeftInverseUpToIso (F : S ⥤₀ T) (G : T ⥤₀ S) : Prop :=
  ∃ i : ∀ x, S.Iso (G.obj (F.obj x)) x,
    ∀ {x y} (a : S.cohomology x y), Square (i x) (i y) (StrictFunctor.mapCohomology G
        (StrictFunctor.mapCohomology F a)) a

variable {F : S ⥤₀ T} {G : T ⥤₀ S}

lemma LeftInverseUpToIso.bij (h : LeftInverseUpToIso F G) (x y) :
    Bijective fun a : S.cohomology x y => StrictFunctor.mapCohomology G
      (StrictFunctor.mapCohomology F a) := by
  obtain ⟨i, t⟩ := h
  simp only [← fun a => (t a).symm.transportHom]
  exact OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.transportHom_bijective ..

lemma LeftInverseUpToIso.equivalenceOnHomology (h : LeftInverseUpToIso F G)
    (k : LeftInverseUpToIso G F) :
    EquivalenceOnHomology F where
  bij x y := by
    refine ⟨(h.bij x y).injective.of_comp, fun a => ?_⟩
    obtain ⟨b, e⟩ := (h.bij x y).surjective (StrictFunctor.mapCohomology G a)
    exact ⟨b, (k.bij ..).injective.of_comp e⟩
  dense u := ⟨_, ⟨k.choose u⟩⟩

lemma NonnegHom.image (h : NonnegHom x y) (f : CategoryTheory.BigradedDG.Morita.CohomologyMap
      (S.homComplex x y) (T.homComplex u v))
    (b : Bijective f) : NonnegHom u v := by
  intro d a g n
  apply h d _ ((f.inv b).map_degree g)
  rwa [Ne, map_eq_zero_iff _ (f.inv_bijective b).injective]

lemma NonnegHom.turn {x' y' : S} (h : NonnegHom x y) (p : S.Iso x x') (q : S.Iso y y') :
    NonnegHom x' y' := h.image _ (p.transportHom_bijective q)

lemma NonnegHom.equivalenceOnHomology (h : NonnegHom x y) (d : EquivalenceOnHomology F) :
    NonnegHom (F.obj x) (F.obj y) :=
  h.image _ (d.bij ..)

lemma GradedBrick.image (h : GradedBrick x) (f : CategoryTheory.BigradedDG.Morita.CohomologyMap
      (S.homComplex x x) (T.homComplex u u))
    (b : Bijective f) (one : f (S.one x) = T.one u) : GradedBrick u := by
  refine ⟨?_, h.2.1.image f b, fun a g => ?_⟩
  · rw [← one, Ne, map_eq_zero_iff _ b.injective]
    exact h.1
  obtain ⟨c, e⟩ := h.2.2 _ ((f.inv b).map_degree g)
  exact ⟨c, by rw [← one, ← map_smul, ← e, CategoryTheory.BigradedDG.Morita.CohomologyMap.apply_inv]⟩

lemma GradedBrick.turn (h : GradedBrick x) (p : S.Iso x y) : GradedBrick y :=
  h.image _ (p.transportHom_bijective p) p.transportHom_one

lemma GradedBrick.equivalenceOnHomology (h : GradedBrick x) (d : EquivalenceOnHomology F) :
    GradedBrick (F.obj x) :=
  h.image _ (d.bij ..) (map_one_h F x)

end

variable {u : WebComplexes t a b} {v : WebComplexes t b a}

lemma stackLeftInverse (e : HomologyIso (ResolutionCube.stack v u) (unitComplex t b))
    (c : BoundaryDegree) :
    LeftInverseUpToIso (fixLeft (stackFunctor (c := c) t) u) (fixLeft (stackFunctor t) v) := by
  refine ⟨fun x => (stackAssocIso v u x).symm.trans
    ((stackIsos e (identityIso x)).trans (stackLeftUnitIso x)), ?_⟩
  intro x y f
  rw [h_fixLeft, h_fixLeft]
  apply (xAssoc_square (identityMap v) (identityMap u) f).symm.trans
  rw [stackMaps_identityMap]
  exact (stackMaps_square (.one e) (.refl f)).trans (xLeft_square f)

lemma stackRightInverse (e : HomologyIso (ResolutionCube.stack u v) (unitComplex t a))
    (c : BoundaryDegree) :
    LeftInverseUpToIso (fixRight (stackFunctor (a := c) t) u) (fixRight (stackFunctor t) v) := by
  refine ⟨fun x => (stackAssocIso x u v).trans
    ((stackIsos (identityIso x) e).trans (stackRightUnitIso x)), ?_⟩
  intro x y f
  rw [h_fixRight, h_fixRight]
  apply (xAssoc_square f (identityMap u) (identityMap v)).trans
  rw [stackMaps_identityMap]
  exact (stackMaps_square (.refl f) (.one e)).trans (xRight_square f)

/-- Invertible 1-cell under stacking. -/
def StackInvertible (x : WebComplexes t a b) : Prop :=
  ∃ y, Nonempty (HomologyIso (ResolutionCube.stack x y) (unitComplex t a)) ∧
    Nonempty (HomologyIso (ResolutionCube.stack y x) (unitComplex t b))

lemma StackInvertible.turn {x : WebComplexes t a b} (w : StackInvertible u) (e : HomologyIso u x) :
    StackInvertible x := by
  obtain ⟨y, ⟨l⟩, ⟨r⟩⟩ := w
  exact ⟨y, ⟨(stackIsos e.symm (identityIso y)).trans l⟩,
      ⟨(stackIsos (identityIso y) e.symm).trans r⟩⟩

lemma StackInvertible.pre (w : StackInvertible u) :
    EquivalenceOnHomology (fixLeft (stackFunctor (c := c) t) u) := by
  obtain ⟨y, ⟨l⟩, ⟨r⟩⟩ := w
  exact (stackLeftInverse r c).equivalenceOnHomology (stackLeftInverse l c)

lemma StackInvertible.post (w : StackInvertible u) :
    EquivalenceOnHomology (fixRight (stackFunctor (a := c) t) u) := by
  obtain ⟨y, ⟨l⟩, ⟨r⟩⟩ := w
  exact (stackRightInverse l c).equivalenceOnHomology (stackRightInverse r c)

lemma StackInvertible.reduce {x : WebComplexes .formal a b} (w : StackInvertible x) :
    StackInvertible (ResolutionCube.reduce x) := by
  obtain ⟨y, ⟨l⟩, ⟨r⟩⟩ := w
  exact ⟨ResolutionCube.reduce y, ⟨(reduceStackIso x y).trans ((reduceIso l).trans
          (reduceUnitIso a).symm)⟩,
    ⟨(reduceStackIso y x).trans ((reduceIso r).trans (reduceUnitIso b).symm)⟩⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
