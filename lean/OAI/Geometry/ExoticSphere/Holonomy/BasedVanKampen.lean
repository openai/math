import OAI.CategoryTheory.GroupoidCoefficients.Pushouts
import OAI.Geometry.ExoticSphere.Holonomy.FiberEmbeddings

/-!
The fundamental groupoid pushout for a cover by two opens can be based at a family meeting the
relevant components.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Holonomy
open _root_.CategoryTheory Category OAI.CategoryTheory.GroupoidCoefficients
  OAI.AlgebraicTopology.GroupoidVanKampen

lemma FreeLoops.freely_generates {T E : Type} [TopologicalSpace T] {x : T}
    {g : E → PathClass x x} (h : FreeLoops x g) :
    Freely (show E → End (FundamentalGroupoid.mk x) from g) := by
  intro G _ label
  obtain ⟨f, ⟨edge, id, mul⟩, u⟩ := h Gᵐᵒᵖ (MulOpposite.op ∘ label)
  refine ⟨⟨⟨fun a => (f a).unop, congrArg MulOpposite.unop id⟩,
      fun a b => congrArg MulOpposite.unop (mul b a)⟩,
    fun i => congrArg MulOpposite.unop (edge i), ?_⟩
  intro p hp
  have e := u (fun a => MulOpposite.op (p a))
    ⟨fun i => congrArg MulOpposite.op (hp i), congrArg MulOpposite.op p.map_one,
      fun a b => congrArg MulOpposite.op (p.map_mul b a)⟩
  exact MonoidHom.ext (fun a => congrArg MulOpposite.unop (congrFun e a))

namespace VanKampen
open scoped Classical
variable {A V : Type} [Groupoid.{0} V]

/-! ## Encoding targets in one group -/

section
variable {x y z : V}

private theorem next (f : x ⟶ y) (a : Nonempty (z ⟶ x)) : Nonempty (z ⟶ y) :=
  ⟨Classical.choice a ≫ f⟩

def encode (f : x ⟶ y) (z : V) : (End z)ᵐᵒᵖ :=
  if h : Nonempty (z ⟶ x)
  then ⟨Classical.choice h ≫ f ≫ inv (Classical.choice (next f h))⟩
  else 1

lemma encode_id (x : V) : encode (𝟙 x) = 1 := by
  funext z
  change encode (𝟙 x) z = 1
  unfold encode
  split
  · exact congrArg MulOpposite.op (by simp)
  · rfl

lemma encode_comp (f : x ⟶ y) (g : y ⟶ z) :
    encode (f ≫ g) = encode f * encode g := by
  funext v
  change encode _ v = encode _ v * encode _ v
  by_cases h : Nonempty (v ⟶ x)
  · rw [encode, dite_eq_left h, encode, dite_eq_left h, encode, dite_eq_left (next f h)]
    apply MulOpposite.unop_injective
    change _ ≫ (_ ≫ _) ≫ _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
    simp
  · rw [encode, dite_eq_right h, encode, dite_eq_right h, encode,
        dite_eq_right (mt (next (inv f)) h), one_mul]

lemma encode_injective : Function.Injective (encode (x := x) (y := y)) := by
  intro f g h
  have h := congrFun h x
  have n : Nonempty (x ⟶ x) := ⟨𝟙 x⟩
  rw [encode, dite_eq_left n, encode, dite_eq_left n] at h
  exact (cancel_mono _).mp ((cancel_epi _).mp (congrArg MulOpposite.unop h))

end

/-! ## Induction on arrows -/

open Set Path.Homotopic.Quotient
variable {T : Type} [TopologicalSpace T]

private lemma of_path_cast (P : ∀ {x y : T}, PathClass x y → Prop)
    {x y x' y' : T} (a : x' = x) (b : y' = y)
    (p : Path x y) (h : P (mk (p.cast a b))) : P (mk p) := by
  subst x' y'
  exact h

lemma generation {ι : Type} (U : ι → Set T) (ho : ∀ i, IsOpen (U i))
    (cover : ∀ t, ∃ i, t ∈ U i)
    (P : ∀ {x y : T}, PathClass x y → Prop)
    (comp : ∀ {x y z : T} (p : PathClass x y) (q : PathClass y z),
      P p → P q → P (p.trans q))
    (side : ∀ i {x y : U i} (p : PathClass x y), P (p.map (inclusionMap (U i))))
    {x y : T} (p : PathClass x y) : P p := by
  have local_side (i) {x y : T} (q : Path x y) (h : range q ⊆ U i) : P (mk q) := by
    let x' : U i := ⟨x, h ⟨0, q.source⟩⟩
    let y' : U i := ⟨y, h ⟨1, q.target⟩⟩
    exact side i (x := x') (y := y')
      (mk ⟨⟨_, q.continuous.subtype_mk fun t => h ⟨t, rfl⟩⟩,
        Subtype.ext q.source, Subtype.ext q.target⟩)
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
    obtain ⟨t, ht, mon, ⟨n, hn⟩, sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (ho i).preimage p.continuous) (fun a _ => mem_iUnion.mpr (cover (p a)))
    have H (k : ℕ) : P (mk (p.subpath (t 0) (t k))) := by
      induction k with
      | zero =>
        rw [Path.subpath_self]
        obtain ⟨i, hi⟩ := cover (p (t 0))
        exact local_side i _ (by rintro _ ⟨_, rfl⟩; exact hi)
      | succ k ih =>
        rw [← eq.mpr ⟨Path.Homotopy.subpathTransSubpath p _ (t k) _⟩, mk_trans]
        apply comp _ _ ih
        obtain ⟨i, hi⟩ := sub k
        apply local_side i
        rw [Path.range_subpath_of_le _ _ _ (mon k.le_succ)]
        exact image_subset_iff.mpr hi
    specialize H n
    rw [ht, hn n le_rfl, Path.subpath_zero_one] at H
    exact of_path_cast P _ _ _ H

/-! ## Van Kampen on all points, object assignment fixed -/

local notation "Π₁" => FundamentalGroupoid
abbrev inc (L : Set T) := FundamentalGroupoid.map (inclusionMap L)

def pull {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (F : X ⥤ Y)
    {φ : Y → V} (P : FunctorData φ) : FunctorData (φ ∘ F.obj) :=
  .ofFunctor (F ⋙ P.functor)

variable (L R : Set T)

abbrev left := FundamentalGroupoid.map (inclusionOfSubset (show L ∩ R ⊆ L from inter_subset_left))

abbrev right := FundamentalGroupoid.map (inclusionOfSubset (show L ∩ R ⊆ R from inter_subset_right))

private abbrev codes {φ : Π₁ T → V} (P : FunctorData φ) :
    Transport T (∀ z : V, (End z)ᵐᵒᵖ) :=
  Transport.ofEval
    (fun {x y} p => encode (P.map (x := ⟨x⟩) (y := ⟨y⟩) p))
    (fun x => by rw [show Path.Homotopic.Quotient.refl x = 𝟙 (FundamentalGroupoid.mk x) from rfl,
                         P.map_id, encode_id])
    (fun {x y z} p q => by
      have h := P.map_comp (x := ⟨x⟩) (y := ⟨y⟩) (z := ⟨z⟩) p q
      exact (congrArg encode h).trans (encode_comp ..))

private lemma glue_aux {ι : Type} (U : ι → Set T) (ho : ∀ i, IsOpen (U i))
    (cover : ∀ t, ∃ i, t ∈ U i) (φ : Π₁ T → V)
    (P : ∀ i, FunctorData (φ ∘ (inc (U i)).obj))
    (eqn : ∀ i j (c : Curve (U i)) (d : Curve (U j))
      (_ : ∀ t, (c t).val = (d t).val),
      (codes (P i)).read c = (codes (P j)).read d) :
    ∃! Q : FunctorData φ, ∀ i, pull (inc (U i)) Q = P i := by
  let D : DescentData T ι (∀ z : V, (End z)ᵐᵒᵖ) :=
    ⟨U, ho, cover, fun i => codes (P i), eqn⟩
  let S := D.glued
  have patch (i) {x y : Π₁ (U i)} (f : x ⟶ y) :
      S.eval ((inc (U i)).map f) = encode ((P i).map f) := by
    refine (Transport.pull_eval D.glued (D.incl i) f).symm.trans ?_
    rw [D.glued_patch]
    change (codes (P i)).eval _ = _
    unfold codes
    rw [Transport.ofEval_eval]
  have lands : ∀ {x y : T} (f : PathClass x y),
      ∃ a : φ ⟨x⟩ ⟶ φ ⟨y⟩, encode a = S.eval f := by
    apply generation U ho cover
    · rintro x y z f g ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a ≫ b, by rw [encode_comp, ha, hb, S.eval_trans]⟩
    · intro i x y f
      exact ⟨_, (patch i (x := ⟨x⟩) (y := ⟨y⟩) f).symm⟩
  choose a ha using @lands
  let Q : FunctorData φ :=
    { map := fun f => a f
      map_id := fun x => encode_injective (by
        rw [ha, encode_id]
        exact S.eval_refl x.as)
      map_comp := fun f g => encode_injective (by
        rw [ha, encode_comp, ha, ha]
        exact S.eval_trans f g) }
  have QP (i) : pull (inc (U i)) Q = P i := by
    apply FunctorData.ext
    funext x y f
    exact encode_injective ((ha ((inc (U i)).map f)).trans (patch i f))
  refine ⟨Q, QP, fun M mp => ?_⟩
  have uniq : ∀ {x y : T} (f : PathClass x y),
      M.map (x := ⟨x⟩) (y := ⟨y⟩) f = Q.map f := by
    apply generation U ho cover
    · intro x y z f g hf hg
      refine (M.map_comp (y := ⟨y⟩) f g).trans ?_
      rw [hf, hg]
      exact (Q.map_comp _ _).symm
    · intro i x y f
      exact congrArg (fun p => p.map (x := ⟨x⟩) (y := ⟨y⟩) f)
        ((mp i).trans (QP i).symm)
  apply FunctorData.ext
  funext x y f
  exact uniq f

theorem glue (hL : IsOpen L) (hR : IsOpen R)
    (cover : ∀ t, t ∈ L ∨ t ∈ R) (φ : Π₁ T → V)
    (P : FunctorData (φ ∘ (inc L).obj)) (Q : FunctorData (φ ∘ (inc R).obj))
    (agree : pull (left L R) P = pull (right L R) Q) :
    ∃! M : FunctorData φ, pull (inc L) M = P ∧ pull (inc R) M = Q := by
  have cross (c : Curve L) (d : Curve R) (e : ∀ t, (c t).val = (d t).val) :
      (codes P).read c = (codes Q).read d := by
    let w : Curve ↑(L ∩ R) :=
      ⟨_, (continuous_subtype_val.comp c.continuous).subtype_mk
        fun t => ⟨(c t).prop, show (c t).val ∈ R from (e t).symm ▸ (d t).prop⟩⟩
    rw [show d = (inclusionOfSubset inter_subset_right).comp w from
      ContinuousMap.ext fun t => Subtype.ext (e t).symm]
    exact congrArg encode (congrArg (fun p => p.map
      (x := ⟨w 0⟩) (y := ⟨w 1⟩) (mk (asPath w))) agree)
  let U : Bool → Set T := Bool.rec L R
  have ho : ∀ i, IsOpen (U i) := Bool.rec hL hR
  have hc t : ∃ i, t ∈ U i :=
    (cover t).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  let B : ∀ i, FunctorData (φ ∘ (inc (U i)).obj) := Bool.rec P Q
  obtain ⟨M, h, u⟩ := glue_aux U ho hc φ B (by
    rintro (_|_) (_|_) c d e
    · rw [ContinuousMap.ext fun t => Subtype.ext (e t)]
    · exact cross c d e
    · exact (cross d c (fun t => (e t).symm)).symm
    · rw [ContinuousMap.ext fun t => Subtype.ext (e t)])
  exact ⟨M, ⟨h false, h true⟩, fun M' h' => u M' (Bool.rec h'.1 h'.2)⟩

/-! ## Retraction to table by anchor paths -/

section
variable {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y]
  {x : A → X} {b : X → A} {φ : A → V}

abbrev Lines (x : A → X) (b : X → A) := ∀ i, x (b i) ⟶ i

def trivialize (L : Lines x b) : X ⥤ InducedGroupoid x where
  obj := b
  map {i j} f := show x (b i) ⟶ x (b j) from L i ≫ f ≫ inv (L j)
  map_id i := by
    change _ = 𝟙 (x (b i))
    simp
  map_comp f g := by
    change _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
    simp

def extend (L : Lines x b) (p : RestrictedData x φ) : FunctorData (φ ∘ b) :=
  pull (trivialize L) p

abbrev Gauges (x : A → X) (b : X → A) (φ : A → V) :=
  ∀ a, φ (b (x a)) ⟶ φ a

def gauge (L : Lines x b) (p : RestrictedData x φ) : Gauges x b φ :=
  fun a => p.map (L (x a))

def shrink (x : A → X) (P : FunctorData (φ ∘ b)) (k : Gauges x b φ) : RestrictedData x φ where
  map {a c} f := inv (k a) ≫ P.map f ≫ k c
  map_id a := by
    change _ ≫ P.map (𝟙 (x a)) ≫ _ = _
    simp [P.map_id]
  map_comp {a c d} f g := by
    change _ ≫ P.map ((show x a ⟶ x c from f) ≫ g) ≫ _ = _
    simp [P.map_comp]

theorem shrink_extend (L : Lines x b) (p : RestrictedData x φ) :
    shrink x (extend L p) (gauge L p) = p := by
  apply FunctorData.ext
  funext a c f
  let s (a : InducedGroupoid x) : (trivialize L).obj (x a) ⟶ a := L (x a)
  have e : (trivialize L).map (show x a ⟶ x c from f) ≫ s c = s a ≫ f := by
    change (L _ ≫ (show x a ⟶ x c from f) ≫ _) ≫ L _ = L _ ≫ _
    simp
  change inv (p.map (s a)) ≫ p.map ((trivialize L).map _) ≫ p.map (s c) = _
  rw [← p.map_comp, e, p.map_comp]
  simp

abbrev restrictToLabels (F : X ⥤ Y) (x : A → X) (p : RestrictedData (F.obj ∘ x) φ) :=
  restrict F x (F.obj ∘ x) (fun _ => rfl) p

theorem sub_shrink (F : X ⥤ Y) (x : A → X) {c : Y → A}
    (P : FunctorData (φ ∘ c)) (k : Gauges (F.obj ∘ x) c φ) :
    restrictToLabels F x (shrink _ P k) = shrink x (pull F P) k :=
  rfl

variable (F : X ⥤ Y) {c : Y → A}
    (L : Lines x (c ∘ F.obj)) (M : Lines (F.obj ∘ x) c)
    (w : ∀ i, F.map (L i) = M (F.obj i)) (p : RestrictedData (F.obj ∘ x) φ)
include w

theorem pull_extend :
    pull F (extend M p) = extend L (restrictToLabels F x p) := by
  apply FunctorData.ext
  funext i j f
  have e : F.map (L i ≫ f ≫ inv (L j)) = M _ ≫ F.map f ≫ inv (M _) := by
    rw [F.map_comp, F.map_comp, F.map_inv, ← w, ← w]
  exact congrArg p.map e.symm

theorem gauge_sub :
    gauge M p = gauge L (restrictToLabels F x p) :=
  funext fun a => congrArg p.map (w (x a)).symm

end

/-! ## Simultaneous anchors for the square -/

variable {L R}
local notation "ℓ" => left L R
local notation "r" => right L R
local notation "u" => inc L
local notation "v" => inc R

private theorem exists_common_trivialization (cover : ∀ t, t ∈ L ∨ t ∈ R)
    (hl : MeetsComponents (ℓ).obj) (hr : MeetsComponents (right L R).obj)
    (x : A → Π₁ ↑(L ∩ R)) (hx : MeetsComponents x) :
    ∃ (b : Π₁ T → A)
      (sx : Lines x (b ∘ (u).obj ∘ (ℓ).obj))
      (sy : Lines ((ℓ).obj ∘ x) (b ∘ (u).obj))
      (sz : Lines ((r).obj ∘ x) (b ∘ (v).obj))
      (st : Lines ((u).obj ∘ (ℓ).obj ∘ x) b),
      (∀ i, (ℓ).map (sx i) = sy ((ℓ).obj i)) ∧
      (∀ i, (r).map (sx i) = sz ((r).obj i)) ∧
      (∀ i, (u).map (sy i) = st ((u).obj i)) ∧
      (∀ i, (v).map (sz i) = st ((v).obj i)) := by
  have choices (i : T) : ∃ (a : A)
      (sx : ∀ h : i ∈ L ∩ R, x a ⟶ ⟨⟨i, h⟩⟩)
      (sy : ∀ h : i ∈ L, (ℓ).obj (x a) ⟶ ⟨⟨i, h⟩⟩)
      (sz : ∀ h : i ∈ R, (r).obj (x a) ⟶ ⟨⟨i, h⟩⟩)
      (st : (u).obj ((ℓ).obj (x a)) ⟶ ⟨i⟩),
      (∀ h, (ℓ).map (sx h) = sy h.1) ∧
      (∀ h, (r).map (sx h) = sz h.2) ∧
      (∀ h, (u).map (sy h) = st) ∧
      (∀ h, (v).map (sz h) = st) := by
    by_cases hi : i ∈ L ∩ R
    · obtain ⟨a, ⟨f⟩⟩ := hx ⟨⟨i, hi⟩⟩
      refine ⟨a, fun _ => f, fun _ => (ℓ).map f, fun _ => (r).map f,
        (u).map ((ℓ).map f), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ?_⟩
      induction f using Path.Homotopic.Quotient.ind with | mk => rfl
    rcases cover i with h|h
    · obtain ⟨a, ⟨f⟩⟩ := hx.map ℓ hl ⟨⟨i, h⟩⟩
      exact ⟨a, fun k => (hi k).elim, fun _ => f, fun k => (hi ⟨h, k⟩).elim,
        (u).map f, fun k => (hi k).elim, fun k => (hi k).elim,
        fun _ => rfl, fun k => (hi ⟨h, k⟩).elim⟩
    · obtain ⟨a, ⟨f⟩⟩ := hx.map r hr ⟨⟨i, h⟩⟩
      exact ⟨a, fun k => (hi k).elim, fun k => (hi ⟨k, h⟩).elim, fun _ => f,
        (v).map f, fun k => (hi k).elim, fun k => (hi k).elim,
        fun k => (hi ⟨k, h⟩).elim, fun _ => rfl⟩
  choose a sx sy sz st e using choices
  exact ⟨fun i => a i.as, fun i => sx _ i.as.prop, fun i => sy _ i.as.prop,
    fun i => sz _ i.as.prop, fun i => st i.as, fun i => (e _).1 i.as.prop,
    fun i => (e _).2.1 i.as.prop, fun i => (e _).2.2.1 i.as.prop,
    fun i => (e _).2.2.2 i.as.prop⟩

theorem vk (hL : IsOpen L) (hR : IsOpen R)
    (cover : ∀ t, t ∈ L ∨ t ∈ R) (hl : MeetsComponents (ℓ).obj) (hr : MeetsComponents (r).obj) :
    PushoutSquare ℓ r u v where
  comm := by
    unfold left right inc
    rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
    rfl
  meetsComponents_left := hl
  meetsComponents_right := hr
  meetsComponents_total := by
    intro i
    rcases cover i.as with h|h
    · obtain ⟨a, ⟨f⟩⟩ := hl ⟨⟨_, h⟩⟩
      exact ⟨a, ⟨(u).map f⟩⟩
    · obtain ⟨a, ⟨f⟩⟩ := hr ⟨⟨_, h⟩⟩
      exact ⟨a, ⟨(v).map f⟩⟩
  glue {A} x hx y z t hi hj hu hv _ _ φ p q compat := by
    have et : (u).obj ∘ y = t := funext hu
    have ey : (ℓ).obj ∘ x = y := funext hi
    have ez : (r).obj ∘ x = z := funext hj
    subst t y z
    change restrictToLabels ℓ x p = restrictToLabels r x q at compat
    obtain ⟨b, sx, sy, sz, st, el, er, eu, ev⟩ := exists_common_trivialization cover hl hr x hx
    obtain ⟨M, ⟨mp, mq⟩, uniq⟩ := glue L R hL hR cover (φ ∘ b)
      (extend (φ := φ) sy p) (extend (φ := φ) sz q) (by
        rw [pull_extend ℓ (c := b ∘ (u).obj) sx sy el p,
          pull_extend r (c := b ∘ (v).obj) sx sz er q, compat])
    have kk : gauge sy p = gauge sz q := by
      rw [gauge_sub ℓ (c := b ∘ (u).obj) sx sy el p,
          gauge_sub r (c := b ∘ (v).obj) sx sz er q, compat]
    refine ⟨shrink _ M (gauge (x := (ℓ).obj ∘ x) sy p), ⟨?_, ?_⟩, ?_⟩
    · refine (sub_shrink u _ M _).trans ?_
      rw [mp]
      exact shrink_extend sy p
    · refine (sub_shrink v ((r).obj ∘ x) M _).trans ?_
      rw [mq, kk]
      exact shrink_extend sz q
    · rintro w ⟨wp, wq⟩
      change restrictToLabels u _ w = p at wp
      change restrictToLabels v ((r).obj ∘ x) w = q at wq
      have e := uniq (extend st w) ⟨by rw [pull_extend u sy st eu w,wp],
        by rw [pull_extend v sz st ev w,wq]⟩
      rw [← e, ← wp, ← gauge_sub u sy st eu w]
      exact (shrink_extend st w).symm

end VanKampen

open VanKampen in
theorem vanKampen_cover {T : Type} [TopologicalSpace T]
    (L R : Set T) (hL : IsOpen L) (hR : IsOpen R)
    (cover : ∀ t, t ∈ L ∨ t ∈ R)
    (hl : MeetsComponents (left L R).obj) (hr : MeetsComponents (right L R).obj) :
    PushoutSquare (left L R) (right L R) (inc L) (inc R) :=
  VanKampen.vk hL hR cover hl hr

end Holonomy

end

end OAI.Geometry.ExoticSphere
