module

public import OAI.NumberTheory.Langlands.DG.TwSeq

/-!
# Twisted complexes: object and matrices

A finite family of shifts (`Frame`) with a twisting MC element δ strictly
lowering some integer filtration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.tw

universe u v

variable {D : DGCat.{u}} {X Y Z : Frame D}

/-- Maurer-Cartan twisting matrix on a frame. -/
structure Good {X : Frame D} (δ : Mat X X) : Prop where
  deg : MDeg 1 δ
  mc : baseD δ + mul δ δ = 0
  tri : ∃ level : X.idx → ℤ, ∀ i j, level i ≤ level j → δ i j = 0

structure Object (D : DGCat) extends Frame D where
  δ : Mat toFrame toFrame
  good : Good δ

/-- Matrices between twisted objects. -/
abbrev Arr (A B : Object D) := Mat A.toFrame B.toFrame

/-- Differential on degree n. -/
def diff (A B : Object D) (n : ℤ) (f : Arr A B) : Arr A B :=
  baseD f + mul B.δ f - sign n • mul f A.δ

/-- Predicate for zero-cycles. -/
def Closed (A B : Object D) (f : Arr A B) : Prop :=
  MDeg 0 f ∧ baseD f + mul B.δ f = mul f A.δ

theorem good_iff {δ : Mat X X} : Good δ ↔
    (∀ i j, Deg (1 + X.shift j - X.shift i) (δ i j)) ∧
    (∀ i j, sign (X.shift j) • (D.hom _ _).d (δ i j) +
      ∑ k, D.comp (δ k j) (δ i k) = 0) ∧
    ∃ level : X.idx → ℤ, ∀ i j, level i ≤ level j → δ i j = 0 := by
  constructor
  · rintro ⟨d,h,t⟩
    exact ⟨d, fun i j => congrFun (congrFun h i) j, t⟩
  · rintro ⟨d,h,t⟩
    exact ⟨d, funext (fun i => funext (h i)), t⟩

theorem good_zero (X : Frame D) : Good (0 : Mat X X) := by
  rw [good_iff]
  refine ⟨by simp, by simp, fun _ => 0, by simp⟩

@[instance_reducible] def Frame.trivial (X : Frame D) : Object D := ⟨X, 0, good_zero _⟩

@[instance_reducible] def zero (D : DGCat) : Object D :=
  Frame.trivial ⟨.zero, Empty.elim, Empty.elim⟩

@[instance_reducible] def single (D : DGCat) (a : D.Obj) : Object D :=
  Frame.trivial ⟨.one, fun _ => a, fun _ => 0⟩

/-! ## Applying strict dg functors -/

variable {E : DGCat.{v}} (F : Strict D E)

@[instance_reducible] def mapFrame (X : Frame D) : Frame E :=
  ⟨X.idx, F.obj ∘ X.term, X.shift⟩

def map : Mat X Y →ₗ[ℚ] Mat (mapFrame F X) (mapFrame F Y) where
  toFun f i j := F.map (f i j)
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

theorem MDeg.map {n} {f : Mat X Y} (h : MDeg n f) : MDeg n (tw.map F f) :=
  fun i j => F.map.deg (h i j)

theorem mapMul (g : Mat Y Z) (f : Mat X Y) :
    map F (mul g f) = mul (map F g) (map F f) := by
  funext i k
  exact (map_sum F.map.val (fun _ => _) _).trans
    (Finset.sum_congr rfl (fun _ _ => F.map_comp _ _))

theorem mapBaseD (f : Mat X Y) : map F (baseD f) = baseD (map F f) := by
  funext i j
  change F.map.val (sign _ • _) = _
  rw [map_smul]
  exact congrArg (sign (Y.shift j) • ·) (F.map.d _).symm

theorem mapIdent (X : Frame D) : map F (ident X) = ident (mapFrame F X) := by
  funext i j
  change F.map.val (ident X i j) = _
  by_cases h : i = j
  · subst i; rw [ident_diag, ident_diag]; exact F.map_id _
  · rw [ident_off _ h, ident_off X h, map_zero]

theorem Good.map {δ : Mat X X} (h : Good δ) : Good (tw.map F δ) where
  deg := h.deg.map F
  mc := by rw [← mapBaseD, ← mapMul, ← map_add, h.mc, map_zero]
  tri := by
    obtain ⟨l,p⟩ := h.tri
    refine ⟨l, fun i j e => ?_⟩
    change F.map.val _ = 0
    rw [p i j e, map_zero]

@[instance_reducible] def mapObj (A : Object D) : Object E :=
  ⟨_, _, A.good.map F⟩

theorem mapDiff (A B : Object D) (n) (f : Arr A B) :
    map F (diff A B n f) = diff (mapObj F A) (mapObj F B) n (map F f) := by
  rw [diff, map_sub, map_add, map_smul, mapBaseD, mapMul, mapMul]
  rfl

end OAI.NumberTheory.Langlands.DG.tw
