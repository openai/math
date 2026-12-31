module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Table
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.RowLaws

/-! From strict modeled families back to pencils. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open ED
open scoped Ac

/-- Scalars on a category, indexed as in Target. -/
abbrev Pigment (G : Ac) := K0 → (X : G) → Mor X X

variable {G : Ac} {J : Type}

/-- Exact target on an abelian category. -/
def gallery [Abel G] (s : Pigment G) : Target G where
  scalar := s
  short := ShortExactA

/-- Good scalar action. -/
structure Tints (s : Pigment G) : Prop where
  add : ∀ a b X, s (a+b) X = s a X + s b X
  mul : ∀ a b X, s (a*b) X = s a X ≫ₐ s b X
  one : ∀ X, s 1 X = aid X
  natural : ∀ a {X Y} (f : Mor X Y), s a X ≫ₐ f = f ≫ₐ s a Y

/-- Good scalar action on models. -/
structure Atelier.Tints [Abel G] (S : Atelier G J) (s : Pigment G) : Prop extends Down.Tints s where
  good (a) {X} (x : S.M X) : S.Sound x x (s a X)

theorem Tints.effective [Abel G] {s : Pigment G} (h : Tints s) : (gallery s).Effective where
  scalar_add := h.add
  scalar_mul := h.mul
  scalar_one := h.one
  natural := h.natural
  realization := ⟨{
    cat := G
    j := .id G
    bijective := fun _ _ => Function.bijective_id
    short_iff := fun _ _ => .rfl
    retract := fun _ _ _ => ⟨_, .intro (.refl _)⟩
    ext_or_ker := .inl fun _ _ _ => ⟨_, .intro (.refl _)⟩ }⟩

variable [Division] {d : Type} [Fintype d]

/-- Linear functor and strict pencil equations (all squares). -/
structure Sketches (T : Target G) (A : Diagram d G) : Prop where
  id (W) : A.map (Division.id W) = aid _
  comp {W V U} (f : Division.Arrow W V) (g : Division.Arrow V U) :
    A.map (Division.comp f g) = A.map f ≫ₐ A.map g
  add {W V} (f g : Division.Arrow W V) : A.map (f + g) = A.map f + A.map g
  scalar (W a) : A.map (a • Division.id W) = T.scalar a (A W)
  short (W u) : T.short (pinc A W u) (pquo A (W + twice u) u)

theorem Sketches.pencil [Division.Laws] {T : Target G} {A : Diagram d G} (h : Sketches T A) :
    IsPencil T Set.univ A where
  domain := ⟨Set.univ_nonempty, fun _ _ _ _ => trivial⟩
  id := fun W _ => h.id W
  comp := by intros; apply h.comp
  add := by intros; apply h.add
  scalar := fun W _ a => h.scalar W a
  pencil := by
    classical
    intro W _ i
    have k := h.short W (Pi.single i 1)
    simp only [pinc, pquo, i₀, i₁, Division.sqS_single, Division.sqT_single] at k
    -- cast movement; commute proof
    let P (V : Width d) (e : axis i = V) :=
      let m (U : Width d) (f : Division.Arrow U (U + axis i)) :=
        A.map (Division.castArrow rfl (congrArg (U + ·) e) f)
      T.short (bip.lift (m W (Division.s W i)) (m W (Division.t W i)))
        (bip.desc (-(m (W + V) (Division.t _ i))) (m (W + V) (Division.s _ i)))
    have aux (V) (e) : P V e → P (axis i) rfl := by cases e; exact fun x => x
    exact aux _ (twice_single i).symm k

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
