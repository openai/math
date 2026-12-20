module
public import OAI.NumberTheory.BSD.C04.Cells.RepAPI
public import OAI.NumberTheory.BSD.C04.Layout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter HeckeWeil.AR C04

/-- The representation, used with an invertible priced `J`, at width ≥ `B.m`, and
provided the tint field is in `K`. -/
def down {C s K} (H : Hub C s K) {X : Coord s} {α : Type} [Fintype α]
    {a : α → ℝ} (l : Layout X a) (w : ℝ) (B : Box) (c : Tint) (J : Tbl X X ℂ) :
    DownRep B.h a (H.T X w).Cut :=
  Classical.epsilon fun D => ∀ t, H.Represents B c (D.cut t) (l.ann J t)

class DownAPI : Prop where
  down_repr {C s K} (H : Hub C s K) {X : Coord s} {α : Type} [Fintype α]
      {a : α → ℝ} (l : Layout X a) {w} {B : Box} {c : Tint} {J : Tbl X X ℂ}
      (hw : B.m ≤ w) (hc : c.F ≤ K)
      (hj : ∀ᶠ n in divF, Function.Injective (J n).mulVec)
      (hp : ∃ t, J.Price K t)
      (D : LowerSet (Age α)) :
    H.Represents B c ((H.down l w B c J).cut D) (l.ann J D)
  cost_down {C s K} (H : Hub C s K) {X : Coord s} {α : Type} [Fintype α]
      {a : α → ℝ} (l : Layout X a) {w} {B : Box} {c : Tint} {J : Tbl X X ℂ}
      (hw : B.m ≤ w) (hc : c.F ≤ K)
      (hj : ∀ᶠ n in divF, Function.Injective (J n).mulVec)
      (hp : ∃ t, J.Price K t)
      (hC : 0 ≤ C)
      {u t : ℝ} (hu : 0 < u)
      (D : LowerSet (Age α)) (hd : ∀ x ∈ D, x ∈ ageBox B.h a → x.1 ≤ u)
      (hm : ∃ M : Tbl X X ℂ, M.Price K t ∧
        ∀ v ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ i, (v, l.y n i) ∈ D → ∀ j, M n i j = J n i j) :
    H.cost ((H.down l w B c J).cut D) ≤
      ↑(len ((H.down l w B c J).cut D) *
        (B.band.avg * (w + t + Box.tax ⟨B.band, u, hu⟩ C c.F)) : ℝ)

export DownAPI (down_repr cost_down)

variable [DownAPI] {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)
  {X : Coord s} {α : Type} [Fintype α] {a : α → ℝ}
  (l : Layout X a) {w : ℝ} {B : Box} {c : Tint} {J : Tbl X X ℂ}
  (hw : B.m ≤ w) (hc : c.F ≤ K)
  (hj : ∀ᶠ n in divF, Function.Injective (J n).mulVec)

include hw hc hj

lemma down_cut_top [RepAPI] (hp : ∃ t, J.Price K t) :
    (H.down l w B c J).cut ⊤ = H.cell X w B c := by
  refine (H.down_repr l hw hc hj hp ⊤).eq ((H.represents_cell X hc hw).congr ?_)
  intro u _
  filter_upwards [hj] with n hn
  intro x
  constructor
  · rintro rfl i _
    simp
  · intro h
    apply hn
    rw [Matrix.mulVec_zero]
    exact funext fun i => h i trivial

lemma cost_down' (hC : 0 ≤ C) {t : ℝ} (hp : J.Price K t)
    (D : LowerSet (Age α)) :
    H.cost ((H.down l w B c J).cut D) ≤
      ↑(len ((H.down l w B c J).cut D) *
        (B.band.avg * (w + t + B.tax C c.F)) : ℝ) :=
  H.cost_down l hw hc hj ⟨_,hp⟩ hC B.pos D (fun _ _ h => h.1.2.le)
    ⟨J, hp, fun _ _ => .of_forall fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.BSD.C02.Hub
