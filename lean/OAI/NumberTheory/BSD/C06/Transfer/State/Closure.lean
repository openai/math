module

public import OAI.NumberTheory.BSD.C06.Transfer.State.Regular
public import OAI.NumberTheory.BSD.C04.Stab.MeetGap
import OAI.NumberTheory.BSD.C04.Wall.Ray
import OAI.NumberTheory.BSD.Cat.SeedPair
import OAI.NumberTheory.BSD.Cat.Sq

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.AddSeed HeckeWeil.AR

variable {N : Stage} [N.Tensor] {C : Stage}
  {ι : Type} [Finite ι]

private def both {S : AddSeed} {x y z : S.Obj} (f : x ⟶ₚ z) (g : y ⟶ₚ z) :
    S.prod y x ⟶ₚ z :=
  g ∘ₚ S.fst _ _ - f ∘ₚ S.snd _ _


private theorem range_both {S : AddSeed} (M : S.Model C)
    {x y z : S.Obj} (f : x ⟶ₚ z) (g : y ⟶ₚ z) :
    (M.map (both f g)).range = (M.map f).range ⊔ (M.map g).range := by
  rw [both, M.map_sub, M.map_comp, M.map_comp]
  ext z
  rw [Hom.mem_range, Cut.mem_sup]
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨_, Cut.neg_mem _ ((M.map f).range_mem (M.map (S.snd y x) u)),
      _, (M.map g).range_mem (M.map (S.fst y x) u), ?_⟩
    rw [add_comm, ← sub_eq_add_neg]; rfl
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨u,rfl⟩ := Hom.mem_range.mp ha
    obtain ⟨v,rfl⟩ := Hom.mem_range.mp hb
    obtain ⟨w,hw⟩ := (M.prodIso y x).surjective (v,-u)
    rw [Model.prodIso_apply] at hw
    obtain ⟨hw₁,hw₂⟩ := Prod.mk.inj hw
    exact ⟨w, by rw [Hom.sub_apply, Hom.comp_apply, Hom.comp_apply, hw₁, hw₂, map_neg,
      sub_neg_eq_add, add_comm]⟩

variable (P : Shape N) (M : P.S.Model C)

@[implicit_reducible]
private def op (p : WallPos ι ℚ) := (P.rep M).wall ι p

private theorem deg (p : WallPos ι ℚ) : (op P M p).deg = WallPos.weight p :=
  (TileRep.wall _ _).deg _


section

variable (A : Herm ι ℚ) (p q r : WallPos ι ℚ)

private def oneWall :=
  P.genMap (Tile.wall p (sub_add_cancel A _))

private def twoWall :=
  both (oneWall P A p) (oneWall P A q)

private def threeWall :=
  both (twoWall P A p q) (oneWall P A r)

private theorem range_one : (M.map (oneWall P A p)).range = (op P M p).range A :=
  congrArg Hom.range ((P.rep M).wall_run p (sub_add_cancel A _)).symm

private theorem range_two : (M.map (twoWall P A p q)).range =
    (op P M p).range A ⊔ (op P M q).range A := by
  rw [twoWall, range_both, range_one, range_one]

private theorem rank_le :
    (M.map (twoWall P A p q)).rk ≤ (M.map (threeWall P A p q r)).rk := by
  rw [Hom.rk_eq, Hom.rk_eq, threeWall, range_both]
  exact len_mono le_sup_left


private theorem cover_iff :
    (op P M p).Cover (op P M q) A ↔ Function.Surjective (M.map (twoWall P A p q)) := by
  rw [← Hom.range_eq_top, range_two]; rfl

private def contains : Prop :=
  (op P M r).range A ≤ (op P M p).range A ⊔ (op P M q).range A

private theorem rank_eq (h : contains P M A p q r) :
    (M.map (threeWall P A p q r)).rk = (M.map (twoWall P A p q)).rk := by
  rw [Hom.rk_eq, Hom.rk_eq, threeWall, range_both, range_two, range_one,
    sup_eq_left.mpr h]

private theorem of_rank_eq [C.Strict]
    (h : (M.map (threeWall P A p q r)).rk = (M.map (twoWall P A p q)).rk) :
    contains P M A p q r := by
  rw [Hom.rk_eq, Hom.rk_eq, threeWall, range_both, range_two, range_one] at h
  exact sup_eq_left.mp (eq_of_len_eq le_sup_left h.symm).symm

end


private theorem triangle_of {I : Type*} {E : I → Stage} {L : ∀ i, P.S.Model (E i)}
    (h : ∀ i, (P.rep (L i)).Triangle)
    (htrans : ∀ {ι : Type} [Finite ι] (A : Herm ι ℚ) p q r,
      (∀ i, contains P (L i) A p q r) → contains P M A p q r) :
    (P.rep M).Triangle := by
  intro ι _ A y z hyz hy hz j s t hs hs' ht ht'
  have hs (i) := h i ι A hyz hy hz j s t hs hs' ht ht'
  exact ⟨htrans A _ _ _ (fun i => (hs i).1), htrans A _ _ _ (fun i => (hs i).2)⟩


/-! ## Determined by rank equations -/

variable {P M} {D : Calibration P}

/-- It suffices to check the homogeneous binomial rank equations of
a family of regular models. -/
theorem Regular.of_rank [C.Strict] {I : Type*} {E : I → Stage}
    {L : ∀ i, P.S.Model (E i)}
    (h : ∀ i, Regular D (L i))
    (hr : ∀ {x y z w : P.S.Obj} (f : x ⟶ₚ y) (g : z ⟶ₚ w) (r : ℝ),
      (∀ i, ((L i).map f).rk = ((L i).map g).rk * r) →
      (M.map f).rk = (M.map g).rk * r) : Regular D M := by
  have eq {x y z w : P.S.Obj} (f : x ⟶ₚ y) (g : z ⟶ₚ w) :=
    hr f g 1
  simp only [mul_one] at eq

  have surj {x y : P.S.Obj} (f : x ⟶ₚ y)
      (hf : ∀ i, Function.Surjective ((L i).map f)) : Function.Surjective (M.map f) := by
    have k := eq f (P.S.id y)
    simp only [Model.map_id, Hom.rk_id] at k
    exact Hom.rk_eq_tgt.mp (k fun i => Hom.rk_of_surjective (hf i))
  refine {
    right := fun x => ⟨fun f => hr _ _ _ (fun i => ((h i).right x).rk f)⟩
    triangle := triangle_of P M (fun i => (h i).triangle) fun A p q r hc =>
      of_rank_eq P M A p q r (eq _ _ (fun i => rank_eq _ _ _ _ _ _ (hc i)))
    coeff_rank := fun φ => ?_
    cover := fun ι _ a b hab A s t hA =>
      (cover_iff P M A _ _).mpr (surj _ fun i => (cover_iff P (L i) A _ _).mp
        ((h i).cover ι hab A s t hA))
  }
  have k := hr (P.map (Tile.unit ℚ).id φ) (P.S.id P.S.unit) φ.rk
  simp only [Model.map_id, Hom.rk_id] at k
  exact k (fun i => (h i).coeff_rank φ)


/-! ## Conditioning preserves cover -/

private theorem run_map (P : Shape N) (M : P.S.Model C) (p : WallPos ι ℚ)
    {A B} (h : A + WallPos.weight p = B) :
    (op P M p).run A B = M.map (P.genMap (Tile.wall p h)) :=
  (P.rep M).wall_run p h

/-- A seed syzygy for two walls in a cover case. -/
private theorem exists_short (A : Herm ι ℚ) (p q : WallPos ι ℚ)
    (hl : (op P M p).Lex (op P M q))
    (hc : (op P M p).Cover (op P M q) A) :
    ∃ (x : P.S.Obj) (f : x ⟶ₚ _), (M.map f).Short (M.map (twoWall P A p q)) := by
  let B := A - WallPos.weight q
  let E := A - WallPos.weight p
  let Z := B - WallPos.weight p
  have hz : Z + WallPos.weight p = B := sub_add_cancel _ _
  have hz' : Z + WallPos.weight q = E := by
    unfold Z B; rw [sub_right_comm, sub_add_cancel]
  have hs := (hl.short_iff
    (show Z + (op P M p).deg = B from (deg P M p).symm ▸ hz)
    (show Z + (op P M q).deg = E by rw [deg]; exact hz')
    (show B + (op P M q).deg = A by rw [deg]; exact sub_add_cancel _ _)).mpr hc
  refine ⟨_, P.S.pair (P.genMap (Tile.wall p hz)) (P.genMap (Tile.wall q hz')),
    Sq.short (Sq.hinv (t := .refl _) (b := M.prodIso _ _) ?_)
      (Sq.hinv (b := .refl _) ?_) hs⟩

  · constructor
    rw [GOp.pair, run_map P M p hz, run_map P M q hz']
    exact (Hom.ext (M.prodIso_map_pair _ _)).symm
  · constructor
    rw [twoWall, both, M.map_sub, M.map_comp, M.map_comp, GOp.boundary,
      run_map P M p (show E + WallPos.weight p = A from sub_add_cancel _ _),
      run_map P M q (show B + WallPos.weight q = A from sub_add_cancel _ _)]
    rfl


variable [C.Strict]

theorem Regular.valid_window (h : Regular D M) (hp : 0 < M.mass)
    {d : P.S.Obj} {B : Cell d} {L : P.S.Model C} (w : B.Window M L) :
    (P.rep L).Valid L.mass := by
  apply Calibration.valid (h.window w)
  intro ι _ a b hab A s t hA
  let p := WallPos.single a s
  let q := WallPos.single b t
  obtain ⟨x,f,hx⟩ := exists_short A p q ((h.valid.sys ι).lex hab s t) (h.cover ι hab A s t hA)
  exact (cover_iff P L A p q).mpr (h.short hp w hx).surjective


/-! ## Triangle and the wall meet formula -/

private def wallMass (A : Herm ι ℚ) (p : WallPos ι ℚ) : ℝ :=
  algebraMap ℚ ℝ (A - WallPos.weight p).delta

private def twoWallMass (A : Herm ι ℚ) (p q : WallPos ι ℚ) : ℝ :=
  wallMass A p + wallMass A q - wallMass A (p ⊔ q)

private theorem len_wall {c : ℝ} (v : (P.rep M).Valid c)
    (A : Herm ι ℚ) (p : WallPos ι ℚ) :
    len ((op P M p).range A) = c * wallMass A p := by
  have hd : A - WallPos.weight p + (op P M p).deg = A := by
    rw [deg, sub_add_cancel]
  rw [GOp.range_eq _ hd]
  exact (Hom.rk_of_injective ((v.sys ι).mono p hd)).trans (v.vol _)


variable [WallMeetGap]

private theorem rank_two {c : ℝ} (v : (P.rep M).Valid c)
    (A : Herm ι ℚ) (p q : WallPos ι ℚ) :
    (M.map (twoWall P A p q)).rk = c * twoWallMass A p q := by
  have hm : (op P M (p ⊔ q)).range A = (op P M p).range A ⊓ (op P M q).range A :=
    (v.sys ι).range_sup ..
  rw [Hom.rk_eq, range_two, twoWallMass, mul_sub, mul_add,
    ← len_wall v, ← len_wall v, ← len_wall v, hm, ← len_val, add_sub_cancel_left]

theorem Regular.regular_window (h : Regular D M) (hp : 0 < M.mass)
    {d : P.S.Obj} {B : Cell d} {L : P.S.Model C} (w : B.Window M L) :
    Regular D L where
  toConsistent := h.window w
  cover := (h.valid_window hp w).cover
  coeff_rank := h.coeff_rank_window hp w
  triangle := by
    refine triangle_of P L (L := fun _ : Unit => M) (fun _ => h.triangle) ?_
    intro ι _ A p q r hc
    apply of_rank_eq
    rw [rank_two (h.valid_window hp w), Model.mass_window w, ← w.grank]
    refine h.sandwich_rk (D.nonneg d) _ _ ?_ ?_ B
    · exact le_of_eq ((rank_eq P M A p q r (hc ())).trans (rank_two h.valid A p q))
    · intro E
      rw [← Model.mass_grade,
        ← rank_two (h.valid_window hp (E.window M))]
      exact rank_le P (E.grade M) A p q r


theorem Regular.regular_grade (h : Regular D M) (hp : 0 < M.mass) {d : P.S.Obj} (A : Cell d) :
    Regular D (A.grade M) :=
  h.regular_window hp (A.window M)

end OAI.NumberTheory.BSD.Transfer
