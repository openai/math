module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG.Construction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilData.LineData

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.PencilBG
open Common LineBundle Module Filter
open scoped PowerSeries

variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch} {x y : L.Section}
variable {G : Type}
local notation "𝕂" => AlgebraicClosure ℚ


theorem degree_one_zero {s : L.Section} (hs : s ≠ 0) (hd : L.degree = 1) :
    ∃ q : X.pts 𝕂, s.order q = 1 ∧ ∀ p, s.app p = 0 → p = q := by
  rw [Section.degree_eq_zeroCount hs] at hd
  obtain ⟨q,hq⟩ := (Finsupp.sum_eq_one_iff s.zeros).mp (show s.zeroCount = 1 by exact_mod_cast hd)
  refine ⟨q,by simp [s.order_eq_zeros hs, hq], ?_⟩
  intro p hp
  by_contra hne
  rw [← Section.one_le_order_iff, s.order_eq_zeros hs, hq,
    Finsupp.single_eq_of_ne hne, Nat.cast_zero] at hp
  simp at hp

theorem line_charts (h : Pair x y) (hd : L.degree = 1) :
    ∃ D : Charts h, (∀ p, h.label p = D.pt p) ∧ ∀ p, D.index p = 1 := by
  have hi : Function.Injective h.label := by
    intro p q e
    obtain ⟨_,_,hz⟩ := degree_one_zero (h.test_ne (h.label q)) hd
    exact (hz _ ((h.label_iff ..).mp e)).trans (hz _ ((h.label_iff ..).mp rfl)).symm
  obtain ⟨D,e⟩ := charts h (Equiv.ofBijective _ ⟨hi,h.label_surj⟩)
  refine ⟨D,fun p => by rw [e]; rfl, fun p => ?_⟩
  obtain ⟨q,ho,hz⟩ := degree_one_zero (h.test_ne (h.label p)) hd
  obtain rfl := hz _ ((h.label_iff ..).mp rfl)
  rw [D.order] at ho
  exact_mod_cast ho


theorem degree_one_geo (h : Pair x y) (hd : L.degree = 1) :
    ∃ A : GPencilData X L x y, A.P.toPencilData = PencilData.projectiveLine := by
  classical
  obtain ⟨D,hl,hi⟩ := line_charts h hd
  have hc : (Fintype.card Unit : ℤ) = L.degree := by simp [hd]
  obtain ⟨P⟩ := profile_exists h hc
  have hu := (P.zero _).mpr (Eq.refl P.unit)
  obtain ⟨B,hb,_⟩ := P.basis_exists h (S := fun _ => Set.univ)
    (fun _ => Submodule.span_univ) trivial (by intros; trivial)
  let A := B.geo D hc hb (Or.inl rfl)
  suffices hA : A.P.toPencilData = PencilData.projectiveLine from
    ⟨⟨A,A.canonical_line hA⟩,hA⟩
  change B.data D = _
  unfold Profile.BasisData.data PencilData.projectiveLine
  congr 1
  · exact funext fun _ => hu
  · funext g j
    let m := P.init P.unit (n := P.start P.unit + P.start P.unit) (by omega)
    have he : (B.s g).gmul (B.s j) = B.b _ m := by
      change (B.s P.unit).gmul (B.s P.unit) = _
      rw [B.eq, Profile.mono_init]
      exact Section.ext_read (by intros; simp [B.read_unit])
    rw [he, Profile.BasisData.code, Basis.repr_self, Finsupp.embDomain_single]
    rfl
  · funext i g
    exact B.read_unit ⟨_,D.e _⟩
  · funext i
    rw [D.x_eq, hl, hi, Equiv.apply_symm_apply]
    cases i <;> simp [xval]
  · funext i
    rw [D.y_eq, hl, hi, Equiv.apply_symm_apply]
    cases i <;> simp [yval]

open PS PLine

abbrev lineCurve : Curve 𝕂 := ⟨PLine 𝕂, inferInstance⟩

theorem line_degree : (hyperplane 𝕂 Bool).degree = 1 := by
  classical
  have he := order_center (K := 𝕂) false
  have hx : PS.coord 𝕂 false ≠ 0 := by
    intro e
    simp [e] at he
  rw [Section.degree_eq_zeroCount hx, Section.zeroCount]
  rw [Finsupp.sum_eq_single (std true 0) _ (by intros; rfl)]
  · rw [Section.order_eq_zeros hx] at he
    exact_mod_cast he
  · intro p _ hp
    have ez := order_else false hp
    rw [Section.order_eq_zeros hx] at ez
    exact_mod_cast ez

theorem line_pair : Pair (X := lineCurve) (PS.coord 𝕂 false) (PS.coord 𝕂 true) := by
  refine ⟨by rw [line_degree]; decide, fun p => ?_⟩
  by_cases hp : (PS.coord 𝕂 false).app p = 0
  · right
    rw [Ne,coord_eq_zero, (coord_eq_zero false _).mp hp]
    intro e
    simpa using (std_eq_flip true (0 : 𝕂) 0).mp e
  · exact Or.inl hp

theorem line_geo :
    ∃ A : GPencilData lineCurve _ (PS.coord 𝕂 false) (PS.coord 𝕂 true),
      A.P.toPencilData = PencilData.projectiveLine :=
  degree_one_geo line_pair line_degree

end BSD.P2.PencilBG

namespace BSD.P2.PencilData

theorem projectiveLine_good : projectiveLine.Good := by
  obtain ⟨A,h⟩ := PencilBG.line_geo
  exact h ▸ A.P.good

end BSD.P2.PencilData

end OAI.NumberTheory.BirchSwinnertonDyer
