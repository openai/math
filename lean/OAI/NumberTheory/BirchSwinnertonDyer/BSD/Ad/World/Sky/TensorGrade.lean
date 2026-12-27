module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Project

/-! # Tensorization of grading, using D5 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad





open CAT _root_.Filter Filter Topology
namespace World.Sky

variable {S : World}
variable {Q K R L : Type} [Finite Q] [Finite K] [Finite R] [Finite L]
  [Nonempty Q] [Nonempty K] [Nonempty R] [Nonempty L]

private theorem phase_eq (x : S.Sky (Q × K)) (t : ℝ) :
    x.phaseGrade t =
      let v := (S.lamp Prod.fst).flow x t
      WithLp.toLp 2 (v.part₁.shift (-t), v.part₂) :=
  phaseGrade_of _ _ _ _ (fun _ _ => by rw [ten_parts]; exact (nearest_project _).dist_le ⟨_,_,rfl⟩)

theorem phase_congr {x : S.Sky (Q × K)} {y : S.Sky (R × L)}
    {q : Q ≃ R} {k : K ≃ L} {t : ℝ}
    (ht : (S.lamp Prod.fst).flow y t = q.prodCongr k ◂ₛ (S.lamp Prod.fst).flow x t) :
    (y.phaseGrade t).fst = q ◂ₛ (x.phaseGrade t).fst ∧
    (y.phaseGrade t).snd = k ◂ₛ (x.phaseGrade t).snd := by
  simp only [phase_eq,ht,(parts_prodCongr ..).1,(parts_prodCongr ..).2]
  exact ⟨(perm_shift ..).symm,rfl⟩


theorem phase_prod (x : S.Sky (Q × K)) (y : S.Sky (R × L)) (t : ℝ) :
    let p := (Equiv.prodProdProdComm .. ◂ₛ (x ⊗ₛ y)).phaseGrade t
    p.fst = (x.phaseGrade t).fst ⊗ₛ (y.phaseGrade t).fst ∧
    p.snd = (x.phaseGrade t).snd ⊗ₛ (y.phaseGrade t).snd := by
  simp only [phase_eq]
  rw [← perm_flow_pre, show (fun a : (Q × K) × (R × L) =>
    (Equiv.prodProdProdComm Q K R L a).1) = Prod.map Prod.fst Prod.fst from rfl,
    flow_prod,(parts_braid ..).1,(parts_braid ..).2, shift_ten]
  exact ⟨rfl,rfl⟩

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

theorem grade_congr_flow {x : S.Sky X} {y : S.Sky Y}
    {e : X ≃ Q × K} {d : Y ≃ R × L} {q : Q ≃ R} {k : K ≃ L}
    (h : ∀ᶠ t in atTop, (S.lamp Prod.fst).flow (d ◂ₛ y) t =
      q.prodCongr k ◂ₛ (S.lamp Prod.fst).flow (e ◂ₛ x) t) :
    y.head d = q ◂ₛ x.head e ∧ y.tail d = k ◂ₛ x.tail e :=
  ⟨tendsto_nhds_unique_of_eventuallyEq (y.tendsto_phase_head d)
    (((isometry_perm q).continuous.tendsto _).comp (x.tendsto_phase_head e))
    (h.mono fun _ ht => (phase_congr ht).1),
   tendsto_nhds_unique_of_eventuallyEq (y.tendsto_phase_tail d)

    (((isometry_perm k).continuous.tendsto _).comp (x.tendsto_phase_tail e))
    (h.mono fun _ ht => (phase_congr ht).2)⟩

theorem grade_congr {x : S.Sky X} {y : S.Sky Y}
    {e : X ≃ Q × K} {d : Y ≃ R × L} {q : Q ≃ R} {k : K ≃ L}
    (h : d ◂ₛ y = q.prodCongr k ◂ₛ e ◂ₛ x) :
    y.head d = q ◂ₛ x.head e ∧ y.tail d = k ◂ₛ x.tail e := by
  apply grade_congr_flow
  refine Eventually.of_forall fun t => ?_
  rw [h,← perm_flow_pre,
    S.lamp_congr (f:=fun a => (q.prodCongr k a).1) (g:=Prod.fst) (by simp)]

theorem tendsto_ten {ι : Type*} {l : Filter ι}
    {x : ι → S.Sky X} {y : ι → S.Sky Y} {a : S.Sky X} {b : S.Sky Y}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => x i ⊗ₛ y i) l (𝓝 (a ⊗ₛ b)) :=
  ((continuous_ten continuous_fst continuous_snd).tendsto (a,b)).comp (hx.prodMk_nhds hy)

variable (x : S.Sky X) (y : S.Sky Y)
  (e : X ≃ Q × K) (d : Y ≃ R × L)

theorem grade_ten :
    let p := (e.prodCongr d).trans (Equiv.prodProdProdComm ..)
    (x ⊗ₛ y).head p = x.head e ⊗ₛ y.head d ∧
    (x ⊗ₛ y).tail p = x.tail e ⊗ₛ y.tail d := by
  dsimp only
  constructor
  · refine tendsto_nhds_unique_of_eventuallyEq (tendsto_phase_head ..)
      (tendsto_ten (x.tendsto_phase_head e) (y.tendsto_phase_head d))
      (Eventually.of_forall fun t => ?_)
    rw [perm_trans,perm_prodCongr]
    exact (phase_prod ..).1
  · refine tendsto_nhds_unique_of_eventuallyEq (tendsto_phase_tail ..)
      (tendsto_ten (x.tendsto_phase_tail e) (y.tendsto_phase_tail d))
      (Eventually.of_forall fun t => ?_)
    rw [perm_trans,perm_prodCongr]
    exact (phase_prod ..).2

theorem grade_ten_of
    {A B V : Type} [Finite A] [Finite B] [Finite V] [Nonempty A] [Nonempty B] [Nonempty V]
    {v : S.Sky V} {f : V ≃ A × B} {r : Q × R ≃ A} {s : K × L ≃ B}
    (h : f ◂ₛ v = r.prodCongr s ◂ₛ Equiv.prodProdProdComm .. ◂ₛ
      ((e ◂ₛ x) ⊗ₛ (d ◂ₛ y))) :
    v.head f = r ◂ₛ (x.head e ⊗ₛ y.head d) ∧
    v.tail f = s ◂ₛ (x.tail e ⊗ₛ y.tail d) := by
  rw [← (grade_ten x y e d).1, ← (grade_ten x y e d).2]
  apply grade_congr
  rw [perm_trans,perm_prodCongr,h]

theorem head_ten :
    (x ⊗ₛ y).head ((e.prodCongr d).trans (Equiv.prodProdProdComm ..)) =
      x.head e ⊗ₛ y.head d := (grade_ten ..).1

theorem tail_ten :
    (x ⊗ₛ y).tail ((e.prodCongr d).trans (Equiv.prodProdProdComm ..)) =
      x.tail e ⊗ₛ y.tail d := (grade_ten ..).2

theorem head_prodCongr (q : Q ≃ R) (k : K ≃ L) :
    x.head (e.trans (q.prodCongr k)) = q ◂ₛ x.head e :=
  (grade_congr (perm_trans ..)).1

theorem tail_prodCongr (q : Q ≃ R) (k : K ≃ L) :
    x.tail (e.trans (q.prodCongr k)) = k ◂ₛ x.tail e :=
  (grade_congr (perm_trans ..)).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
