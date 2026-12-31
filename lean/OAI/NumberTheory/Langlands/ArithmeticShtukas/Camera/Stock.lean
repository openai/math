module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Wash
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat
import OAI.NumberTheory.Langlands.Price.Display

/-! # Stock setup -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {G : Sweep.Grid} {X Y : RatSlot}

lemma lensBdd
    {b} (box : Y.Boxes G.d b)
    {D : X.Act ⥤ Y.Act} {F : X.Coef ⥤ Y.Coef}
    (d : (X.P I).Display (Y.P I) D)
    (f : X.Q.Display Y.Q F)
    (ev : ∀ V, Nonempty (F.obj ((lens G X 0).obj V) ≅ (lens G Y 0).obj (D.obj V))) :
    (X.P I).MapBounded X.Q (lens G X 0) where
  mass := by
    obtain ⟨c,-,h⟩ := box.eval_cost I (G.label 0)
    refine ⟨c, fun V => ?_⟩
    rw [← f.mass, Y.Q.mass_iso (ev V).some, ← d.mass]
    exact h _
  phase := by
    let t := G.label 0
    refine ⟨max (G.d * angle I t) (G.d * (1 - angle I t)), ?_, ?_⟩
    · intro p V hi q l
      have h := box.eval_ge t (d.ge_iff.mpr hi)
      exact f.high_iff.mp (Y.Q.high_iso (h (l.trans_le (sub_le_sub_left
        (le_max_left ..) p))) (ev V).some.symm)
    · intro p V lo
      have h := box.eval_low t (d.low_iff.mpr lo)
      exact X.Q.low_mono (f.low_iff.mp (Y.Q.low_iso h (ev V).some.symm))
        (add_le_add_right (le_max_right ..) _)

structure Clear (G : Sweep.Grid) (X : RatSlot) (V : X.Act) : Prop where
  cool : Cooled G X V
  band : (X.P I).Icc (-1/32) (1/32) V

lemma clear_box {b} (box : Y.Boxes G.d b)
    {D : X.Act ⥤ Y.Act} {F : X.Coef ⥤ Y.Coef}
    (d : (X.P I).Display (Y.P I) D)
    (f : X.Q.Display Y.Q F)
    {V : X.Act}
    (ev : F.obj ((lens G X 0).obj V) ≅ (lens G Y 0).obj (D.obj V))
    (pure : ∀ u, G.label 0 ≤ u → Y.Q.Icc 0 0 ((Y.Γ u).obj (D.obj V))) :
    Clear G X V where
  cool :=
    ⟨fun _ l => f.high_iff.mp (Y.Q.high_iso ((pure _ le_rfl).1 l) ev.symm),
      f.low_iff.mp (Y.Q.low_iso (pure _ le_rfl).2 ev.symm)⟩
  band := by
    have h := Sweep.high_gap box (show 0 ≤ 0 from le_rfl) (fun u l _ =>
      (pure u (by linarith)).1 (show (-1:ℝ)/64 < 0 by norm_num))
    exact ⟨fun p l => d.high_iff.mp ((Y.P _).high_mono h (by linarith)),
      d.low_iff.mp (Sweep.low_of_evals box I (G.label 0)
        (fun u hu => (pure u (by exact_mod_cast hu)).2) (by norm_num))⟩

variable {R : Route} {E : R.LastEdge} {K δ : ℝ}

lemma Clear.heart (run : Runs R 0 E K δ) (small : δ ≤ 1/32)
    {V} (c : Clear R.G (R.X 1) V) :
    ((R.X 0).P I).Ioc R.f (R.f+1) (E.S.obj V) := by
  have s := run.glove.phase 0 (Nat.zero_le _)
  exact ⟨s.ge c.band.1 (by unfold Route.f; linarith [R.base_high]),
    ((R.X 0).P I).low_mono (s.low c.band.2) (by unfold Route.f; linarith [R.base_low])⟩

structure Rations (G : Sweep.Grid) (X : RatSlot) (cells : X.Act → Prop)
    (carry : Carry X) : Prop where
  clear : ∀ V, cells V → Clear G X V
  mesh : ∀ B, carry B → (∀ U ∈ B, Dry G X U) →
    Meshed (X.P I) B (Stocked (X.P I) (IsRaw cells))
  lens : (X.P I).MapBounded X.Q (lens G X 0)

lemma Rations.cover (run : Runs R 0 E K δ) (small : δ ≤ 1/32)
    (exact : TriCat.Exact (Replay.lens R.G (R.X 1) 0))
    {cells} (r : Rations R.G (R.X 1) cells (R.carry 1)) :
    CanCover E R.f cells (R.carry 1) := by
  refine canCover_of_stocked r.mesh ⟨run.exactS, fun V v =>
    ((r.clear V v).heart run small).1, wash_of_mapBounded run.exactS ?_⟩
    ⟨exact, fun V v => (r.clear V v).cool.1 (by norm_num),
      wash_of_mapBounded exact r.lens⟩
  exact ⟨⟨_,run.glove.phase 0 (Nat.zero_le _)⟩, ⟨_,run.glove.mass 0 (Nat.zero_le _)⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
