module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Cells
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Premium

/-!
Matching the raw layout formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Finite L] [Helpers]

private lemma place {c : LocalScene p N} {A B A' B' : Bundle c.s}
    {T U : Tag N} {f : Entries (QpBar p) L A B T} {g : Entries (QpBar p) L A' B' U}
    (hf : Valid (localBudget c.frame p) A B T f) (i : Iso A A') (j : Iso B B') (e : U.Val ≃ T.Val)
    (fmt : ∀ x u v, U.fmt.eqAt x u v ↔ T.fmt.eqAt x (e u) (e v))
    (score : ∀ u, U.score u = T.score (e u))
    (he : ∀ l u k b a, f l (e u) k b a = g l u k (j.row k b) (i.row k a)) :
    c.reader.read A' B' U g = c.reader.read A B T f := by
  refine (Helpers.iso c.readerLaw hf i.symm j.symm e fmt score (g := g) ?_).2
  intro l u
  refine .of_forall fun k b a => ?_
  rw [he]
  simp only [Iso.symm,Equiv.apply_symm_apply]

namespace Run

variable [Fintype I] [Fintype J] [Fintype W] [Process]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

lemma cap_layout (φ u d b) :
    r.cap t a c m n u φ (x.layout d b) =
      c.frame.cap c.reader x.air noPenalty b (x.pack φ d u) := by
  let U : Stamp c.s p N L := {(x.pack φ d u) with rack := .nil}
  have hT := x.legal_pack φ d u
  have same : (x.pack φ d u).Same U :=
    ⟨x.rack_pack φ d u, .refl _, fun _ _ _ => .rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨h,e⟩ := Frame.cap_flat noPenalty b c.readerLaw x.air_valid (same.legal.mp hT) rfl
  rw [Frame.cap_same c.readerLaw _ _ x.air_valid hT same, ← e]
  exact place h
    (x.inIso φ u d b) (x.outIso φ u d b) (.refl _)
    (x.layout_fmt φ u d b)
    (x.layout_score φ u d b)
    (x.cell φ u d b)

lemma match_layouts (φ u) :
    r.raw t a c m n u φ = x.premium φ * c.D.score (0,0) id u := by
  rw [x.premium_pack,Config.raw]
  unfold Frame.quote Frame.damp
  simp only [← x.cap_layout]
  refine le_antisymm (iSup_le fun z => ?_) (iSup₂_le fun _ _ => le_iSup_of_le _ le_rfl)
  obtain ⟨d,b,rfl⟩ := x.layout_surj z
  exact le_iSup₂_of_le d b le_rfl

lemma match_zero (u) :
    r.raw t a c m n u 0 = bill c x.kit .one * c.D.score (0,0) id u := by
  rw [x.match_layouts,x.premium_zero]

lemma match_bill : r.raw t a c m n 0 0 = bill c x.kit .one := by
  rw [x.match_zero,mul_comm]
  obtain ⟨w,hw⟩ := x.hr.zero_mem
  have hs : slate (a.site (r.w w)) id ⊆ x.core.stock := by
    rw [x.stock]
    exact fun _ he => Set.mem_iUnion.mpr ⟨w,he⟩
  rw [hw,Apt.site_zero] at hs
  exact bill_record_mul x.kit_good Stamp.legal_one
    ((Kit.control_slate hs).extend ((x.core_station 0).trans x.station_kit))

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
