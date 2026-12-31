module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Seat
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.FlexPack
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Piece together a match
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

/-! ## Stitching up to a common small error -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

namespace CardWarp

variable (S : WireSys W)

scoped instance [S.Complete] (X : W) : CompleteLattice (S.pred X) :=
  letI := RankMetric.rankCC_of_completeSpace (S.pred X)
  Ranked.completeLattice _

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]

scoped instance : (whole D).Complete where
  completeSpace X := (inferInstance : CompleteSpace (Sb X))

end CardWarp

open scoped CardWarp

def Stitches (S : WireSys W) [S.Complete] : Prop :=
  ∀ {I : Type} [Fintype I] {U : W} (A B : I → S.pred U) (e : I → IsoA U U),
    (∀ i, S.map (e i).hom (A i) = B i) →
      ∃ Z, S.mass Z = 1 ∧ ∃ (d : IsoA (U ⊗ₒ Z) (U ⊗ₒ Z)) (E : S.pred (U ⊗ₒ Z)),
        rk E ≤ 2 * (∑ i, rk (A i)) - rk (⨆ i, A i) - rk (⨆ i, B i) ∧
        ∀ i, S.map (d.hom - ((e i).hom ▷ₐ Z)) (S.ten.cyl Z (A i)) ≤ E

namespace FlexPack

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
variable {U Z T : D}

private lemma localize (A : Sb U) (e : IsoA U U) (a b : Mor T U) (i : Mor A.obj T)
    (ha : i ≫ₐ a = A.incl) (hb : i ≫ₐ b = A.incl ≫ₐ e.hom)
    (d : IsoA (U ⊗ₒ Z) (U ⊗ₒ Z)) :
    (d.hom - (e.hom ▷ₐ Z)).push ((whole D).ten.cyl Z A) ≤
      (((a ▷ₐ Z) ≫ₐ d.hom) - (b ▷ₐ Z)).range := by
  have h : (A.incl ▷ₐ Z) ≫ₐ (d.hom - (e.hom ▷ₐ Z)) =
      (i ▷ₐ Z) ≫ₐ (((a ▷ₐ Z) ≫ₐ d.hom) - (b ▷ₐ Z)) := by
    rw [Mor.seq_sub, Mor.seq_sub, ← Mor.seq_assoc, ← wr_seq, ← wr_seq, ← wr_seq, ha, hb]
  change (d.hom - _).push (A.incl ▷ₐ Z).range ≤ _
  rw [← Mor.range_seq, h, Mor.range_seq]
  exact Mor.push_le_range ..

variable {I : Type} [Fintype I] [LengthComplete D]

omit [Tensor D] [TensorMeasured D] in
private lemma reaches {X : I → D} {A : I → Sb U} (c : ∀ i, Mor (X i) U)
    (h : ∀ i, (c i).range = A i) :
    rk (⨆ i, A i) ≤ (len D).rk (bipro.desc c) := by
  have : (⨆ i, A i) ≤ (bipro.desc c).range := by
    refine iSup_le fun i => ?_
    rw [← h i, ← bipro.incl_desc c i, Mor.range_seq]
    exact Mor.push_le_range ..
  exact rk_mono this

lemma stitch (h : FlexPack D) : Stitches (whole D) := by
  intro I _ U A B e he
  change I → Sb U at A B
  change ∀ i, (e i).hom.push (A i) = B i at he
  let a (i : I) := (A i).incl
  let b (i : I) := (A i).incl ≫ₐ (e i).hom
  obtain ⟨Z, m, d, g⟩ := h.thread (bipro.desc a) (bipro.desc b)
  have ru := reaches a (fun i => (A i).range_incl)
  have rv := reaches (A := B) b (fun i => by unfold b; rw [Mor.range_seq, Sb.range_incl, he])
  rw [(len D).apply_bipro] at g
  refine ⟨Z, (WireSys.mass_ofCategory ..).trans m, d,
    ((((bipro.desc a) ▷ₐ Z) ≫ₐ d.hom) - ((bipro.desc b) ▷ₐ Z)).range, ?_, fun i => ?_⟩
  · exact g.trans (sub_le_sub (sub_le_sub le_rfl ru) rv)
  · exact localize _ _ _ _ _ (bipro.incl_desc a i) (bipro.incl_desc b i) d

end FlexPack

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

/-! ## Patch local matches on spanning pieces -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open scoped CardWarp
open Port

variable {S : WireSys W} {U C Z : W}

private lemma spread {A : S.pred U} {H Q : S.pred (U ⊗ₒ C)} {e d : IsoA U U}
    {E : S.pred U} (mask : H ≤ S.ten.cyl C A) (good : row S (.ofIso e) H ≤ Q)
    (err : S.map (d.hom - e.hom) A ≤ E) :
    row S (.ofIso d) H ≤ S.ten.cyl C E ⊔ Q := by
  rw [row_iso] at good ⊢
  have g : d.hom ▷ₐ C = ((d.hom - e.hom) ▷ₐ C) + (e.hom ▷ₐ C) := by
    simpa only [sub_add_cancel] using! (tRight C).map_add (d.hom - e.hom) e.hom
  rw [g]
  refine (S.map_add_le ..).trans (sup_le_sup ((S.map_mono _ mask).trans ?_) good)
  rw [← S.ten.cyl_map]
  exact S.ten.cyl_mono _ err

private lemma extend {A : S.pred U} {H Q : S.pred (U ⊗ₒ C)} {e : IsoA U U}
    {d : IsoA (U ⊗ₒ Z) (U ⊗ₒ Z)} {E : S.pred (U ⊗ₒ Z)} (mask : H ≤ S.ten.cyl C A)
    (good : row S (.ofIso e) H ≤ Q)
    (err : S.map (d.hom - (e.hom ▷ₐ Z)) (S.ten.cyl Z A) ≤ E) :
    row S ((inl U Z).trans (.ofIso d)) H ≤ S.ten.cyl C E ⊔ row S (.inl ..) Q := by
  rw [← row_row]
  have m := row_mono S (.inl U Z) mask
  rw [row_cyl, S.ten.port_inl] at m
  refine spread (e := e.tensor (.refl Z)) m ?_ err
  rw [row_inl_iso]
  exact row_mono S _ good

private lemma high {z p q e : S.pred U} (a : z ≤ p) (b : z ≤ e ⊔ q) :
    dist p q ≤ rk p + rk q - 2 * rk z + 2 * rk e := by
  have g : rk z - rk (z ⊓ q) ≤ rk e := by
    rw [← gap]
    refine (gap_mono_left b _).trans ?_
    rw [gap_eq, sup_assoc, sup_idem, ← gap_eq, gap]
    exact sub_le_self _ (S.rk_nonneg _)
  rw [dist_eq_rdist, rdist, gap, gap, inf_comm q p]
  linarith only [g, rk_mono (show z ⊓ q ≤ p ⊓ q from inf_le_inf a le_rfl)]

variable [S.Complete] {I : Type} [Fintype I]

private lemma row_join_le {H : I → S.pred (U ⊗ₒ C)} {p : Port U Z}
    {T : S.pred (Z ⊗ₒ C)} (h : ∀ i, row S p (H i) ≤ T) :
    row S p (⨆ i, H i) ≤ T := by
  classical
  suffices ∀ s : Finset I, row S p (s.sup H) ≤ T by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  unfold row seat
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, S.ten.port_sup]; exact sup_le (h i) ih

lemma patch (h : Stitches S) (mu : S.mass U = 1) (mc : S.mass C = 1)
    (A B : I → S.pred U) (H : I → S.pred (U ⊗ₒ C)) (P Q : S.pred (U ⊗ₒ C))
    (mask : ∀ i, H i ≤ S.ten.cyl C (A i)) (hit : ∀ i, H i ≤ P)
    (pair : ∀ i, ∃ e : IsoA U U,
      S.map e.hom (A i) = B i ∧ row S (.ofIso e) (H i) ≤ Q) :
    Seam S (rk P + rk Q - 2 * rk (⨆ i, H i) +
      2 * (2 * (∑ i, rk (A i)) - rk (⨆ i, A i) - rk (⨆ i, B i))) P Q := by
  choose e he good using pair
  obtain ⟨Z, mz, d, E, g, err⟩ := h A B e he
  have m : S.mass (U ⊗ₒ Z) = 1 := by simp [mu, mz]
  let p := (inl U Z).trans (.ofIso d)
  refine ⟨_, m, p, inl U Z, ?_⟩
  refine (high (row_mono S p (iSup_le hit))
    (row_join_le fun i => extend (mask i) (good i) (err i))).trans ?_
  rw [rk_row S _ _ mu mc m, rk_row S _ _ mu mc m, rk_row S _ _ mu mc m, S.rk_cyl, mc, mul_one]
  linarith only [g]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
