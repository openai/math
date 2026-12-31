module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-! Product is subadditive for replica distance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith}

variable (f g : Gauge R)

lemma rank_product : (f.product g).B.rank = f.B.rank * g.B.rank :=
  R.rank_tensor ..

lemma product_short :
    ∃ i : Mor (f.source.obj ⊗ₒ g.U.quot) (f.product g).U.quot,
      ∃ p : Mor (f.product g).U.quot (g.B.obj ⊗ₒ f.U.quot), ShortExactA i p := by
  change ∃ i : Mor _ (f.U.tensor g.U).quot, ∃ p : Mor (f.U.tensor g.U).quot _, ShortExactA i p
  rw [Sb.tensor_eq_push_left]
  obtain ⟨i,p,h⟩ := quot_pair ((R.exact_right g.B.obj).map_monic f.U.incl_monic)
    ((tLeft f.source.obj).sub g.U)
  let a := ((R.rightExact_left f.source.obj).quotComp_isIso g.U).iso
  let b := (westQuot f g).trans (tBraid ..)
  refine ⟨a.inv ≫ₐ i, p ≫ₐ b.hom,
    a.inv_monic.seq h.monic, (ExactA.epi_seq a.inv_epic).mpr
      ((ExactA.seq_mono b.hom_monic).mpr h.exact), h.epic.seq b.hom_epic⟩

lemma product_size {l : R.C → ℝ} (s : IsTorsionSize l) :
    l (f.product g).U.quot = f.B.rank * l g.U.quot + g.B.rank * l f.U.quot := by
  obtain ⟨_,_,h⟩ := product_short f g
  rw [s.add h, s.tensor, s.tensor, rank_source]

lemma mass_product : (f.product g).mass = f.mass + g.mass := by
  rw [mass, mass, mass, product_size f g (deg_size R), rank_product]
  have := f.pos
  have := g.pos
  field_simp
  ring

private lemma interleave (X Y Z W : R.C) :
    ∃ e : IsoA ((X ⊗ₒ Y) ⊗ₒ (Z ⊗ₒ W)) ((X ⊗ₒ Z) ⊗ₒ (Y ⊗ₒ W)),
      ∀ (A : Sb X) (B : Sb Y) (C : Sb Z) (D : Sb W),
        e.hom.push ((A.tensor B).tensor (C.tensor D)) = (A.tensor C).tensor (B.tensor D) := by
  let m := (tBraid Y (Z ⊗ₒ W)).trans ((tAssoc ..).trans ((tLeft Z).iso (tBraid ..)))
  have p (B : Sb Y) (C : Sb Z) (D : Sb W) :
      m.hom.push (B.tensor (C.tensor D)) = C.tensor (B.tensor D) := by
    change ((tBraid ..).hom ≫ₐ (tAssoc ..).hom ≫ₐ aid Z ⊗ₐ (tBraid ..).hom).push _ = _
    rw [Mor.seq_push, Sb.braid_push_tensor, Mor.seq_push, Sb.assoc_push_tensor,
      Sb.push_tensor, Sb.braid_push_tensor, Mor.aid_push]
  refine ⟨(tAssoc ..).trans (((tLeft X).iso m).trans (tAssoc ..).symm),
    fun A B C D => ?_⟩
  change ((tAssoc ..).hom ≫ₐ aid X ⊗ₐ m.hom ≫ₐ (tAssoc ..).inv).push _ = _
  rw [Mor.seq_push, Sb.assoc_push_tensor, Mor.seq_push, Sb.push_tensor, p, Mor.aid_push,
    ← Sb.assoc_push_tensor, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

private def roof : Gauge R where
  B := (f.product g).B
  U := f.west g ⊔ f.east g
  pos := (f.product g).pos
  torsion := by
    have : IsTorsion (f.west g).quot := .of_iso (f.westQuot g)
    exact .of_epic (Sb.quotOfLE_epic
      (show f.west g ≤ f.west g ⊔ f.east g from le_sup_left))

private lemma roof_pair : (roof f g).mass = f.pair g := by
  rw [mass, pair]
  exact congrArg₂ _ (roof_bill f g) (rank_product f g)

private lemma charge (e : IsoA f.B.obj g.B.obj) (h : e.hom.push f.U ≤ g.U) :
    g.mass ≤ f.mass := by
  have r : f.B.rank = g.B.rank := (R.rank_iso f.B.iso).symm.trans
    ((R.rk_iso e).trans (R.rank_iso g.B.iso))
  obtain ⟨u⟩ := quot_push e f.U
  rw [mass, mass, r]
  exact div_le_div_of_nonneg_right ((deg_size R).le_of_epic
    (u.hom_epic.seq (Sb.quotOfLE_epic h))) g.pos.le

private lemma tent : (roof f g).U =
    (f.U.tensor (⊤ : Sb g.B.obj)) ⊔ ((⊤ : Sb f.B.obj).tensor g.U) := by
  rw [Sb.tensor_top, Sb.top_tensor]
  rfl

lemma pair_product (h k : Gauge R) :
    f.pair h + g.pair k ≤ (f.product g).pair (h.product k) := by
  obtain ⟨e,p⟩ := interleave f.B.obj g.B.obj h.B.obj k.B.obj
  rw [← roof_pair, ← roof_pair, ← roof_pair, ← mass_product]
  refine charge _ _ e ?_
  rw [tent]
  change e.hom.push ((f.U.tensor g.U).tensor ⊤ ⊔ (⊤ : Sb (f.B.obj ⊗ₒ g.B.obj)).tensor
    (h.U.tensor k.U)) ≤ (roof f h).U.tensor (roof g k).U
  rw [← Sb.top_tensor_top, ← Sb.top_tensor_top, Mor.push_sup, p, p, tent, tent]
  exact sup_le (Sb.tensor_mono le_sup_left le_sup_left)
    (Sb.tensor_mono le_sup_right le_sup_right)

lemma delta_product (h k : Gauge R) :
    (f.product g).delta (h.product k) ≤ f.delta h + g.delta k := by
  rw [delta_mass, delta_mass, delta_mass, mass_product, mass_product]
  linarith [pair_product f g h k]

/-- Same numerical data and quotient. -/
structure Copy : Prop where
  rank : f.B.rank = g.B.rank
  iso : Nonempty (IsoA f.U.quot g.U.quot)

variable {f g}

lemma Copy.of_iso (e : IsoA f.B.obj g.B.obj) (he : e.hom.push f.U = g.U) :
    f.Copy g where
  rank := (R.rank_iso f.B.iso).symm.trans ((R.rk_iso e).trans (R.rank_iso g.B.iso))
  iso := he ▸ quot_push e f.U

lemma Copy.mass (h : f.Copy g) : f.mass = g.mass :=
  congrArg₂ (· / ·) (R.deg_iso h.iso.some) h.rank

lemma Copy.bill (h : f.Copy g) (M : R.C) : f.bill M = g.bill M :=
  congrArg₂ (· / ·) (R.deg_iso ((tLeft M).iso h.iso.some)) h.rank

lemma Copy.delta (h : f.Copy g) (k : Gauge R) : k.delta f = k.delta g := by
  rw [delta_mass, delta_mass, h.mass, pair_bill, pair_bill, h.bill]

lemma ideal_product (I J : R.Ideal) :
    ((ofIdeal I).product (ofIdeal J)).Copy (ofIdeal (I*J)) :=
  Copy.of_iso (tRUnit _) (I.sub_mul J).symm

variable {a b c d : ℕ → Gauge R}

lemma Equivalent.product (h : Equivalent a b) (k : Equivalent c d) :
    Equivalent (fun n => (a n).product (c n)) (fun n => (b n).product (d n)) :=
  squeeze_zero (fun _ => delta_nonneg ..)
    (fun _ => delta_product ..) (by simpa using h.add k)

lemma Effective.product (h : Effective a) (k : Effective b) :
    Effective (fun n => (a n).product (b n)) :=
  squeeze_zero (fun _ => delta_nonneg ..)
    (fun _ => delta_product ..) (by simpa using h.add k)

lemma Lands.product {I J : R.Ideal} (h : Lands a I) (k : Lands b J) :
    Lands (fun n => (a n).product (b n)) (I * J) := by
  have v := Equivalent.product h k
  simpa only [Lands, Equivalent, (ideal_product I J).delta] using v

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
