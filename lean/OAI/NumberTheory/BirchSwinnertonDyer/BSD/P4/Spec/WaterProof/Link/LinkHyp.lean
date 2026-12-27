module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.EntireBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Reading


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link

open _root_.CategoryTheory CategoryTheory P3 Vol Paired
open scoped ENNReal
open BSDSpec.Ports Disk Exact

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (q : B.Privacy)

public abbrev Space (P : Probe.{0}) [P.Saturated] := Vol.Entire (Ban ℂ P)

section

variable {X Y : Space P}

public abbrev entry (f : X ⟶ Y) := toEntry (C := canvas q) f

public lemma entry_val (f : X ⟶ Y) (z : ℂ) :
    (entry q f).val z = (Vol.Entire.eval z).map f :=
  Vol.Formal.center_apply_zero ..

lemma expands (f : X ⟶ Y) : (entry q f).Expands := by
  intro d _ z _
  rw [entry_val]
  have he := ((Vol.Entire.center d.c (d.r : ℂ)).map f).isEntire.hasSum_eval z
  erw [← Vol.Entire.eval_center d.c (d.r : ℂ) z f]
  exact he.tendsto_sum_nat

public lemma plusId (f : X ⟶ X) :
    (entry q (f - 𝟙 _)).plusId = entry q f := by
  have hv : _ := funext (fun z => show (entry q (f - 𝟙 _)).val z + 𝟙 _ = (entry q f).val z by
    rw [entry_val, entry_val]
    erw [Functor.map_sub, CategoryTheory.Functor.map_id, sub_add_cancel])
  have hc (d : Closed) (k : ℕ) :
      (entry q (f - 𝟙 _)).plusId.coeff d k = (entry q f).coeff d k := by
    let F := Vol.Entire.center (C := Ban ℂ P) d.c (d.r : ℂ)
    change (F.map (f - 𝟙 _)).series k + (Vol.Entire.Hom.series (𝟙 (F.obj X)) k) = (F.map f).series k
    erw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_add_cancel ((F.map f).series k) (Vol.Entire.Hom.series (𝟙 (F.obj X)) k)
  exact congrArg₂ Entry.mk hv (funext fun d => funext (hc d))

lemma square {U V : Space P}
    {f : X ⟶ Y} {g : Y ⟶ V} {f' : X ⟶ U} {g' : U ⟶ V}
    (h : f ≫ g + f' ≫ g' = 0) (d : Closed) (n : ℕ) :
    compose (entry q f) (entry q g) d n + compose (entry q f') (entry q g') d n = 0 := by
  let F := Vol.Entire.center (C := Ban ℂ P) d.c (d.r : ℂ)
  change (F.map f ≫ F.map g + F.map f' ≫ F.map g').series n = 0
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, h, Functor.map_zero]
  rfl

end

section

variable (A : Paired.Pair (Space P) ℤ)

public abbrev port : BPair (canvas q).C := promoteB A
public abbrev family := toFamily (port q A)

public lemma pivot (j : ℤ) : (family q A).p j = entry q (A.blocks.p j) :=
  plusId ..

public lemma rows_eq : (family q A).rows = rows (port q A) := by
  have he : ∀ j z, ((family q A).p j).val z = (rows (port q A)).pivot j z := by
    intro j z; rw [pivot]; exact entry_val ..
  exact congrArg (Rows.mk _) (funext fun j => funext (he j))

lemma formal (d : Closed) : Exact.Formal (family q A) d where
  aa j n := by rw [pivot]; exact square _ (A.isDiff.aa j) _ _
  ab j n := square _ (A.isDiff.ab j) _ _
  pa j n := by rw [pivot, pivot]; exact square _ (A.isDiff.pa j) _ _
  pb j n := by rw [pivot]; exact square _ (A.isDiff.pb j) _ _

lemma good (h : PV.Hyp (A.map (ArcCat.ofEntire ⊤))) (t : Tag)
    (f : ∀ j, A.R j ⟶ A.R (t.dst j)) (e : (A.blocks - Blocks.basic _).get t = f) :
    Good (fun j => entry q (f j)) where
  expands _ := expands _ _
  bound d hd := by
    obtain ⟨p, hp⟩ := h.bound t ⟨d.c, d.r, d.nn⟩ hd
    simp_rw [PV.expands_of_entire, e] at hp
    obtain ⟨m, hm⟩ := p.power
    exact ⟨m, fun r hr => (hp r hr).trans (ENNReal.ofReal_le_ofReal (hm _ hr))⟩

public lemma hyp (h : PV.Hyp (A.map (ArcCat.ofEntire ⊤))) : Hyp (family q A) where
  formal d _ := formal q A d
  a := good q A h .a A.blocks.a (funext fun _ => sub_zero _)
  b := good q A h .b A.blocks.b (funext fun _ => sub_zero _)
  c := good q A h .c A.blocks.c (funext fun _ => sub_zero _)
  k := good q A h .p _ rfl
  growth := by
    rw [rows_eq]
    obtain ⟨p, hp⟩ := h.growth
    rw [PV.totalCost_of_entire] at hp
    obtain ⟨m, hm⟩ := p.power
    exact ⟨m, fun z t ht => (hp z t ht).trans (ENNReal.ofReal_le_ofReal (hm _ (by positivity)))⟩
  sector := by
    rw [rows_eq]
    obtain ⟨c, hc, p, hp⟩ := h.decay
    rw [PV.totalCost_of_entire] at hp
    obtain ⟨m, hm⟩ := p.power
    exact ⟨c, hc, m, fun z hz t ht => (hp z hz.le t ht).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hm _ ht) (by positivity)))⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link
