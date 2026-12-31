module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rubbing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Rubbed clips under gate and product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Stone Digit Measurements Filter Function AddMonoidHom
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {D E : Type} [AddCommGroup D] [AddCommGroup E]

namespace Stone

def remap (rs : List (Row p D)) (f : E →+ D) : List (Row p E) :=
  rs.map fun r => r.comp (DA.map p f)

def concat (rs : List (Row p D)) (vs : List (Row p E)) :=
  remap rs (fst D E) ++ remap vs (snd D E)

variable {rs : List (Row p D)} {vs : List (Row p E)} {f : E →+ D} {B : ℝ}

lemma Clear.remap (h : Clear B rs) : Clear B (remap rs f) where
  nonneg := h.nonneg
  bevel r hr := by
    obtain ⟨_,hv,rfl⟩ := List.mem_map.mp hr
    exact h.bevel _ hv

lemma Clear.concat (h : Clear B rs) (k : Clear B vs) : Clear B (concat rs vs) where
  nonneg := h.nonneg
  bevel r hr := by
    rcases List.mem_append.mp hr with hr | hr
    · exact h.remap.bevel _ hr
    · exact k.remap.bevel _ hr

lemma rows_remap [Finite D] [PPower p D] (hf : Injective f) :
    rows (remap rs f) = restrict f (rows rs) := by
  funext u
  ext x
  rw [mem_rows_iff,Digit.restrict,Submodule.mem_comap,mem_rows_iff,remap,List.forall_mem_map]
  conv_lhs => lhs; rw [← DA.comap_std p hf, Submodule.mem_comap]
  refine and_congr_right fun _ => forall_congr' fun r => forall_congr' fun _ => ?_
  change (locMap (r.f ∘ₗ DA.map p f)) x ∈ shift (r.depth u) (std p _) ↔ _
  rw [locMap_comp]
  rfl


lemma rows_concat :
    rows (concat rs vs) = direct (rows rs) (rows vs) := by
  funext u
  ext x
  simp only [direct_apply,mem_dprod,mem_rows_iff,concat,remap,List.forall_mem_append,
    List.forall_mem_map,Row.comp,locMap_comp]
  conv_lhs => lhs; rw [← dprod_std, mem_dprod]
  exact and_and_and_comm

end Stone

variable [Finite D] [Finite E]

section
variable [Digit.API] [PPower p D] [PPower p E]
variable {rs : ℕ → List (Row p D)} {vs : ℕ → List (Row p E)}
    {U : DShell p D} {V : DShell p E} {f : E →+ D}

lemma Stony.restrict (h : Stony U) (hf : Injective f) : Stony (restrict f U) where
  shell := h.shell.restrict hf
  bounded := by obtain ⟨_,hn,hb⟩ := h.bounded; exact ⟨_,hn,hb.restrict hf⟩

lemma Stony.direct (h : Stony U) (k : Stony V) : Stony (direct U V) where
  shell := h.shell.direct k.shell
  bounded := by
    obtain ⟨B,hn,hb⟩ := h.bounded
    obtain ⟨C,_,hc⟩ := k.bounded
    exact ⟨max B C, le_max_of_le_left hn, (hb.mono le_rfl (le_max_left ..)).direct
      (hc.mono le_rfl (le_max_right ..))⟩

lemma Rubbing.restrict (h : Rubbing rs U) (hf : Injective f) :
    Rubbing (fun n => remap (rs n) f) (restrict f U) where
  clear := h.clear.imp fun _ hc n => (hc n).remap
  stony := h.stony.restrict hf
  approx := by
    obtain ⟨_,hc⟩ := h.clear
    have hu := h.stony.shell
    simp_rw [rows_remap hf]
    exact squeeze_zero
      (fun n => (physical p E).rank_nonneg ((hc n).shell.restrict hf) (hu.restrict hf))
      (fun n => add_le_add (gapOn_restrict (hc n).shell hu hf)
        (gapOn_restrict hu (hc n).shell hf))
      h.approx

lemma Rubbing.direct (h : Rubbing rs U) (k : Rubbing vs V) :
    Rubbing (fun n => concat (rs n) (vs n)) (direct U V) := by
  obtain ⟨B,hb⟩ := h.clear
  obtain ⟨C,hc⟩ := k.clear
  refine ⟨⟨max B C, fun n => ((hb n).mono (le_max_left ..)).concat
    ((hc n).mono (le_max_right ..))⟩,h.stony.direct k.stony,?_⟩
  have ht := h.approx.add k.approx
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  rw [rows_concat,Geometry.rank, Geometry.rank, Geometry.rank, add_add_add_comm]
  exact congrArg₂ _ (gapOn_direct (hb n).shell (hc n).shell h.stony.shell k.stony.shell).symm
    (gapOn_direct h.stony.shell k.stony.shell (hb n).shell (hc n).shell).symm

end

variable {N : Type} [Nontrivial N] [VerticalSystem]

namespace Stone

variable (c : LocalScene p N) (a : Apt N) (t : ℝ)

lemma packet (rs : List (Row p D)) :
    c.packet a 0 (cut t rs) =
      c.D.record (0,0) id ⊔ ⨆ r ∈ rs, c.test a 0 r.reading (fun q => face t r.depth q.re) := by
  rw [LocalScene.packet]
  rw [show a.atTime 0 (cut t rs).base = (0,0) by simp [cut, Apt.atTime], sup_idem]
  congr 1
  apply eq_of_forall_ge_iff
  intro y
  simp only [iSup_le_iff]
  change (∀ _ ∈ rs.map _, _) ↔ _
  rw [List.forall_mem_map]
  simp_rw [depth]
  rfl

lemma packet_append (rs vs : List (Row p D)) :
    c.packet a 0 (cut t (rs ++ vs)) =
      c.packet a 0 (cut t rs) ⊔ c.packet a 0 (cut t vs) := by
  apply eq_of_forall_ge_iff
  intro y
  simp only [packet,sup_le_iff,iSup_le_iff,List.forall_mem_append]
  exact ⟨fun ⟨x,y,z⟩ => ⟨⟨x,y⟩,x,z⟩, fun ⟨⟨x,y⟩,_,z⟩ => ⟨x,y,z⟩⟩


variable {rs : List (Row p D)} {vs : List (Row p E)} {B C : ℝ} [TestAPI]

omit [VerticalSystem] [TestAPI] in
lemma reading_comp (f : E →+ D) (r : Row p D) :
    (r.comp (DA.map p f)).reading = r.reading.pull f := by
  unfold Row.reading Row.comp
  rw [Measurements.Reading.pull_da]
  simp only [LinearMap.comp_apply, DA.map_ι]
  rfl

lemma packet_remap (f : E →+ D) (h : Clear B rs) :
    c.packet a 0 (cut t (remap rs f)) =
      c.D.record (0,0) id ⊔ (c.packet a 0 (cut t rs)).pull f := by
  apply eq_of_forall_ge_iff
  intro y
  simp only [packet,remap,State.pull_sup,Scene.pull_record,id_eq,State.pull_iSup,
    sup_le_iff,iSup_le_iff,List.forall_mem_map, reading_comp]
  refine and_congr_right fun hy => ?_
  have hz := (c.D.record_id _ f).trans hy
  rw [and_iff_right hz]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  have hd := (h.valid t).isDepth (liftRow t r) (List.mem_map_of_mem hr)
  rw [depth] at hd
  erw [c.test_pull a 0 f r.valid_reading hd,sup_le_iff,and_iff_right hy]


omit [TestAPI] [AddCommGroup E] in
lemma center_le_packet (f : E → D) (rs : List (Row p D)) :
    c.D.record (0,0) f ≤ (c.packet a 0 (cut t rs)).pull f := by
  rw [packet,State.pull_sup,Scene.pull_record]
  exact le_sup_left

lemma packet_inj {f : E →+ D} (hf : Injective f) (h : Clear B rs) :
    c.packet a 0 (cut t (remap rs f)) = (c.packet a 0 (cut t rs)).pull f := by
  rw [packet_remap c a t f h]
  exact sup_eq_right.mpr ((c.D.record_eq _ (fun _ _ => hf.eq_iff.symm)).trans_le
    (center_le_packet ..))

lemma packet_concat (h : Clear B rs) (k : Clear C vs) :
    c.packet a 0 (cut t (concat rs vs)) =
      (c.packet a 0 (cut t rs)).pull Prod.fst ⊔ (c.packet a 0 (cut t vs)).pull Prod.snd := by
  rw [concat,packet_append,packet_remap _ _ _ _ h,packet_remap _ _ _ _ k,
    sup_sup_sup_comm,sup_idem]
  apply sup_eq_right.mpr
  rw [show (id : D × E → _) = (fun x => (x.1,x.2)) from rfl,c.D.record_prod]
  exact sup_le_sup (center_le_packet ..) (center_le_packet ..)

end Stone


namespace Epoch.Rubbed

variable [TestAPI] [Digit.API] [PPower p D] [PPower p E]
variable {r : Epoch p N} {t : ℝ}
    {x : r.Clip (fun _ => D)} {y : r.Clip (fun _ => E)}
    {U : DShell p D} {V : DShell p E} {f : E →+ D}

lemma restrict (h : r.Rubbed t x U) (hf : Injective f) :
    r.Rubbed t (fun s => (x s).pull f) (Digit.restrict f U) where
  mosaic := h.mosaic.mono fun _ h => h.pull _
  cert := by
    obtain ⟨rs,hh,rfl⟩ := h.cert
    obtain ⟨_,hc⟩ := hh.clear
    exact ⟨_, hh.restrict hf, funext fun s => (packet_inj _ _ _ hf (hc s)).symm⟩

lemma direct (h : r.Rubbed t x U) (k : r.Rubbed t y V) :
    r.Rubbed t (bothClip x y) (direct U V) where
  mosaic := (h.mosaic.and k.mosaic).mono fun _ h => (h.1.pull _).sup (h.2.pull _)
  cert := by
    obtain ⟨rs,hh,rfl⟩ := h.cert
    obtain ⟨vs,kk,rfl⟩ := k.cert
    obtain ⟨_,hc⟩ := hh.clear
    obtain ⟨_,kc⟩ := kk.clear
    exact ⟨_, hh.direct kk, funext fun s => (packet_concat _ _ _ (hc s) (kc s)).symm⟩

lemma project (h : r.Rubbed t x U) (e : D ≃+ E) :
    r.Rubbed t (Epoch.pull (fun _ => e.symm.toEquiv) x) (project (e : D →+ E) U) := by
  rw [project_equiv]
  exact h.restrict (f := e.symm.toAddMonoidHom) e.symm.injective

end Epoch.Rubbed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
