module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Vanishing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Crystal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TankAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.ChartDomain
import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic

/-!
# The disk vanishing theorem on the machine
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

namespace WaterProof

open P3 P6 Ports.Disk Set

lemma clear {E : Set ℂ} (h : Sparse E) : Clear E := by
  have c : IsClosed E := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz => ?_)
    filter_upwards [eventually_nhdsWithin_iff.mp (h.discrete z)] with w hw
    by_cases h : w = z
    · exact h ▸ hz
    · exact hw h
  have d : Chart.Domain (delta E) :=
    Chart.domain_insert h.chart inter_subset_left
  refine ⟨⟨h.bounded,h.cubic⟩, c, d.finite, d.subset, d.conjugation, ?_, d.isOpen,
    d.punctured, d.right, d.path, d.path_inter, fun _ => Chart.ray_ball_subset⟩
  intro z hz
  refine ⟨Chart.mapsTo_conj_region (by norm_num : (0:ℝ) ≤ 1/2) hz.1, fun he => hz.2 ?_⟩
  simpa using d.conjugation he

section

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}
  {Y : Test ⥤ D.Obj} {Q : Pair D}
  {C : Type 1} [LargeCategory C] [Abelian C] [HasLimits C]
  {H : D.Obj ⥤ C} [H.Additive]

open _root_.HomologicalComplex HomologicalComplex

lemma cubeCompare (m : Models Y (𝟙 Y) Q) (c : Cube Y H) (n : ℤ) :
    Nonempty (c.chain.homology n ≅ ((recover Q).map H).complex.homology n) := by
  let p : c.Map c (𝟙 Y) := ⟨𝟙 _, by intros; simp⟩
  have e : Nonempty (image (homologyMap (𝟙 c.chain) n) ≅ _) :=
    (m.compare C H).2.2 c p (reading Q H) n
  rw [homologyMap_id] at e
  exact ⟨(imageMonoIsoSource (𝟙 _)).symm ≪≫ e.some⟩

lemma completed (m : Models Y (𝟙 Y) Q) : Completed Y H := by
  let J : C ⥤ Pro C := SharedCat.Pro.const
  obtain ⟨c,_⟩ := (m.compare C H).1
  obtain ⟨k,_⟩ := (m.compare _ (H ⋙ J)).1
  refine ⟨⟨c⟩, inferInstance, ⟨k⟩, fun c k n => ?_⟩
  let q := (recover Q).map H
  let e : J.obj (q.complex.homology n) ≅ (q.map J).complex.homology n :=
    ((q.complex.sc n).mapHomologyIso J).symm ≪≫
      (homologyFunctor _ _ n).mapIso ((Paired.Pair.complexCompare ℤ J).app q)
  exact ⟨J.mapIso (cubeCompare m c n).some ≪≫ e ≪≫ (cubeCompare m k n).some.symm⟩

end

section

variable (B : Basin)
  (hexact : ∀ S hs, (plant B S hs).Exact)

include hexact

lemma model (a : Item (machine B)) :
    Models a.system (𝟙 _) (((machine B).plant a.S a.guard).ambient a.entry) := by
  have h := hexact a.S a.guard
  have m := h.models a.entry _ (stack_eye (eye _))
  rw [h.mask_eye, h.star_eye] at m
  exact m

open SharedCat P6.Tank

abbrev disk (D : Germ.Disk) : Closed := ⟨D.c, D.r, D.nonneg⟩

local notation "G" => storm B.toContext
local notation "t" => P4.Invariant.Datum.trivial B

/-- The meter at the trivial coefficient computes disk cohomology. -/
lemma metered (a : Item (machine B)) (i : Disk.Index) (d : Closed)
    (c : Cube a.system ((G).grow i d)) (n : ℤ) :
    Nonempty (c.chain.homology n ≅ meter t a.S a.guard a.entry (prec i) (disc d) n) := by
  change Nonempty (_ ≅
    (Relative.diskH (prec i) (disc d) n).obj
      ((P4.Invariant.analyticYAdd t a.S a.guard).obj.obj a.entry))
  rw [P4.Invariant.analyticY_trivial]
  exact cubeCompare (model B hexact a) c n

lemma total (a : Item (machine B)) (i : Disk.Index) (d : Closed)
    (c : Cube a.system ((G).grow i d)) :
    ∑' n, lengths ((G).W i) c.chain n =
      volumeCost t a.S a.guard a.entry (prec i) (disc d) :=
  tsum_congr fun n => (len_eq _ _ _).trans <|
    (LengthInf.std _).len_iso (metered B hexact a i d c n).some

variable {I : Type} (A : I → Item (machine B))

lemma horizons [Finite I] :
    Horizon (irregular G A) (fun D => Pass G A (disk D)) := by
  obtain ⟨_, w⟩ := typical_acyclic
  apply Tank.horizon
  · have h := eventually_all.mpr fun j =>
      (w B (A j).S (A j).guard (A j).entry).1
    filter_upwards [h] with D win
    intro i j c n
    exact (win j t (prec i) n).of_iso (metered B hexact (A j) i (disk D) c n).some
  · rintro z hz ⟨U, hu, h⟩
    exact hz ⟨U, hu, fun d => h (disc d)⟩

lemma charge (h : Sparse (irregular G A)) (j) {e Q}
    (m : Models (A j).system e Q) (i : Disk.Index) :
    (Potential.Atomic Q.potential ∧
      Function.support (Potential.residue Q.potential) ⊆ irregular G A) ∧
    ∀ z, ENNReal.ofReal |Potential.residue Q.potential z| ≤
      volumeCost t (A j).S (A j).guard (A j).entry (prec i) (.point z) := by
  obtain ⟨μ, hf, reads⟩ := (records B.toContext).2 Q m.jumps
  have g : Potential.HasCurvature Q.potential ⟨μ.pos,μ.neg⟩ :=
    ⟨isOpen_univ, MeasureTheory.locallyIntegrableOn_univ.mpr hf.locallyIntegrable,
      ⟨fun _ h _ => (μ.finite _ h).1, fun _ h _ => (μ.finite _ h).2⟩,
      fun _ a b _ => hf.test _ a b⟩
  apply resonance t (A j).S (A j).guard (A j).entry (prec i) h g
  · intro z hz
    obtain ⟨U, hu, p⟩ := (show Regular G A z from not_not.mp hz)
    refine ⟨U, hu, fun D hp hD n => ?_⟩
    obtain ⟨c, _⟩ := (m.compare _ ((G).grow i (disk D))).1
    exact (p (disk D) hp hD i j c n).of_iso
      (metered B hexact (A j) i (disk D) c n).some.symm
  · intro D
    obtain ⟨k⟩ := (reads i (disk D)).1
    refine ⟨_, ((reads i (disk D)).2 k).2, fun n => ?_⟩
    have cmp := m.compare _ ((G).grow i (disk D))
    obtain ⟨c, ⟨p⟩⟩ := cmp.1
    obtain ⟨u⟩ := cmp.2.2 c p k n
    obtain ⟨v⟩ := metered B hexact (A j) i (disk D) c n
    exact (len_eq _ _ _).le.trans <| (LengthInf.std _).len_le_of_mono (u.inv ≫ image.ι _ ≫ v.hom)

lemma dawn [Finite I] {k} (w : ∀ B S hs X, Effect k B S hs X) :
    Dawn G A k := by
  obtain ⟨he, ν, budget, heavy, pass⟩ := horizons B hexact A
  refine ⟨⟨clear he, fun j e Q m => ?_⟩,
    ⟨⟨ν, budget, heavy, fun d => pass (disc d)⟩, ?_, ?_⟩, ?_⟩
  · let i : Disk.Index := ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
    obtain ⟨ha, hs⟩ := (charge B hexact A he j m i).1
    exact ⟨(ha.mono (subset_univ _)).hasHarmonicRep (clear he).closed.isOpen_compl
        (fun _ hz => of_not_not (fun hn => hz (hs hn))),
      _, sparks_iff.mpr ⟨ha,rfl⟩, hs⟩
  · intro j
    obtain ⟨β, hb, h⟩ := (w B (A j).S (A j).guard (A j).entry).2
    refine ⟨β, hb, fun d i c => ?_⟩
    obtain ⟨hi, le⟩ := h t (prec i) (disc d)
    rw [total B hexact (A j) i d c]
    exact ⟨fun n hn => (hi n hn).of_iso (metered B hexact (A j) i d c n).some, le⟩
  · intro j e Q m z r v hc i c
    rw [← (central_iff.mp hc).2.1, total B hexact (A j) i]
    exact (charge B hexact A he j m i).2 z
  · intro z hz
    have h : z ∉ irregular G A := fun he => hz.2 (Or.inr (Or.inl ⟨hz.1,he⟩))
    obtain ⟨U,hu,p⟩ := (show Regular G A z from not_not.mp h)
    obtain ⟨ε,hε,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem ((clear he).isOpen.mem_nhds hz) hu)
    exact ⟨ε,hε,hs.trans inter_subset_left,
      fun d hd hd' => p d hd (hd'.trans (hs.trans inter_subset_right))⟩

omit hexact

public lemma vanishesOn (B : Basin) (h : ∀ S hs, (plant B S hs).Exact) :
    VanishesOn (machine B) (storm B.toContext) := by
  obtain ⟨k, w⟩ := typical_acyclic
  exact ⟨records _,
    fun a _ _ => completed (model B h a),
    k, fun _ _ A => dawn B h A w⟩

public lemma diskVanishing_of (B : Basin) (h : ∀ S hs, (plant B S hs).Exact) :
    DiskVanishing (machine B) := ⟨_,vanishesOn B h⟩

end
end WaterProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
