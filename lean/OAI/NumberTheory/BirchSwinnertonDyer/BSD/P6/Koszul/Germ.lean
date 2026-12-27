module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.KoszulStatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Length
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Strict

/-!
# Real tests of germs

We study kernels on coefficient spaces via precision. See also
`Koszul.Strict` (exactness for changes of coefficients).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Depth Probe RAb P3 P3.Vol Germ

variable {P : Probe} [P.Saturated]

/-! ### Real kernel with an input projector test -/

open SharedCat FM Precision Jensen Limits

variable {W V U : Ban ℝ P}

theorem tameComplex {a : W ⟶ V} (ha : Tame a) : Tame a.complex :=
  ScaledWeight.complex ha

variable (i : Precision.Index) (D : Disk)

/-- Real inputs as germs. -/
@[expose] def realIn (W : Ban ℝ P) :
    (asFunctor i).obj W ⟶ (O i D).obj (Entire.of W.complex) :=
  asOfRe i W ≫ Germ.const i D (Entire.of W.complex)

/-- Static coefficient on germs. -/
@[expose] def germsOf (a : W ⟶ V) (ha : Tame a) :
    (O i D).obj (Entire.of W.complex) ⟶ (O i D).obj (Entire.of V.complex) :=
  (O i D).map (Entire.const (tameComplex ha))

theorem realIn_nat (a : W ⟶ V) (ha : Tame a) :
    (asFunctor i).map a ≫ realIn i D V = realIn i D W ≫ germsOf i D a ha := by
  rw [realIn, realIn, Category.assoc, germsOf, const_nat,
    asOfRe_nat_assoc]

theorem germsOf_comp (a : W ⟶ V) (b : V ⟶ U) (ha : Tame a) (hb : Tame b) :
    germsOf i D a ha ≫ germsOf i D b hb = germsOf i D _ (ha.comp hb) := by
  unfold germsOf
  rw [← Functor.map_comp, ← Entire.const_comp]

/-- Curvature theorem hypotheses. -/
structure Sound {X : Entire (Ban ℂ P)} (f : X ⟶ X) : Prop where
  pert : NSeries (f - 𝟙 _)
  ok : ∃ z, ld f z ≠ ⊥

@[expose] def permitted (p : W ⟶ W) : W.Space :=
  Ban.ker (p - 𝟙 W)

/-- Kernel assignment for detection. -/
@[expose] def foot {X : Entire (Ban ℂ P)} (p : W ⟶ W) (f : X ⟶ X)
    (h : Entire.of W.complex ⟶ X) : W.Space :=
  permitted p ⊓ colKer f h D

variable {X : Entire (Ban ℂ P)} (p : W ⟶ W) {f : X ⟶ X}
    (hf : Sound f) (h : Entire.of W.complex ⟶ X)

include hf in
theorem mem_foot (hw : W.Finite) (x : El ((asFunctor i).obj W)) :
    x ∈ asSub i (foot D p f h) ↔
      ap ((asFunctor i).map p) x = x ∧
      ∃ y, ap ((O i D).map f) y =
        ap ((O i D).map h) (ap (realIn i D W) x) := by
  rw [foot, asSub_inf i _ _ ((permitted p).finite hw), mem_inf, permitted,
    ← kernel_map i hw, mem_kernelSubobject, Functor.map_sub, ap_sub, (asFunctor i).map_id,
    ap_id, sub_eq_zero, asSub_colKer i D hf.pert hf.ok hw,
    mem_kernelSubobject, realIn, ap_comp, ap_comp, ap_comp, cokernel_iff, ap_comp]

private theorem tameIncl (S : W.Space) : Tame S.ι :=
  Tame.of_ocost_zero S.ocost_ι

private theorem germsOf_kernel (a : W ⟶ V) [Epi a.hom] (ha : Tame a)
    (x : El ((O i D).obj (Entire.of W.complex))) (hx : ap (germsOf i D a ha) x = 0) :
    ∃ y, ap (germsOf i D _ (tameIncl (Ban.ker a))) y = x := by
  have h : IsSES (Ban.ker a).ι.complex.hom a.complex.hom :=
    (Ban.ses_complex_iff ..).mpr ⟨.of_isKernel _ (Ban.kerIsLimit_hom a),
      inferInstance, inferInstance⟩
  exact (ses_O_const i D (tameComplex (tameIncl _)) (tameComplex ha) h).exact.ex_ap x hx

private theorem germsOf_comp' (a : W ⟶ V) (b : V ⟶ U) (c : W ⟶ U)
    (ha : Tame a) (hb : Tame b) (hc : Tame c) (e : a ≫ b = c) :
    germsOf i D a ha ≫ germsOf i D b hb = germsOf i D c hc := by
  subst c; exact germsOf_comp ..

private theorem germsOf_incl {S T : W.Space} (e : S ≤ T)
    (x : El ((O i D).obj (Entire.of S.obj.complex))) :
    ∃ y, ap (germsOf i D _ (tameIncl T)) y = ap (germsOf i D _ (tameIncl S)) x := by
  let b := T.lift S.ι (by simpa using e)
  have hb : Tame b := Tame.of_ocost_zero (show ocost b 0 = 0 by simp [b])
  refine ⟨ap (germsOf i D b hb) x, ?_⟩
  rw [← ap_comp, germsOf_comp' (hc := tameIncl S)]
  exact T.lift_ι ..

include hf in
theorem foot_solve (hw : W.Finite) (hp : Tame p)
    (a : W ⟶ V) [Epi a.hom] (ha : Tame a) (hk : Ban.ker a ≤ foot D p f h)
    (x : El ((O i D).obj (Entire.of W.complex))) (hx : ap (germsOf i D a ha) x = 0) :
    ap (germsOf i D p hp) x = x ∧
      ∃ y, ap ((O i D).map f) y = ap ((O i D).map h) x := by
  obtain ⟨z, rfl⟩ := germsOf_kernel i D a ha x hx
  obtain ⟨hp', hc⟩ := le_inf_iff.mp hk
  constructor
  · have e := Ban.le_ker_iff.mp hp'
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at e
    rw [← ap_comp, germsOf_comp' (hc := tameIncl _) (e := e)]
  · obtain ⟨y, hy⟩ := germsOf_incl i D hc z
    rw [← cokernel_iff, ← hy, ← ap_comp ((O i D).map h), ← ap_comp,
      germsOf, colKer_zero i D hf.pert hf.ok hw, ap_zero]

theorem rank_permitted_pos (hp : p ≫ p = p) (hne : p ≠ 0) : 0 < (permitted p).rank := by
  have h : Ban.range p ≤ permitted p := by
    rw [permitted, Ban.range_le_ker_iff, Preadditive.comp_sub, hp, Category.comp_id, sub_self]
  rw [pos_iff_ne_zero, Ne, Ban.Space.rank_zero_iff]
  exact fun e => hne (Ban.range_eq_bot_iff.mp (le_bot_iff.mp (h.trans e.le)))

include hf in
theorem foot_bound (hw : W.Finite) :
    (permitted p).rank ≤ (foot D p f h).rank + Potential.riesz (ld f) D.set := by
  rw [← (colKer f h D).rank_inf_add_rank_push_π _ ((permitted p).finite hw), inf_comm]
  exact add_le_add le_rfl ((Ban.Space.rank_le _).trans (rank_colKer D hf.pert hf.ok hw h))

include hf in
theorem foot_mass (hw : W.Finite) (e : foot D p f h = ⊥) :
    (permitted p).rank ≤ Potential.riesz (ld f) D.set := by
  simpa only [e,Ban.Space.rank_bot,zero_add] using foot_bound D p hf h hw

theorem foot_antitone : Antitone (fun D => foot D p f h) :=
  fun _ _ hr => inf_le_inf_left _ (colKer_antitone _ _ hr)

open Filter
open scoped Topology ENNReal

private theorem rank_inf_iSup (hw : W.Finite) (S : W.Space)
    {T : ℕ → W.Space} (hd : Directed (· ≤ ·) T) :
    (S ⊓ (⨆ n, T n)).rank = ⨆ n, (S ⊓ T n).rank := by
  apply le_antisymm _ (iSup_le fun n =>
    Ban.Space.rank_mono (inf_le_inf_left _ (le_iSup T n)))
  rw [← ENNReal.add_le_add_iff_left
    (show ((⨆ n, T n).push S.π).rank ≠ ⊤ from
      (Ban.Space.finite_push ((⨆ n, T n).finite hw) S.π).rank_ne_top)]
  rw [add_comm, S.rank_inf_add_rank_push_π _ ((⨆ n, T n).finite hw),
    Ban.Space.rank_iSup T hd]
  apply iSup_le
  intro n
  rw [← S.rank_inf_add_rank_push_π _ ((T n).finite hw), add_comm]
  exact add_le_add
    (Ban.Space.rank_mono (Ban.Space.push_mono _ (le_iSup T n)))
    (le_iSup (fun n => (S ⊓ T n).rank) n)

include hf in
theorem rank_foot (hw : W.Finite) {d : ℕ → Disk}
    (hd : Antitone d) (he : (⋂ n, (d n).set) = D.set) :
    Tendsto (fun n => (foot (d n) p f h).rank) atTop (𝓝 (foot D p f h).rank) := by
  have hm : Monotone (fun n => colKer f h (d n)) := (colKer_antitone f h).comp hd
  unfold foot
  rw [colKer_iSup D hf.pert hf.ok hw h hd.directed_ge he, rank_inf_iSup hw _ hm.directed_le]
  exact tendsto_atTop_iSup (fun _ _ h => Ban.Space.rank_mono (inf_le_inf_left _ (hm h)))

/-! ### Precision sandwich -/

section
variable {C : Type*} [Category C] {E : Type*} [Category E] [Abelian E]

private theorem jet_transport {X W : C} {F G : C ⥤ E} (τ : F ⟶ G)
    (f : X ⟶ X) (h : W ⟶ X)
    {V : E} (a : V ⟶ F.obj W) (b : V ⟶ G.obj W)
    (e : a ≫ τ.app W = b) (x : El V) :
    (∃ y, ap (F.map f) y = ap (F.map h) (ap a x)) →
      ∃ y, ap (G.map f) y = ap (G.map h) (ap b x) := by
  rintro ⟨y, hy⟩
  refine ⟨ap (τ.app X) y, ?_⟩
  rw [← ap_comp, ← τ.naturality, ap_comp, hy, ← ap_comp, τ.naturality, ap_comp,
    ← ap_comp a, e]

end

@[expose] def jetIn (Q : Idx) (W : Ban ℝ P) :
    (asFunctor i).obj W ⟶ (asJet i Q).obj (Entire.of W.complex) :=
  asOfRe i W ≫ constJet i Q (Entire.of W.complex)

variable (f)

/-- Real constant inputs satisfying the detector test at the jet level. -/
@[expose] def Pass (Q : Idx) (x : El ((asFunctor i).obj W)) : Prop :=
  ap ((asFunctor i).map p) x = x ∧
    ∃ y, ap ((asJet i Q).map f) y =
      ap ((asJet i Q).map h) (ap (jetIn i Q W) x)

variable {f}
include hf

theorem pass_of_mem (hw : W.Finite) (Q : Idx)
    {x : El ((asFunctor i).obj W)} (hx : x ∈ asSub i (foot Q.disk p f h)) :
    Pass i p f h Q x := by
  obtain ⟨e, s⟩ := (mem_foot i Q.disk p hf h hw x).mp hx
  refine ⟨e, jet_transport (extract i Q) _ _ _ _ ?_ x s⟩
  rw [realIn, Category.assoc, const_extract]
  rfl

theorem mem_of_pass (hw : W.Finite) {Q : Idx} (hq : Q.Over D)
    {x : El ((asFunctor i).obj W)} (hx : Pass i p f h Q x) :
    x ∈ asSub i (foot D p f h) := by
  rw [mem_foot i D p hf h hw x]
  refine ⟨hx.1, jet_transport (Germ.ι i hq) _ _ _ _ ?_ x hx.2⟩
  rw [jetIn, Category.assoc, constJet_ι]
  rfl

/-- Rank squeeze witnesses using lower spaces (e.g., kernel on a
larger disk) for k ≥ 1. -/
@[expose] def Press (S : W.Space) (F : ℕ → ℕ → W.obj.Part) : Prop :=
  ∃ T : ℕ → W.Space, Tendsto (fun k => (T k).rank) atTop (𝓝 S.rank) ∧
    ∀ k, 1 ≤ k → T k ≤ S ∧ ∀ i, ∃ U, Models (F k) U ∧ asSub i (T k) ≤ U ∧ U ≤ asSub i S

omit hf in
theorem Press.approx {S : W.Space} {F : ℕ → ℕ → W.obj.Part}
    (h : Press S F) (hw : W.Finite) : Approx S atTop F := by
  obtain ⟨T,g,k⟩ := h
  exact approx_of_squeeze hw g ((eventually_ge_atTop 1).mono k)

/-- If bodies model this jet test on decreasing charts, they approximate
the real kernel. -/
theorem press_foot (hw : W.Finite) {F : ℕ → ℕ → W.obj.Part}
    (Q : ℕ → Idx) (hd : Antitone (fun k => (Q k).disk))
    (he : (⋂ k, (Q k).disk.set) = D.set)
    (hyp : ∀ k, 1 ≤ k → (Q k).Over D ∧
      ∀ i, ∃ U : Subobject ((asFunctor i).obj W), Models (F k) U ∧
        ∀ x, x ∈ U ↔ Pass i p f h (Q k) x) :
    Press (foot D p f h) F := by
  refine ⟨_, rank_foot D p hf h hw hd he, fun k hk0 => ?_⟩
  have hk := hyp k hk0
  refine ⟨foot_antitone p h hk.1.inside.le, ?_⟩
  intro i
  obtain ⟨U, hu, e⟩ := hk.2 i
  refine ⟨U, hu, ?_, ?_⟩
  · rw [FM.le_iff]
    exact fun {x} hx => (e x).mpr (pass_of_mem i p hf h hw _ hx)
  · rw [FM.le_iff]
    exact fun {x} hx => mem_of_pass i D p hf h hw hk.1 ((e x).mp hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
