module

public import OAI.NumberTheory.BSD.C03.Transport.Form
public import OAI.NumberTheory.BSD.C03.Coord.Defs
import OAI.NumberTheory.BSD.C03.Transport.Torsion
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Wire.Unit
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.BSD.C03.Lit.Rank
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.SimpleUnit
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

/-!
# Transport of literal coordinates

We allow the component coordinates to be over varying fields,
assuming that each fixed number field is eventually included.
Use `S : P.Charts` to package the component coordinates, `S.coord`
for the induced coordinates over the whole algebraic closure.

Literal data like spaces and matrices are fixed; their goodness
or budgets need only hold eventually. The ultrafilter for ranks
is the bind of the transport ultrafilter with component ultrafilters.

For preservation of the budget join rule, the issue is that coherent
epis need not be transported. Instead, joint surjectivity of two arrows
into the unit is tested by vanishing of the tensor of their cokernel
arrows. This passes for mono pairs by exactness on short exact sequences.
-/

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter
noncomputable section
public section

theorem OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut.proj_tens_zero_iff {C : Stage} [C.Tensor] (U V : C.unit.Cut) :
    U.proj ⊗ₕ V.proj = 0 ↔ U ⊔ V = ⊤ := by
  have eq : C.unit.unitLeft.hom.map (U.cross V) = U ⊔ V := by
    rw [cross, Hom.map_sup, map_unitLeft_tens, unitLeft_unit, map_unitRight_tens]
  rw [← eq, ← ker_proj_tens_proj]
  constructor
  · intro h
    rw [h, Hom.ker_zero, Hom.map_top, Iso.range_hom]
  · intro h
    have hk : (U.proj ⊗ₕ V.proj).ker = ⊤ := by
      rw [← Hom.comap_map_of_injective C.unit.unitLeft.injective (U.proj ⊗ₕ V.proj).ker, h, Hom.comap_top]
    exact Hom.ext fun x => show x ∈ (U.proj ⊗ₕ V.proj).ker by rw [hk]; trivial

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
  [∀ i, (A i).Tensor] [B.Tensor] (P : Transport u A B)

/-- Preservation of joint surjectivity of monos into the unit. -/
theorem joint_unit
    {X Y : ∀ i, (A i).C.Obj} {x y : B.C.Obj}
    (l : P.C.Link X x) (m : P.C.Link Y y)
    (f : ∀ i, X i ⟶ₒ (A i).C.unit) (hf : ∀ i, Function.Injective (f i))
    (g : ∀ i, Y i ⟶ₒ (A i).C.unit) (hg : ∀ i, Function.Injective (g i))
    (joint : ∀ i, (f i).range ⊔ (g i).range = ⊤) :
    (l.map P.C.unitLink f).range ⊔ (m.map P.C.unitLink g).range = ⊤ := by
  obtain ⟨p, hp⟩ := P.exists_link_coker l P.C.unitLink f _ _
    (fun i => ⟨hf i, (f i).rexact_range⟩) (Hom.rexact_range _)
  obtain ⟨q, hq⟩ := P.exists_link_coker m P.C.unitLink g _ _
    (fun i => ⟨hg i, (g i).rexact_range⟩) (Hom.rexact_range _)
  rw [← Cut.proj_tens_zero_iff, ← (hp.tens hq).eq]
  rw [show (fun i => (f i).range.proj ⊗ₕ (g i).range.proj) = fun i => 0 from
    funext (fun i => (Cut.proj_tens_zero_iff _ _).mpr (joint i))]
  exact Stage.Transport.Link.map_zero ..

open Lit

variable {Ω : ι → Amb}

theorem joint_line
    (c : ∀ i, (A i).Coord (Ω i)) {d e : ∀ i, Budget (Ω i)}
    {x y : B.Form B.G.unit} (h : ∀ i, d i ⊔ e i = 0)
    (hx : P.relForm P.G.unitLink (fun i => (c i).line (d i)) x)
    (hy : P.relForm P.G.unitLink (fun i => (c i).line (e i)) y) :
    ∃ (f : x.bundle ⟶ᵦ B.unit) (g : y.bundle ⟶ᵦ B.unit),
      f.fiber = B.G.unit.id ∧ g.fiber = B.G.unit.id ∧ f.obj.range ⊔ g.obj.range = ⊤ := by
  choose f g hf hg joint using fun i => (c i).line_join (h i)
  refine ⟨hx.link.map P.unit f, hy.link.map P.unit g, ?_, ?_, ?_⟩
  · rw [Link.map_fiber, funext hf]
    exact P.G.unitLink.map_id
  · rw [Link.map_fiber, funext hg]
    exact P.G.unitLink.map_id
  · exact P.joint_unit hx.link.obj hy.link.obj (fun i => (f i).obj)
      (fun i => (f i).injective_iff.mp (by rw [hf]; exact fun _ _ h => h))
      (fun i => (g i).obj)
      (fun i => (g i).injective_iff.mp (by rw [hg]; exact fun _ _ h => h))
      joint

/-- Component coordinates for transport. Each fixed number field
eventually fits in the controlled field. -/
structure Charts (P : Transport u A B) where
  fields : ι → Amb
  c : ∀ i, (A i).Coord (fields i)
  exhausts (K : Amb) [NumberField K] : ∀ᶠ i in (u : Filter ι), K ≤ fields i

namespace Charts

variable {P} (S : P.Charts)
open scoped Topology Classical

@[expose] def budget (d : ∀ i, Budget (S.fields i)) (d' : Budget ⊤) : Prop :=
  ∀ᶠ i in (u : Filter ι), (d i).extend le_top = d'

theorem exists_budget (d' : Budget ⊤) : ∃ d, S.budget d d' := by
  obtain ⟨K, _, _, d, rfl⟩ := d'.exists_extend
  refine ⟨fun i => if h : K ≤ S.fields i then d.extend h else 0, ?_⟩
  exact (S.exhausts K).mono fun i hi => by beta_reduce; rw [dite_eq_left hi]; rfl

variable {d e : ∀ i, Budget (S.fields i)} {d' e' : Budget ⊤}

theorem budget_zero : S.budget (fun _ => 0) 0 :=
  .of_forall fun _ => rfl

theorem budget_add (hd : S.budget d d') (he : S.budget e e') :
    S.budget (fun i => d i + e i) (d' + e') :=
  (hd.and he).mono fun _ h => by rw [Budget.extend_add, h.1, h.2]

theorem budget_le (hd : S.budget d d') (he : S.budget e e') (h : d' ≤ e') :
    ∀ᶠ i in (u : Filter ι), d i ≤ e i :=
  (hd.and he).mono fun _ g => g.1.trans_le (h.trans_eq g.2.symm)

theorem exists_joint (h : d' ⊔ e' = 0) :
    ∃ d e, S.budget d d' ∧ S.budget e e' ∧ ∀ i, d i ⊔ e i = 0 := by
  obtain ⟨d, hd⟩ := S.exists_budget d'
  obtain ⟨e, he⟩ := S.exists_budget e'
  refine ⟨fun i => d i - (d i ⊔ e i), fun i => e i - (d i ⊔ e i), ?_, ?_, ?_⟩
  · exact (hd.and he).mono fun i g => by simp [g.1, g.2, h]
  · exact (hd.and he).mono fun i g => by simp [g.1, g.2, h]
  · intro i; rw [← sup_sub, sub_self]

private theorem law {C : AC} [C.Tensor] (F : C.Form C.G.unit) :
    F.bundle.law = Law.dirac F.mass := by
  have one : F.bundle.rank = 1 := TensorVol.vol_unit
  have h : F.bundle.Semistable F.mass := by
    refine ⟨by rw [one, mul_one]; rfl, fun X => ?_⟩
    rcases (show X = ⊥ ∨ X = ⊤ from C.G.unit_cut X) with rfl|rfl
    · simp
    · simp [show F.bundle.fiber.vol = 1 from one, show F.bundle.mass = F.mass from rfl]
  rw [h.law, one]; simp [Law.amp]

theorem ui_line (hd : S.budget d d') : UI u (fun i => ((S.c i).line (d i)).bundle) := by
  apply Tendsto.law_ui (m := Law.dirac d'.degree)
  exact tendsto_const_nhds.congr' (hd.mono fun i hi => by beta_reduce; rw [law, Coord.mass_line, ← hi]; rfl)

private theorem exists_line (d' : Budget ⊤) :
    ∃ x, ∀ d, S.budget d d' → P.relForm P.G.unitLink (fun i => (S.c i).line (d i)) x := by
  obtain ⟨d, hd⟩ := S.exists_budget d'
  obtain ⟨x, hx⟩ := P.has_form P.G.unitLink (S.ui_line hd)
  refine ⟨x, fun e he => ?_⟩
  obtain ⟨y, hy⟩ := P.has_form P.G.unitLink (S.ui_line he)
  have eq : x = y := le_antisymm
    (hx.le_eventually hy ((S.budget_le hd he le_rfl).mono fun i h => (S.c i).line_mono h))
    (hy.le_eventually hx ((S.budget_le he hd le_rfl).mono fun i h => (S.c i).line_mono h))
  exact eq.symm ▸ hy

def line (d' : Budget ⊤) : B.Form B.G.unit := (S.exists_line d').choose

theorem rel_line (hd : S.budget d d') :
    P.relForm P.G.unitLink (fun i => (S.c i).line (d i)) (S.line d') :=
  (S.exists_line d').choose_spec d hd

theorem line_mono : Monotone S.line := by
  intro d' e' h
  obtain ⟨d, hd⟩ := S.exists_budget d'
  obtain ⟨e, he⟩ := S.exists_budget e'
  exact (S.rel_line hd).le_eventually (S.rel_line he)
    ((S.budget_le hd he h).mono fun i h => (S.c i).line_mono h)

theorem line_zero : S.line 0 = B.unit.form := by
  apply (S.rel_line S.budget_zero).unique
  simp_rw [Coord.line_zero]
  exact P.unit.form

theorem line_add (d' e' : Budget ⊤) : S.line (d' + e') = (S.line d').twist (S.line e') := by
  obtain ⟨d, hd⟩ := S.exists_budget d'
  obtain ⟨e, he⟩ := S.exists_budget e'
  apply (S.rel_line (S.budget_add hd he)).unique
  simp_rw [Coord.line_add]
  exact (S.rel_line hd).twist (S.rel_line he)

theorem mass_line (d' : Budget ⊤) : (S.line d').mass = d'.degree := by
  obtain ⟨d, hd⟩ := S.exists_budget d'
  apply tendsto_nhds_unique (S.rel_line hd).tendsto_mass
  exact tendsto_const_nhds.congr' (hd.mono fun i hi => by beta_reduce; rw [Coord.mass_line, ← hi]; rfl)

theorem line_join (h : d' ⊔ e' = 0) :
    ∃ (f : (S.line d').bundle ⟶ᵦ B.unit) (g : (S.line e').bundle ⟶ᵦ B.unit),
      f.fiber = B.G.unit.id ∧ g.fiber = B.G.unit.id ∧ f.obj.range ⊔ g.obj.range = ⊤ := by
  obtain ⟨d, e, hd, he, hde⟩ := S.exists_joint h
  exact P.joint_line S.c hde (S.rel_line hd) (S.rel_line he)


@[expose] def U : Ultrafilter ℕ+ := u.bind (fun i => (S.c i).U)

theorem large : (S.U : Filter ℕ+) ≤ dlarge := by
  intro s hs
  change ∀ᶠ i in (u : Filter ι), s ∈ ((S.c i).U : Filter ℕ+)
  exact .of_forall fun i => (S.c i).large hs

private theorem tendsto_of {f : ℕ+ → ℝ} {r : ι → ℝ} {x : ℝ}
    (hf : ∀ i, Tendsto f (S.c i).U (𝓝 (r i))) (hx : Tendsto f S.U (𝓝 x)) :
    Tendsto r u (𝓝 x) := by
  intro s hs
  obtain ⟨t, ht, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hs
  have h : ∀ᶠ i in (u : Filter ι), ∀ᶠ D in ((S.c i).U : Filter ℕ+), f D ∈ t := hx ht
  exact h.mono fun i hi => hsub (hc.mem_of_tendsto (hf i) hi)

open Space HeckeWeil.AR

variable {X Y Z X' Y' : Space}

theorem tendsto_rank_map (f : X.Mat Y) :
    Tendsto (fun i => f.rank (S.c i).U) u (𝓝 (f.rank S.U)) :=
  S.tendsto_of (fun i => f.tendsto_rank (S.c i).large) (f.tendsto_rank S.large)

theorem tendsto_rank (X : Space) :
    Tendsto (fun i => ((S.c i).obj X).rank) u (𝓝 (X.rank S.U)) := by
  have h (i) : len (⊤ : ((S.c i).obj X).fiber.Cut) = ((S.c i).obj X).rank := by
    simp [Bundle.rank]
  simpa only [← Coord.len_range _ (Mat.Good.one), Coord.map_one, Hom.range_id,
      Mat.rank_one, h] using S.tendsto_rank_map (1 : X.Mat X)

theorem cost {f : X.Mat Y} (hf : f.Cost d') (hd : S.budget d d') :
    ∀ᶠ i in (u : Filter ι), f.Cost (d i) := by
  obtain ⟨K, _, _, hK⟩ := hf.over_nf
  exact ((S.exhausts K).and hd).mono fun i h =>
    ⟨⟨K, h.1, inferInstance, hK⟩, (show f.Bound ((d i).extend le_top) by rw [h.2]; exact hf.bound)⟩

theorem good {f : X.Mat Y} (hf : f.Good ⊤) :
    ∀ᶠ i in (u : Filter ι), f.Good (S.fields i) := by
  obtain ⟨h, d', hc⟩ := hf
  obtain ⟨d, hd⟩ := S.exists_budget d'
  exact (S.cost hc hd).mono fun i hi => ⟨h, d i, hi⟩

theorem tendsto_law (X : Space) :
    Tendsto (fun i => ((S.c i).obj X).law) u (𝓝 ((1 : Law).amp (X.rank S.U))) := by
  exact (Law.continuous_amp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1 : Law))).prodMk_nhds (S.tendsto_rank X))).congr
      fun i => (Bundle.neutral_iff_law.mp ((S.c i).neutral X)).symm

theorem ui (X : Space) : UI u (fun i => (S.c i).obj X) :=
  (S.tendsto_law X).law_ui

def obj (X : Space) : B.Bundle := P.bundle (S.ui X)

def link (X : Space) : P.Link (fun i => (S.c i).obj X) (S.obj X) :=
  P.root (S.ui X)

theorem neutral (X : Space) : (S.obj X).Neutral := by
  rw [Bundle.neutral_iff_law,
    tendsto_nhds_unique (S.link X).tendsto_rank (S.tendsto_rank X)]
  exact tendsto_nhds_unique (S.link X).tendsto_law (S.tendsto_law X)

def map (f : X.Mat Y) : (S.obj X).fiber ⟶ₒ (S.obj Y).fiber :=
  (S.link X).fiber.map (S.link Y).fiber (fun i => (S.c i).map f)

theorem rel_map (f : X.Mat Y) :
    (S.link X).fiber.relHom (S.link Y).fiber (fun i => (S.c i).map f) (S.map f) :=
  (S.link X).fiber.rel_map _ _

def unitIso : S.obj .unit ≅ᵦ B.unit :=
  (S.link .unit).mapIso P.unit (fun i => (S.c i).unitIso)

def tensIso (X Y : Space) : S.obj (X.tens Y) ≅ᵦ S.obj X ⊗ᵦ S.obj Y :=
  (S.link _).mapIso ((S.link X).tens (S.link Y)) (fun i => (S.c i).tensIso X Y)

theorem rel_unit :
    (S.link .unit).fiber.relIso P.G.unitLink
      (fun i => (S.c i).unitIso.fiber) S.unitIso.fiber :=
  ((S.link .unit).rel_mapIso P.unit _).fiber

theorem rel_tens (X Y : Space) :
    (S.link (X.tens Y)).fiber.relIso ((S.link X).fiber.tens (S.link Y).fiber)
      (fun i => ((S.c i).tensIso X Y).fiber) (S.tensIso X Y).fiber :=
  ((S.link _).rel_mapIso ((S.link X).tens (S.link Y)) _).fiber

@[expose] def coord : B.Coord ⊤ where
  U := S.U
  large := S.large
  obj := S.obj
  map := S.map
  neutral := S.neutral
  unitIso := S.unitIso
  tensIso := S.tensIso
  line := S.line
  line_mono := S.line_mono
  line_zero := S.line_zero
  line_add := S.line_add
  mass_line := S.mass_line
  line_join h := S.line_join h
  map_one X := P.limit.hom_eq (S.rel_map _) (S.link X).fiber.rel_id
    (.of_forall fun i => (S.c i).map_one X)
  map_add hf hg := P.limit.hom_eq (S.rel_map _) ((S.rel_map _).add (S.rel_map _))
    (((S.good hf).and (S.good hg)).mono fun i h => (S.c i).map_add h.1 h.2)
  map_mul hf hg := P.limit.hom_eq (S.rel_map _) ((S.rel_map _).comp (S.rel_map _))
    (((S.good hf).and (S.good hg)).mono fun i h => (S.c i).map_mul h.1 h.2)
  len_range {X Y f} hf := by
    refine tendsto_nhds_unique (P.limit.tendsto_len (S.rel_map f).range)
      ((S.tendsto_rank_map f).congr' ?_)
    exact (S.good hf).mono fun i hi => by
      beta_reduce
      rw [(S.c i).len_range hi, Pi.one_apply, one_mul]
  tens_nat hf hg := P.limit.hom_eq
    ((S.rel_tens _ _).hom.comp (S.rel_map _))
    (((S.rel_map _).tens (S.rel_map _)).comp (S.rel_tens _ _).hom)
    (((S.good hf).and (S.good hg)).mono fun i h => (S.c i).tens_nat h.1 h.2)
  assoc X Y Z := P.limit.hom_eq
    (((S.link X).fiber.rel_id.tens (S.rel_tens Y Z).hom).comp
      ((S.rel_tens _ _).hom.comp (S.rel_map _)))
    (((S.link X).fiber.rel_assoc (S.link Y).fiber (S.link Z).fiber).hom.comp
      (((S.rel_tens X Y).hom.tens (S.link Z).fiber.rel_id).comp (S.rel_tens _ _).hom))
    (.of_forall fun i => (S.c i).assoc X Y Z)
  braid X Y := P.limit.hom_eq
    ((S.rel_tens _ _).hom.comp (S.rel_map _))
    (((S.link X).fiber.rel_braid (S.link Y).fiber).hom.comp (S.rel_tens _ _).hom)
    (.of_forall fun i => (S.c i).braid X Y)
  unitLeft X := P.limit.hom_eq (S.rel_map _)
    ((S.link X).fiber.rel_unitLeft.hom.comp
      ((S.rel_unit.hom.tens (S.link X).fiber.rel_id).comp (S.rel_tens _ _).hom))
    (.of_forall fun i => (S.c i).unitLeft X)
  unitRight X := P.limit.hom_eq (S.rel_map _)
    ((S.link X).fiber.rel_unitRight.hom.comp
      (((S.link X).fiber.rel_id.tens S.rel_unit.hom).comp (S.rel_tens _ _).hom))
    (.of_forall fun i => (S.c i).unitRight X)
  integral {X Y f d'} h hf := by
    obtain ⟨d, hd⟩ := S.exists_budget d'
    rw [← (S.rel_map f).eq]
    exact (S.link X).map_integral_eventually ((S.link Y).twForm (S.rel_line hd)) _
      ((S.cost hf hd).mono fun i hi => (S.c i).integral h hi)

end Charts
end OAI.NumberTheory.BSD.AC.Transport
