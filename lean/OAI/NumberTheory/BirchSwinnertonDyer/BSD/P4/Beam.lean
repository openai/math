module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Inscription
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Retreat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound

/-! ## Rows and columns -/

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X Y : C}

structure BiChart (r : ι → (X ⟶ Y)) (c : ι → (Y ⟶ X)) : Prop where
  col_row (i j) : c i ≫ r j = if i = j then 𝟙 _ else 0
  sum : ∑ i, r i ≫ c i = 𝟙 _

def IsChart (r : ι → (X ⟶ Y)) : Prop := ∃ c, BiChart r c

variable {r : ι → (X ⟶ Y)} {c : ι → (Y ⟶ X)}

namespace BiChart

lemma isChart (h : BiChart r c) : IsChart r := ⟨_, h⟩

lemma map (h : BiChart r c) (F : C ⥤ D) [F.Additive] :
    BiChart (fun i => F.map (r i)) (fun i => F.map (c i)) where
  col_row i j := by rw [← F.map_comp, h.col_row]; split <;> simp
  sum := by simp only [← F.map_comp, ← F.map_sum, h.sum, F.map_id]

lemma of_map (F : C ⥤ D) [F.Additive] [F.Faithful]
    (h : BiChart (fun i => F.map (r i)) (fun i => F.map (c i))) :
    BiChart r c where
  col_row i j := by
    apply F.map_injective
    rw [F.map_comp, h.col_row]; split <;> simp
  sum := by
    apply F.map_injective
    simp only [F.map_sum, F.map_comp, h.sum, F.map_id]

lemma reframe (h : BiChart r c) {X' Y' : C} (a : X ≅ X') (b : Y ≅ Y') :
    BiChart (fun i => a.inv ≫ r i ≫ b.hom) (fun i => b.inv ≫ c i ≫ a.hom) where
  col_row i j := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (c i), h.col_row]
    split <;> simp
  sum := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (r _), ← Preadditive.sum_comp, h.sum]
    simp

end BiChart

namespace IsChart

variable (h : IsChart r)

/-- Chosen (unique) columns. -/
def col (h : IsChart r) : ι → (Y ⟶ X) := h.choose

include h

lemma bi : BiChart r h.col := h.choose_spec

lemma ext {Z : C} {f g : Z ⟶ X} (e : ∀ i, f ≫ r i = g ≫ r i) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← h.bi.sum,
      Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [← Category.assoc, e]

lemma unique (e : BiChart r c) : c = h.col :=
  funext fun _ => h.ext fun i => by rw [e.col_row, h.bi.col_row]

lemma map (F : C ⥤ D) [F.Additive] : IsChart (fun i => F.map (r i)) :=
  (h.bi.map F).isChart

lemma col_natural {X' Y' : C} {r' : ι → (X' ⟶ Y')}
    (h' : IsChart r') (a : X ⟶ X') (b : Y ⟶ Y')
    (e : ∀ i, a ≫ r' i = r i ≫ b) (i) : h.col i ≫ a = b ≫ h'.col i := by
  refine h'.ext fun j => ?_
  rw [Category.assoc, Category.assoc, e, ← Category.assoc (h.col i), h.bi.col_row, h'.bi.col_row]
  split <;> simp

lemma reframe {X' Y' : C} {r' : ι → (X' ⟶ Y')} (a : X ≅ X') (b : Y ≅ Y')
    (e : ∀ i, a.hom ≫ r' i = r i ≫ b.hom) : IsChart r' := by
  have : r' = fun i => a.inv ≫ r i ≫ b.hom := by funext i; rw [← e, Iso.inv_hom_id_assoc]
  rw [this]
  exact (h.bi.reframe a b).isChart

lemma pre {X' : C} (f : X' ⟶ X) [IsIso f] : IsChart (fun i => f ≫ r i) :=
  h.reframe (asIso f).symm (.refl _) (by simp)

omit h

lemma of_map (F : C ⥤ D) [F.Additive] [F.Faithful] [F.Full]
    (w : IsChart (fun i => F.map (r i))) : IsChart r :=
  ⟨fun i => F.preimage (w.col i), BiChart.of_map F (by simp only [F.map_preimage]; exact w.bi)⟩

end IsChart
end

namespace WX

variable {C : Context} (W : WX C)

/-- Positive letter at cutoff c. -/
abbrev postWord (r : W.I) (V : Primary) (c : W.α → ℝ) (i : W.α) :=
  Wrd.ins (.plus V) r (c i)

lemma valid_postWord (l : W.b.Light) (r : W.I) (V : Primary)
    {c : W.α → ℝ} (hc : Lin W.b.u c) :
    W.Valid (W.postWord r V c) :=
  ModelPlan.Valid.ins l W.allows (C.model.mem_alphabet _) _ hc

lemma valid_paper : W.Valid 1 := ModelPlan.Valid.one W.b W.allows

local notation "Tint" => LocallyConstant ArchSector ℤ

/-- Betti row recipe. -/
abbrev barInk (r : W.I) (V : Primary) (c : W.α → ℝ) (k : V.obj.ι) :
    W.SunInk r (W.postWord r V c) 1 where
  op t i := .prismRow V r (c i) (t.atIndex i) k
  mat _ p a := Matrix.of fun _ j => V.obj.act p (ArchSector.ofRep (a r)).gal k j

/-- Sector action recipe. -/
abbrev zoneInk (r : W.I) (φ : Tint) : W.SunInk r 1 1 where
  op t i := (WAtom.archWeight 1 r (t.atIndex i) φ).op
  mat _ _ a := Matrix.of fun _ _ => φ (ArchSector.ofRep (a r))

lemma good_bar (l : W.b.Light) (r : W.I) (V : Primary)
    {c : W.α → ℝ} (hc : Lin W.b.u c) (k) :
    (W.barInk r V c k).Good where
  works _ := W.works_prismRow l V r hc _ k
  matrix _ := by funext i p a; ext; exact WOp.mat_prismRow ..

lemma good_zone (r : W.I) (φ : Tint) : (W.zoneInk r φ).Good where
  works t := by
    have := W.basic
    exact Station.Basic.archWeight W.valid_paper r t φ φ.isLocallyConstant
  matrix _ := by
    funext i p a
    ext ⟨⟩ ⟨⟩
    simp [rune]

variable (N : W.α → ℝ) (ps : List (Cut W.T))

/-- Hard Betti row. Meaningful whenever some arch pin kills. -/
abbrev bar (r : W.I) (V : Primary) (c : W.α → ℝ) (k : V.obj.ι) :=
  (W.barInk r V c k).arrow N ps

/-- Hard sector scalar. -/
abbrev zone (r : W.I) (φ : Tint) :=
  (W.zoneInk r φ).arrow N ps

variable {W N ps}

/-- Global recipe in hard precision (fee zero). -/
abbrev mural (W : WX C) (N : W.α → ℝ) (ps)
    {x y : W.α → Wrd W.I} (op : ∀ i, WOp (x i) (y i)) :
    W.stone N ps x ⟶ W.stone N ps y :=
  (W.shPrec N).map (W.runG (.rat _) ps 0 op).nat

lemma Stele.inscribed_mural (S : W.Stele N ps)
    {x y : W.α → Wrd W.I} {op : ∀ i, WOp (x i) (y i)}
    (h : W.station.Works .glob 0 op) :
    S.Inscribed (W.mural N ps op) (rune op) := by
  rw [mural, ← paid_nat]
  exact (S.certify_global h).nat

namespace Gnomon

variable {r : W.I}
variable (g : W.Gnomon N ps r) (l : W.b.Light)

include l in
lemma bar_cert (V : Primary) {c : W.α → ℝ} (hc : Lin W.b.u c) (k) :
    g.stele.Inscribed (W.bar N ps r V c k) (W.barInk r V c k).mat :=
  (W.good_bar l r V hc k).inscribed g

lemma zone_cert (φ) :
    g.stele.Inscribed (W.zone N ps r φ) (W.zoneInk r φ).mat :=
  (W.good_zone r φ).inscribed g

variable {c d : W.α → ℝ}
include g l

lemma bar_inc (V : Primary) (hc : Lin W.b.u c) (hd : Lin W.b.u d)
    {op : ∀ i, WOp (W.postWord r V c i) (W.postWord r V d i)}
    (h : W.station.Works .glob 0 op)
    (m : ∀ i p a, (op i).mat p a = 1) (k) :
    W.mural N ps op ≫ W.bar N ps r V d k = W.bar N ps r V c k := by
  refine ((g.stele.inscribed_mural h).comp (g.bar_cert l V hd k)).eq
    (g.bar_cert l V hc k) ?_
  intro i p a _
  rw [rune, m, Matrix.mul_one]
  rfl

lemma bar_unit (hc : Lin W.b.u c)
    {op : ∀ i, WOp (W.postWord r .unit c i) 1}
    (h : W.station.Works .glob 0 op)
    (m : ∀ i p a, (op i).mat p a = 1) (k) :
    W.bar N ps r .unit c k = W.mural N ps op := by
  refine (g.bar_cert l _ hc k).eq (g.stele.inscribed_mural h) ?_
  intro i p a _
  rw [rune, m]
  cases k
  ext ⟨⟩ ⟨⟩
  rfl

/-- Geometric coefficient formula (including ordinary equivariant case).
`φ` are the labels of row k. -/
lemma bar_geo (V Y : Primary) (hc : Lin W.b.u c) (hd : Lin W.b.u d)
    {op : ∀ i, WOp (W.postWord r V c i) (W.postWord r Y d i)}
    (h : W.station.Works .glob 0 op)
    (f : V.obj.GeoMap Y.obj)
    (m : ∀ i p a, (op i).mat p a = f.matrix.castInt _)
    (k : Y.obj.ι)
    (φ : V.obj.ι → Tint) (lab : ∀ j γ, φ j γ = f.conj γ.gal k j) :
    W.mural N ps op ≫ W.bar N ps r Y d k =
      ∑ j, W.bar N ps r V c j ≫ W.zone N ps r (φ j) := by
  refine ((g.stele.inscribed_mural h).comp (g.bar_cert l Y hd k)).eq
    (.sum h.src W.valid_paper fun j =>
      (g.bar_cert l V hc j).comp (g.zone_cert (φ j))) ?_
  intro i p a _
  rw [rune, m, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  ext ⟨⟩ j
  rw [Matrix.sum_apply]
  let γ := ArchSector.ofRep (a r)
  change (Y.obj.act p γ.gal * f.matrix.castInt ℤ_[p]) k j = _
  rw [f.spec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  erw [Matrix.mul_apply, Fintype.sum_unique (ι := Unit)]
  rw [Matrix.castInt, Matrix.map_apply, ← lab]
  rfl

/-! ## Invertibility -/

variable (V : Primary) (hc : Lin W.b.u c)

omit g l in
abbrev columnLabel (W : WX C) (r : W.I) (V : Primary) (c : W.α → ℝ) (j : V.obj.ι) :
    W.Insignia 1 (W.postWord r V c) :=
  fun _ p a => Matrix.of fun k _ => V.obj.act p (ArchSector.ofRep (a r)).gal⁻¹ k j

include hc

lemma column_short (small : Poly W.b.u (fun i => g.t.val i / Real.exp (c i))) (j) :
    ∃ v, g.stele.Inscribed v (columnLabel W r V c j) := by
  have h := W.works_prismCol l V r hc g.t small j
  refine ⟨_, (g.access.certify h).nat.replace ?_⟩
  intro i p a _
  ext
  exact WOp.mat_prismCol ..

lemma column_bar {j v} (hv : g.stele.Inscribed v (columnLabel W r V c j)) (k) :
    v ≫ W.bar N ps r V c k = if j = k then 𝟙 _ else 0 := by
  have e := hv.comp (g.bar_cert l V hc k)
  let m : W.Insignia 1 1 := if j = k then 1 else 0
  refine e.eq (M' := m) ?_ ?_
  · unfold m
    split
    · exact .id W.valid_paper
    · exact .zero W.valid_paper W.valid_paper
  intro i p a _
  ext ⟨⟩ ⟨⟩
  let γ := (ArchSector.ofRep (a r)).gal
  change (V.obj.act p γ * V.obj.act p γ⁻¹) k j = _
  rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
  by_cases h : j = k
  · simp [m, h]
  · simp [m, h, Ne.symm h]

lemma sum_bar_column {v : V.obj.ι → (W.stone N ps 1 ⟶ W.stone N ps _)}
    (hv : ∀ j, g.stele.Inscribed (v j) (columnLabel W r V c j)) :
    ∑ j, W.bar N ps r V c j ≫ v j = 𝟙 _ := by
  have hx := W.valid_postWord l r V hc
  have e := Stele.Inscribed.sum hx hx fun j => (g.bar_cert l V hc j).comp (hv j)
  refine e.eq (.id hx) ?_
  intro i p a _
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  ext k j
  rw [Matrix.sum_apply]
  let γ := (ArchSector.ofRep (a r)).gal
  trans (V.obj.act p γ⁻¹ * V.obj.act p γ) k j
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    erw [Matrix.mul_apply, Fintype.sum_unique (ι := Unit)]
    rfl
  · rw [← map_mul, inv_mul_cancel, map_one]; rfl

lemma chart_short (small : Poly W.b.u (fun i => g.t.val i / Real.exp (c i))) :
    IsChart (W.bar N ps r V c) := by
  choose v hv using g.column_short l V hc small
  exact ⟨v, fun i => g.column_bar l V hc (hv i), g.sum_bar_column l V hc hv⟩

/-- To be a chart at low cutoff, suffices to have upward isomorphisms.
Go high enough that this pin is short. -/
lemma chart_of_rise
    (iso : ∀ d : W.α → ℝ, Lin W.b.u d → c ≤ d →
      ∃ f, IsIso f ∧ ∀ k, f ≫ W.bar N ps r V d k = W.bar N ps r V c k) :
    IsChart (W.bar N ps r V c) := by
  let d := fun i => max (c i) (ell (g.t.val i))
  have ht : ExpLin W.b.u (fun i => g.t.val i) := g.t.val.controlled
  have hd : Lin W.b.u d := hc.max ht.ell
  have small : Poly W.b.u (fun i => g.t.val i / Real.exp (d i)) := by
    refine (Poly.const W.b.u 1).of_le fun i => ?_
    rw [abs_one, abs_div, abs_of_pos (Real.exp_pos _),
        div_le_one (Real.exp_pos _)]
    refine le_trans ?_ (Real.exp_le_exp.mpr (show ell _ ≤ d i from le_max_right ..))
    rw [exp_ell]
    linarith
  obtain ⟨f, _, e⟩ := iso d hd (fun _ => le_max_left ..)
  rw [← funext e]
  exact (g.chart_short l V hd small).pre f

end Gnomon

/-! ## Application to a bead -/

end WX

open LegTwist Bead

/-- A pin-to-precision allowance independent of thickness and window. -/
def Bead.Spec.beamCost (s : Spec) (C : Context) : ℝ :=
  C.bulkRate * Real.exp s.hi

lemma Bead.Spec.beamCost_pos (s : Spec) (C : Context) :
    0 < s.beamCost C :=
  mul_pos (zero_lt_one.trans_le C.one_le_bulkRate) (Real.exp_pos _)

namespace WX

open QSlot

variable {C : Context} (W : WX C)

/-- Precision profile used for hard Betti rows. -/
structure Radiant (N : W.α → ℝ) : Prop where
  light : W.b.Light
  nn : 0 ≤ N
  bound : ExpLin W.b.u N

variable {W} {N : W.α → ℝ}

namespace Stair

variable (a : W.Stair)

/-- A bead is a multiple of the stair cut. Hard chisel bound for such multiples. -/
lemma sun (h : W.Radiant N) (τ : ℕ) (t : W.SunSpan)
    (long : ∀ i, a.per i * N i ≤ t.val i)
    {ps} (mem : τ • a.cut ∈ ps) :
    W.Chisel N ((Gate.arch a.x t).cuts W.dial) ps := by
  rw [W.sunCuts]
  intro w hw p hp
  obtain rfl := List.mem_singleton.mp hp
  exact (a.retreat' h.nn (p := W.archPole t)
    (fun i => smul_le_smul_of_nonneg_right (long i) Pole.H_nonneg) τ).killed
      (W.shelf ps w) hw ((W.stoneπ_quot N ps w).killed mem)

/-- A stair cutoff on a bead disjoint and below is invertible. -/
lemma bead_increase (s : Spec) (τ : ℕ) (low : ∀ i, s.hi ≤ a.q i)
    {w} (hw : W.Valid w) (m : ℕ) :
    IsIso (increase (QSlot (W.XQ w) [W.beadCut a.light a.x s τ]) (m • a.cut)) := by
  rw [show m • a.cut = legCut a.x (m • a.band) from Subtype.ext (map_nsmul ..).symm]
  refine W.sep_rat a.light hw a.x (W.beadFibre a.light s τ) (m • a.band) ?_
  intro i z
  rcases le_or_gt s.hi z with h|h
  · left
    change (τ • Leg.band s.lo s.hi) z = 0
    rw [Leg.nsmul_apply, Leg.band_apply, ite_eq_left h, ite_eq_left (s.lt.le.trans h), sub_self, smul_zero]
  · right
    have lt := h.trans_le (low i)
    change (m • a.band.val i) z = 0
    rw [Leg.nsmul_apply, band_val, Leg.band_apply,
      ite_eq_right lt.not_ge, ite_eq_right (lt.trans_le (a.le i)).not_ge, sub_self, smul_zero]

abbrev beadRise (s : Spec) (τ : ℕ) (V : Primary) :=
  (W.runG (.rat _) [W.beadCut a.light a.x s τ] 0 (a.rise V)).nat

lemma iso_beadRise (s : Spec) (τ : ℕ) (low : ∀ i, s.hi ≤ a.q i) (V : Primary) :
    IsIso (a.beadRise s τ V) := by
  have hv : ∀ z, IsIso ((a.beadRise s τ V).app z) := by
    intro z
    refine (((a.exchange V).invertedG (.rat _)).qslot _).iso_at (a := V.height • a.cut) (zero_add _)
      (fun d => ?_) (fun d => ?_) (add_zero z)
    · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        (a.bead_increase s τ low (a.valid_lo V) _) d
    · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        (a.bead_increase s τ low (a.valid_hi V) _) d
  exact NatIso.isIso_of_isIso_app _

end Stair

namespace Radiant

variable (h : W.Radiant N) (r : W.I) (s : Spec) (τ : ℕ)

lemma bead_chisel {ps} (mem : W.beadCut h.light r s τ ∈ ps)
    (t : W.SunSpan) (long : ∀ i, s.beamCost C * N i ≤ t.val i) :
    W.Chisel N ((Gate.arch r t).cuts W.dial) ps := by
  let a : W.Stair := ⟨r,fun _ => s.lo,fun _ => s.hi,h.light,.const ..,.const ..,fun _ => s.lt.le⟩
  have e : τ • a.cut = W.beadCut h.light r s τ := by
    apply Subtype.ext
    change τ • oneLeg r a.band.val = _
    rw [coe_beadCut, map_nsmul, map_nsmul]
    rfl
  exact a.sun h τ t long (e.symm ▸ mem)

/-- Canonical long pin. Compatible for every reduction in precision. -/
def span : W.SunSpan :=
  ⟨⟨fun i => s.beamCost C * N i, (ExpLin.const ..).mul h.bound⟩,
    fun i => mul_nonneg (s.beamCost_pos C).le (h.nn i)⟩

def shadow {ps} (mem : W.beadCut h.light r s τ ∈ ps) :
    W.Gnomon N ps r :=
  ⟨h.span s, h.bead_chisel r s τ mem _ fun _ => le_rfl⟩

def mast : W.Gnomon N [W.beadCut h.light r s τ] r :=
  h.shadow r s τ (List.mem_singleton_self _)

/-- Hard Betti chart at any cutoff above the bead. -/
lemma chart_above (V : Primary) {c} (hc : Lin W.b.u c)
    (low : ∀ i, s.hi ≤ c i) :
    IsChart (W.bar N [W.beadCut h.light r s τ] r V c) := by
  refine (h.mast r s τ).chart_of_rise h.light V hc ?_
  intro d hd le
  let a : W.Stair := ⟨r,c,d,h.light,hc,hd,le⟩
  refine ⟨_, ?_, (h.mast r s τ).bar_inc h.light V hc hd
    (a.exchange V).works (fun _ _ _ => WOp.mat_cutoff ..)⟩
  have := a.iso_beadRise s τ low V
  exact inferInstanceAs (IsIso ((W.shPrec N).map (a.beadRise s τ V)))

lemma chart (V : Primary) :
    IsChart (W.bar N [W.beadCut h.light r s τ] r V (fun _ => s.hi)) :=
  h.chart_above r s τ V (.const ..) (fun _ => le_rfl)

end Radiant
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
