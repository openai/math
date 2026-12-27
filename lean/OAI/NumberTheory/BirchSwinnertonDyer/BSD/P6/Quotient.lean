module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Stabilizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth

/-!
# Operating on quotients

Detection data supported over a stable space descend to the quotient by it,
with uniform moment estimates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory BSD.P3.Vol
open CategoryTheory.Preadditive
open scoped ENNReal

variable {X Y Z : RList}

namespace RM

section

open Filter
open scoped Topology

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W W' : C}

/-- A coefficient intertwining. -/
@[expose] def Inter (p : W ⟶ W') (f : RM W X Y) (g : RM W' X Y) : Prop :=
  ∀ i j n, f i j n ≫ p = p ≫ g i j n

namespace Inter

variable {p : W ⟶ W'} {f : RM W X Y} {g : RM W' X Y}

theorem unique [Epi p] (h : Inter p f g)
    {f' : RM W X Y} {g' : RM W' X Y} (h' : Inter p f' g') (e : f = f') :
    g = g' := by
  ext i j; apply Formal.ext; intro n
  rw [← cancel_epi p, ← h, ← h', e]

theorem iff : Inter p f g ↔
    ∀ i j, f i j ≫ Formal.const p = Formal.const p ≫ g i j := by
  refine ⟨fun h i j => ?_, fun h i j n => ?_⟩
  · ext; rw [Formal.const_comp_apply, Formal.comp_const_apply]; exact h ..
  · rw [← Formal.const_comp_apply, ← Formal.comp_const_apply, h]

theorem zero : Inter p (0 : RM W X Y) 0 := by
  refine iff.mpr fun i j => ?_
  erw [zero_apply, zero_apply, Limits.zero_comp, Limits.comp_zero]

theorem add (h : Inter p f g) {f' : RM W X Y} {g' : RM W' X Y} (h' : Inter p f' g') :
    Inter p (f+f') (g+g') := by
  refine iff.mpr fun i j => ?_
  erw [add_apply, add_apply, add_comp, comp_add, iff.mp h, iff.mp h']

theorem sub (h : Inter p f g) {f' : RM W X Y} {g' : RM W' X Y} (h' : Inter p f' g') :
    Inter p (f-f') (g-g') := by
  refine iff.mpr fun i j => ?_
  erw [sub_apply, sub_apply, sub_comp, comp_sub, iff.mp h, iff.mp h']

theorem L (h : Inter p f g) :
    Inter p (f.L Z) (g.L Z) := by
  classical
  intro i j n
  rw [L_apply, L_apply]
  split
  · exact h ..
  · change 0 ≫ p = p ≫ 0; simp

theorem R (h : Inter p f g) :
    Inter p (f.R Z) (g.R Z) := by
  classical
  intro i j n
  rw [R_apply, R_apply]
  split
  · exact h ..
  · change 0 ≫ p = p ≫ 0; simp

theorem LUnit {f : RM W 1 Y} {g : RM W' 1 Y} (h : Inter p f g) :
    Inter p (f.LUnit Z) (g.LUnit Z) := by
  classical
  intro i j n
  rw [LUnit_apply, LUnit_apply]
  split
  · exact h ..
  · change 0 ≫ p = p ≫ 0; simp

variable [CostLinear ℝ C]

theorem diag {a : End W} {b : End W'} (h : a ≫ p = p ≫ b)
    {ha : Tame a} {hb : Tame b} : Inter p (RM.diag X a ha) (RM.diag X b hb) := by
  classical
  refine iff.mpr fun i j => ?_
  rw [diag_apply, diag_apply]
  split
  · erw [sconst, sconst, ← Formal.const_comp, ← Formal.const_comp, h]
  · erw [Limits.zero_comp, Limits.comp_zero]

theorem one : Inter p (1 : RM W X X) 1 := by
  classical
  refine iff.mpr fun i j => ?_
  rw [one_apply, one_apply]
  split
  · change 𝟙 _ ≫ _ = _ ≫ 𝟙 _; simp
  · erw [Limits.zero_comp, Limits.comp_zero]

private theorem has (f : RM W Y Z) (g : RM W X Y) (i j) :
    HasSum (fun k => g k j ≫ f i k) ((f*g) i j) :=
  f.hasSum g i j

theorem mul {f : RM W Y Z} {g : RM W' Y Z} {f' : RM W X Y} {g' : RM W' X Y}
    (h : Inter p f g) (h' : Inter p f' g') :
    Inter p (f*f') (g*g') := by
  refine iff.mpr fun i j => ?_
  apply tendsto_nhds_unique (Formal.tendsto_comp (has f f' i j) tendsto_const_nhds)
  refine (Formal.tendsto_comp tendsto_const_nhds (has g g' i j)).congr fun s => ?_
  rw [sum_comp, comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Category.assoc, ← iff.mp h', Category.assoc, ← iff.mp h, Category.assoc]

end Inter

end

end RM

variable {P : Probe} [P.Saturated] {W : Ban ℝ P}

/-! ### Bounds on a quotient -/

private theorem weight_quotient {I : Type*} (V : I → W.Space)
    {u w : I → ℝ} {f : I → (W ⟶ W)} {g : ∀ i, (V i).quot ⟶ (V i).quot}
    (h : Weight u w f) (e : ∀ i, f i ≫ (V i).π = (V i).π ≫ g i) :
    Weight u w g := by
  rw [weight_iff] at h ⊢
  obtain ⟨p,h⟩ := h
  refine ⟨p+1, fun i r hr => ?_⟩
  let z := w i + p (|u i| + r)
  refine ((V i).ocost_le_π_comp _ (r := z) ?_).trans ?_
  · rw [Bound.Growth.add_apply, Bound.Growth.one_apply]
    dsimp [z]; linarith
  rw [← e]
  exact ((V i).ocost_comp_π ..).trans (h i r hr)

theorem pmWeight_quotient {I : Type*} (V : I → W.Space)
    {u a b w : I → ℝ} {f : I → Series W W} {g : ∀ i, Series (V i).quot (V i).quot}
    (h : PMWeight u a b w f) (e : ∀ i n, f i n ≫ (V i).π = (V i).π ≫ g i n) :
    PMWeight u a b w g := by
  unfold PMWeight at h ⊢
  refine weight_quotient (fun t : PMTest a b => V t.i) h (fun t => ?_)
  rw [moment_eq_sum, moment_eq_sum, sum_comp, comp_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [Linear.smul_comp, e, Linear.comp_smul]

variable {V : W.Space}

theorem tame_quotient {a : W ⟶ W} {b : V.quot ⟶ V.quot}
    (h : Tame a) (e : a ≫ V.π = V.π ≫ b) : Tame b := by
  unfold Tame at h ⊢
  exact weight_quotient (fun _ => V) h (fun _ => e)

private theorem decay_quotient {f : RMat W X Y} {g : RMat V.quot X Y}
    {a gain} (h : f.Decay a gain)
    (e : ∀ i j n, f i j n ≫ V.π = V.π ≫ g i j n) :
    g.Decay a gain := by
  obtain ⟨b,c,hab,hc,h⟩ := h
  exact ⟨b,c,hab,hc,fun z hz hz' =>
    pmWeight_quotient (fun _ => V) (h z hz hz') (fun _ n => e _ _ n)⟩

namespace RM

/-- Descend a matrix whose coefficients preserve V. -/
def quotient (f : RM W X Y) (hf : f.Supported (preserves V)) : RM V.quot X Y where
  mat i j n := Ban.Space.quotMap (f i j n) (hf i j n)
  regular := decay_quotient f.regular (fun _ _ _ => (Ban.Space.π_quotMap ..).symm)

variable {f : RM W X Y}

theorem inter_quotient (hf : f.Supported (preserves V)) :
    Inter V.π f (f.quotient hf) :=
  fun i j n => (Ban.Space.π_quotMap _ (hf i j n)).symm

theorem Rapid.quotient (h : f.Rapid) (hf : f.Supported (preserves V)) :
    (f.quotient hf).Rapid :=
  decay_quotient h (inter_quotient hf)

theorem Flat.quotient (h : f.Flat) (hf : f.Supported (preserves V)) :
    (f.quotient hf).Flat :=
  let ⟨a,ha,h⟩ := h
  ⟨a,ha,decay_quotient h (inter_quotient hf)⟩

end RM

section
open RM (inter_quotient)

/-- Descend a target. -/
@[expose] def Target.quotient (J : Target W) (h : J.Supported (preserves V)) :
    Target V.quot where
  X₁ := J.X₁
  X₂ := J.X₂
  X₃ := J.X₃
  d := J.d.quotient h.d
  e := J.e.quotient h.e
  P₁ := J.P₁.quotient h.P₁
  P₂ := J.P₂.quotient h.P₂
  P₃ := J.P₃.quotient h.P₃
  H := J.H.quotient h.H
  K := J.K.quotient h.K
  zero := ((inter_quotient h.e).mul (inter_quotient h.d)).unique .zero J.zero
  comm_d := ((inter_quotient h.P₂).mul (inter_quotient h.d)).unique
    ((inter_quotient h.d).mul (inter_quotient h.P₁)) J.comm_d
  comm_e := ((inter_quotient h.P₃).mul (inter_quotient h.e)).unique
    ((inter_quotient h.e).mul (inter_quotient h.P₂)) J.comm_e
  idem :=
    let p := inter_quotient h.P₂
    ((p.mul p).sub p).unique
      (((inter_quotient h.d).mul (inter_quotient h.H)).add
        ((inter_quotient h.K).mul (inter_quotient h.e))) J.idem
  flat₁ := J.flat₁.quotient _
  flat₂ := J.flat₂.quotient _
  flat₃ := J.flat₃.quotient _

/-- Descend a detector. -/
@[expose] def Detector.quotient (q : Detector W) (h : q.Supported (preserves V)) :
    Detector V.quot where
  S := q.S
  R := q.R
  T := q.T.quotient h.T
  U := q.U.quotient h.U
  h := q.h.quotient h.h
  Δ := q.Δ.quotient h.Δ
  α := q.α.quotient h.α
  p := Ban.Space.quotMap q.p h.p
  tame := tame_quotient q.tame (Ban.Space.π_quotMap ..).symm
  idem := by
    have e : q.p ≫ q.p = q.p := q.idem
    change _ ≫ _ = _
    rw [← cancel_epi V.π, ← Category.assoc, Ban.Space.π_quotMap, Category.assoc,
      Ban.Space.π_quotMap, ← Category.assoc, e]
  comm := ((inter_quotient h.Δ).mul (inter_quotient h.T)).unique
    ((inter_quotient h.U).mul (inter_quotient h.Δ)) q.comm
  delta_h := ((inter_quotient h.Δ).mul (inter_quotient h.h)).unique
    ((RM.Inter.one.sub (inter_quotient h.U)).mul (inter_quotient h.α)) q.delta_h
  flat_T := q.flat_T.quotient _
  flat_U := q.flat_U.quotient _
  rapid_h := q.rapid_h.quotient _

variable {J : Target W} {q : Detector W}

theorem Detector.quotient_p (h : q.Supported (preserves V)) :
    q.p ≫ V.π = V.π ≫ (q.quotient h).p :=
  (Ban.Space.π_quotMap _ h.p).symm

/-- Descend a certificate. -/
def Cert.quotient (c : Cert q J) (hq : q.Supported (preserves V))
    (hj : J.Supported (preserves V)) (hc : c.Supported (preserves V)) :
    Cert (q.quotient hq) (J.quotient hj) where
  r := c.r.quotient hc.r
  H := c.H.quotient hc.H
  K := c.K.quotient hc.K
  L := c.L.quotient hc.L
  M := c.M.quotient hc.M
  alpha :=
    (((inter_quotient hc.r).mul (inter_quotient hq.α).LUnit).sub
      ((inter_quotient hj.P₂).mul (.diag (Detector.quotient_p hq)))).unique
      (((inter_quotient hj.d).mul (inter_quotient hc.H)).add
        ((inter_quotient hc.K).mul (inter_quotient hj.e))) c.alpha
  delta :=
    ((inter_quotient hc.r).mul (inter_quotient hq.Δ).L).unique
      (((inter_quotient hj.d).mul (inter_quotient hc.L)).add
        ((inter_quotient hc.M).mul (inter_quotient hj.e).R)) c.delta

/-! ### Supports -/

/-- A support induced on a quotient. -/
@[expose] def quotientSupport (V : W.Space) (A : Set (End W)) : Set (End V.quot) :=
  {b | ∃ a ∈ A, a ≫ V.π = V.π ≫ b}

variable {A B : Set (End W)}

theorem CommuteAll.quotient (h : CommuteAll A B) :
    CommuteAll (quotientSupport V A) (quotientSupport V B) := by
  rintro a ⟨a',ha,ea⟩ b ⟨b',hb,eb⟩
  have e : b' ≫ a' = a' ≫ b' := h _ ha _ hb
  change b ≫ a = a ≫ b
  rw [← cancel_epi V.π, ← Category.assoc, ← eb, Category.assoc, ← ea,
    ← Category.assoc, e, Category.assoc, eb, ← Category.assoc, ea, Category.assoc]

theorem RM.Supported.quotient {f : RM W X Y} (h : f.Supported A)
    (hf : f.Supported (preserves V)) :
    (f.quotient hf).Supported (quotientSupport V A) :=
  fun i j n => ⟨_, h i j n, inter_quotient hf i j n⟩

theorem Target.Supported.quotient (h : J.Supported A) (hj : J.Supported (preserves V)) :
    (J.quotient hj).Supported (quotientSupport V A) where
  d := h.d.quotient hj.d
  e := h.e.quotient hj.e
  P₁ := h.P₁.quotient hj.P₁
  P₂ := h.P₂.quotient hj.P₂
  P₃ := h.P₃.quotient hj.P₃
  H := h.H.quotient hj.H
  K := h.K.quotient hj.K

theorem Detector.Supported.quotient (h : q.Supported A) (hq : q.Supported (preserves V)) :
    (q.quotient hq).Supported (quotientSupport V A) where
  T := h.T.quotient hq.T
  U := h.U.quotient hq.U
  h := h.h.quotient hq.h
  Δ := h.Δ.quotient hq.Δ
  α := h.α.quotient hq.α
  p := ⟨_, h.p, quotient_p hq⟩

end

/-! ### Transition maps -/

variable {V' : W.Space} (h : V ≤ V')

/-- Quotient projection for nested spaces. -/
def further : V.quot ⟶ V'.quot :=
  Ban.Space.quotMap (𝟙 W) (by simpa)

theorem π_further : V.π ≫ further h = V'.π := by
  rw [further, Ban.Space.π_quotMap, Category.id_comp]

theorem ocost_further : ocost (further h) 0 = 0 :=
  Ban.Space.ocost_quotMap_eq_zero _ _ (ocost_id _ le_rfl)

theorem tame_further : Tame (further h) :=
  Tame.of_ocost_zero (ocost_further h)

instance : Epi (further h).hom := by
  have e : V.π.hom ≫ (further h).hom = V'.π.hom := by
    rw [← Ban.comp_hom, π_further]
  exact epi_of_epi_fac e

theorem ker_further : Ban.ker (further h) = V'.push V.π := by
  rw [← Ban.Space.push_pull_of_epi V.π (Ban.ker (further h)), ← Ban.ker_comp, π_further,
    Ban.Space.ker_π]

theorem ker_further_sup (B : W.Space) :
    Ban.ker (further (show V ≤ V ⊔ B from le_sup_left)) = B.push V.π := by
  have e := Ban.Space.push_ker V.π
  rw [Ban.Space.ker_π] at e
  rw [ker_further, Ban.Space.push_sup, e, bot_sup_eq]

theorem RM.inter_further {f : RM W X Y}
    (hf : f.Supported (preserves V)) (hf' : f.Supported (preserves V')) :
    Inter (further h) (f.quotient hf) (f.quotient hf') := by
  intro i j n
  rw [← cancel_epi V.π, ← Category.assoc, ← inter_quotient hf,
    Category.assoc, π_further, inter_quotient hf', ← Category.assoc V.π, π_further]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
