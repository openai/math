module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Observable
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Padding
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Nested realization

We realize comparable legal covariances by contexts related by
adding pins, as needed for the PP covariance rule.

Given a weighing context at covariance X we can reach covariance
Y ≥ X: factor the precision reduction X⁻¹ - Y⁻¹ as D D†; we could add
D-columns on display to realize Y, except they must be independent
on hidden anchors. So pad with fresh anchors first; add columns that
are (3/5)D on display, (4/5)1 on fresh anchors.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.PP

variable {I J K : Type} [Finite I] [Finite J] [Finite K]

variable {P : Pins I}

@[expose, instance_reducible] public def tintNat (L : Type) [Finite L] : L ↪ ℕ :=
  let := Fintype.ofFinite L
  (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding

/-- Add pins (on the current anchors). -/
@[expose, instance_reducible] public def append (c : Ctx P) (T : Pins c.I)
    (β : T.J ↪ ℕ) (hs : Sep c.paint β) : Ctx P where
  I := c.I
  shade := c.shade
  P := c.P.cat T
  paint := stitch _ _ hs
  incl := c.incl.trans (c.P.inl _)

public theorem edge_append (c : Ctx P) (T : Pins c.I)
    (β : T.J ↪ ℕ) (hs : Sep c.paint β) (hp : (c.P.cat T).base.PosDef) :
    Edge c (append c T β hs) := by
  let k : c.toDesk.Adds (append c T β hs).toDesk (.refl _) T β := {
    toPinEmb := c.P.inl T
    shade_eq _ := rfl
    paint_eq _ := rfl
    anc_surj := Function.surjective_id
    new := c.P.inr T
    new_anc := rfl
    paint_new _ := rfl
    split := Split.inl_inr ..
  }
  exact ⟨hp, c.I, c.fin, _, _, _, k, rfl⟩

omit [Finite I] in
public theorem exists_factor {A : HMat I} (h : 0 ≤ A) :
    ∃ D : QMat I I, D.cov = A :=
  let ⟨D,e⟩ := HMat.exists_sq h
  ⟨D.adj, by rwa [QMat.cov_adj]⟩

/-- A reader for all new pins suffices. -/
theorem free_split (Q : Pins J) (u : J ↪ K) {T R : Pins K}
    (t : PinSplit (Q.map u) T R)
    (W : QMat T.J K) (hw : W * (QMat.select u).adj = 0) (hr : W * T.mat = 1) :
    ((Q.mapEmb u).trans t.left).Free := by
  have hm : W * (Q.map u).mat = 0 := by
    change W * ((QMat.select u).adj * Q.mat) = 0
    rw [← QMat.mul_assoc, hw, QMat.zero_mul]
  have hw' : W * R.mat = QMat.select t.right.pin := by
    rw [← QMat.mul_one (W * R.mat), ← t.pin.resolution, QMat.mul_add]
    simp only [← QMat.mul_assoc]
    rw [QMat.mul_assoc W, t.left_adj, hm, QMat.zero_mul, zero_add,
      QMat.mul_assoc W, t.right_adj, hr, QMat.one_mul]
  refine ⟨(QMat.select t.right.pin).adj * W, ?_, ?_⟩
  · rw [PinEmb.trans_anc, t.left_anc]
    change (_ : QMat R.J K) * (QMat.select u).adj = 0
    rw [QMat.mul_assoc, hw, QMat.mul_zero]
  · rw [QMat.mul_assoc, hw']
    exact (sub_eq_iff_eq_add'.mpr t.pin.resolution.symm).symm

variable {X Y : HMat I}

@[instance_reducible] def fam (D : QMat K I) : Pins K :=
  let := Fintype.ofFinite I
  ⟨I, D⟩

/-- Realize covariance by adding columns directly on display. -/
theorem raise (hx : X.PosDef) (h : X ≤ Y) :
    ∃ D : QMat I I, ((fam D).res X).PosDef ∧ (fam D).after X = Y := by
  obtain ⟨D,hd⟩ := exists_factor (sub_nonneg.mpr (hx.inv_anti h))
  have hy := hx.of_le h
  have he : X = (fam D).before Y := by
    change X = (Y⁻¹ + D.cov)⁻¹
    rw [hd, add_sub_cancel, hx.inv_inv]
  rw [he]
  exact ⟨D, (fam D).res_before_pos hy, (fam D).after_before hy⟩

/-- Modify using fresh anchors. -/
theorem raise_fresh (A : HMat K) (f : I ↪ K) (V : QMat I K)
    (hx : A.select f = X)
    (ha : A.PosDef)
    (hv : V * V.adj = 1)
    (hd : QMat.select f * V.adj = 0)
    (hf : A.mat * V.adj = V.adj)
    (h : X ≤ Y) :
    ∃ T : QMat K I,
      ((5/4 : ℝ) • V) * T = 1 ∧
      ((fam T).res A).PosDef ∧ ((fam T).after A).select f = Y := by
  have hxp : X.PosDef := hx ▸ ha.select f.injective
  obtain ⟨D, hp, he⟩ := raise hxp h
  let T := (3/5 : ℝ) • ((QMat.select f).adj * D) + (4/5 : ℝ) • V.adj
  have hscale : (fam T).res A = (9/25 : ℝ) • ((fam D).res X) := by
    change (1 : HMat I) - A.pull T = (9/25 : ℝ) • (1 - X.pull D)
    unfold T
    hmat [hx,hv,hd,hf]
  have hp' : ((fam T).res A).PosDef := hscale.symm ▸ hp.smul (by norm_num)
  have hi : ((fam T).res A)⁻¹ = (25/9 : ℝ) • ((fam D).res X)⁻¹ := by
    apply HMat.ext
    apply QMat.inv_eq_of_mul_eq_one
    rw [hscale]
    hmat [hp.mul_inv]
  refine ⟨T, by unfold T; qmat [hv,hd], hp', ?_⟩
  rw [← he, (fam T).after_eq ha hp', (fam D).after_eq hxp hp, hi]
  have he' : QMat.select f * A.mat * (fam T).mat = (3/5 : ℝ) • (X.mat * (fam D).mat) := by
    change QMat.select f * A.mat * T = (3/5 : ℝ) • (X.mat * D)
    unfold T
    hmat [hx,hd,hf]
  hmat [hx,he']

/-- Pad a weighing context and then add hidden pins. -/
theorem grow {c : Ctx P} (w : c.Weighs X) (h : X ≤ Y)
    {L : Type} [Fintype L] (σ : L ↪ ℕ)
    {u : c.I ↪ L} {v : I ↪ L} (hs : Split u v) :
    ∃ d : Ctx P, d.Weighs Y ∧ Edge (c.pad u σ) d := by
  let c₁ := c.pad u σ
  have w₁ : c₁.Weighs X := w.pad u σ
  have hd : QMat.select c₁.incl.anc * (QMat.select v).adj = 0 := by
    change QMat.select (u ∘ c.incl.anc) * (QMat.select v).adj = 0
    rw [← QMat.select_mul, QMat.mul_assoc, hs.orthogonal, QMat.mul_zero]
  have hf : (c.P.map u).floor.mat * (QMat.select v).adj = (QMat.select v).adj := by
    rw [Pins.floor_map_formula _ _ w.pos]
    hmat [hs.orthogonal]
  obtain ⟨M,hr,hp,he⟩ := raise_fresh _ _ _ w₁.seen w₁.pos.inv
    (QMat.select_mul_adj v.injective) hd hf h
  let T := fam M
  let t := c₁.P.split T
  obtain ⟨β,hβ⟩ := exists_sep (κ := T.J) c₁.paint
  have hb : (c₁.P.cat T).base.PosDef := t.base_pos_iff.mpr ⟨w₁.pos, hp⟩
  refine ⟨append c₁ T β hβ, Ctx.weighs_iff.mpr ⟨hb, ?_, ?_⟩, edge_append _ _ _ _ hb⟩
  · have hw : ((5/4 : ℝ) • QMat.select v) * (QMat.select u).adj = 0 := by
      rw [QMat.smul_mul, hs.symm.orthogonal, smul_zero]
    change ((c.incl.trans (c.P.mapEmb u)).trans t.left).Free
    rw [PinEmb.trans_assoc]
    exact w.free.trans (free_split c.P u t _ hw hr)
  · change (c₁.P.cat T).floor.select c₁.incl.anc = Y
    rw [t.floor_after w₁.pos]
    exact he

theorem nested_of_weighs {c : Ctx P} (w : c.Weighs X) (h : X ≤ Y) :
    ∃ c d : Ctx P, c.Weighs X ∧ d.Weighs Y ∧ Edge c d := by
  let := Fintype.ofFinite I
  obtain ⟨d,wd,e⟩ := grow w h (tintNat _) (Split.inl_inr _ _)
  exact ⟨_, d, w.pad _ _, wd, e⟩

public theorem nested (hx : P.Legal X) (h : X ≤ Y) :
    ∃ c d : Ctx P, c.Weighs X ∧ d.Weighs Y ∧ Edge c d := by
  let := Fintype.ofFinite I
  let c : Ctx P := {
    I := I
    shade := tintNat _
    P := P
    paint := tintNat _
    incl := .refl P
  }
  have w : c.Weighs P.floor :=
    Ctx.weighs_iff.mpr ⟨hx.base_pos, PinEmb.free_refl P, HMat.select_id _⟩
  obtain ⟨_,_,_,w',_⟩ := nested_of_weighs w hx.floor_le
  exact nested_of_weighs w' h

end OAI.NumberTheory.BSD.RADCOM.C10.PP
