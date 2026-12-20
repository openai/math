module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Theory
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Covariance
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Nested
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Padding
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.PP

variable {I K : Type} [Finite I] [Fintype K]

namespace Diamond

variable {X Y : HMat I}

theorem one_inv : (1 : HMat K)⁻¹ = 1 := by
  hmat [(HMat.posDef_one (ι := K)).mul_inv]

/-- Any >=1 full covariance is realized by pins. -/
theorem realize {C : HMat K} (h : 1 ≤ C) :
    ∃ T : Pins K, T.base.PosDef ∧ T.floor = C := by
  have hi := HMat.posDef_one.inv_anti h
  rw [one_inv] at hi
  obtain ⟨D,e⟩ := exists_factor (sub_nonneg.mpr hi)
  let T : Pins K := ⟨K,D⟩
  have ht : T.base = C⁻¹ := by
    change 1 - D.cov = _
    rw [e, sub_sub_cancel]
  have hc := HMat.posDef_one.of_le h
  refine ⟨T, ht.symm ▸ hc.inv, ?_⟩
  rw [Pins.floor, ht, hc.inv_inv]

variable {f : I ↪ K} {P : Pins K}

/-- Compression formula for X - 1. -/
theorem compression (f : I ↪ K) (hp : P.base.PosDef) :
    (P.res 1).PosDef ∧
    P.floor.select f = 1 + (P.res 1)⁻¹.push (QMat.select f * P.mat) := by
  have hr := (P.precision_sub_iff.mp hp).2
  rw [one_inv] at hr
  have he : P.after 1 = P.floor := by rw [Pins.after, one_inv]; rfl
  refine ⟨hr, ?_⟩
  rw [← he, P.after_eq HMat.posDef_one hr]
  hmat [QMat.select_mul_adj f.injective]

variable {M : HMat I} {Z : QMat K I}

/-- Schur complement test for adding P over the third. -/
theorem residual (hp : P.base.PosDef)
    (hy : (M + 1 - P.floor.select f).PosDef)
    (hz : Z.adj * P.mat = -(QMat.select f * P.mat)) :
    M.PosDef ∧ (P.res (1 + M⁻¹.push Z)).PosDef := by
  obtain ⟨hr,he⟩ := compression f hp
  have hEq : P.res (1 + M⁻¹.push Z) =
      P.res 1 - M⁻¹.pull (QMat.select f * P.mat) := by
    unfold Pins.res
    hmat [hz]
  rw [hEq, pd_dual]
  refine ⟨hr, ?_⟩
  have hEq' : M + 1 - P.floor.select f =
      M - (P.res 1)⁻¹.pull (QMat.select f * P.mat).adj := by hmat [he]
  rwa [← hEq']

/-- Adding P over the third does not change displayed covariance. -/
theorem after (hm : M.PosDef) (hs : QMat.select f * Z = M.mat)
    (hz : Z.adj * P.mat = -(QMat.select f * P.mat))
    (hr : (P.res (1 + M⁻¹.push Z)).PosDef) :
    (P.after (1 + M⁻¹.push Z)).select f = (1 + M⁻¹.push Z).select f := by
  let C := 1 + M⁻¹.push Z
  have he : QMat.select f * C.mat * P.mat = 0 := by
    unfold C
    hmat [hm.mul_inv,hs,hz]
  have hc : C.PosDef := HMat.posDef_one.of_le
    (le_add_of_nonneg_right (HMat.push_nonneg hm.inv.nonneg _))
  change (P.after C).select f = C.select f
  rw [P.after_eq hc hr]
  hmat [he]

/-- A reader that kills the other pins (as well as displayed anchors). -/
def Readable (f : I ↪ K) (P Q : Pins K) : Prop :=
  ∃ R : QMat P.J K, R * (QMat.select f).adj = 0 ∧ R * P.mat = 1 ∧ R * Q.mat = 0

variable {Q : Pins K}

omit [Fintype K] in
theorem tilt (M : HMat I) (hp : Readable f P Q) (hq : Readable f Q P) :
    ∃ Z : QMat K I,
      QMat.select f * Z = M.mat ∧
      Z.adj * P.mat = -(QMat.select f * P.mat) ∧
      Z.adj * Q.mat = -(QMat.select f * Q.mat) := by
  obtain ⟨R,r₀,r₁,r₂⟩ := hp
  obtain ⟨T,t₀,t₂,t₁⟩ := hq
  refine ⟨(QMat.select f).adj * M.mat -
    (P.mat * R + Q.mat * T).adj * (QMat.select f).adj * (M.mat + 1), ?_, ?_, ?_⟩
  · qmat [r₀,t₀,QMat.select_mul_adj f.injective]
  · qmat [r₁,t₁]
  · qmat [r₂,t₂]

/-- Adding P over T retains positivity and covariance. -/
def CanAdd (f : I ↪ K) (T P : Pins K) : Prop :=
  (P.res T.floor).PosDef ∧ (P.after T.floor).select f = T.floor.select f

/-- Build the third list, joining each. -/
theorem third (hp : P.base.PosDef) (hq : Q.base.PosDef)
    (rp : Readable f P Q) (rq : Readable f Q P)
    (yp : (Y - P.floor.select f).PosDef) (yq : (Y - Q.floor.select f).PosDef) :
    ∃ T : Pins K, T.base.PosDef ∧ T.floor.select f = Y ∧ CanAdd f T P ∧ CanAdd f T Q := by
  let M := Y - 1
  have he : M + 1 = Y := sub_add_cancel ..
  obtain ⟨Z,hs,zp,zq⟩ := tilt M rp rq
  rw [← he] at yp yq
  obtain ⟨hm,hr⟩ := residual hp yp zp
  have hr' := (residual hq yq zq).2
  obtain ⟨T,ht,hc⟩ := realize (le_add_of_nonneg_right (HMat.push_nonneg hm.inv.nonneg Z))
  refine ⟨T, ht, ?_, ?_, ?_⟩
  · rw [hc, ← he]
    hmat [hm.mul_inv,hs,QMat.select_mul_adj f.injective]
  · rw [CanAdd,hc]; exact ⟨hr, after hm hs zp hr⟩
  · rw [CanAdd,hc]; exact ⟨hr', after hm hs zq hr'⟩

/-! ## Contexts -/

/-- Naked context. -/
@[instance_reducible]
def plain (σ : K ↪ ℕ) (f : I ↪ K) (T : Pins K) (β : T.J ↪ ℕ) :
    Ctx (Pins.empty I) where
  I := K
  shade := σ
  P := T
  paint := β
  incl := ⟨f, show Empty ↪ _ from .ofIsEmpty, QMat.ext fun _ j => Empty.elim j⟩

/-- The matrix test gives a join. -/
theorem join (c : Ctx (Pins.empty I)) {T : Pins c.I}
    (β : T.J ↪ ℕ) (hs : Sep c.paint β) (ht : T.base.PosDef)
    {f : I ↪ c.I} (hf : c.incl.anc = f) (h : CanAdd f T c.P) :
    Join c (plain c.shade f T β) := by
  subst f
  let b := plain c.shade c.incl.anc T β
  let d := append c T β hs
  let t := (c.P.split T).flip
  have hp : (c.P.cat T).base.PosDef := t.base_pos_iff.mpr ⟨ht,h.1⟩
  refine ⟨d, edge_append c T β hs hp, ?_, ?_⟩
  · let k : b.toDesk.Adds d.toDesk (.refl _) c.P c.paint := {
      toPinEmb := c.P.inr T
      shade_eq _ := rfl
      paint_eq _ := rfl
      anc_surj := Function.surjective_id
      new := c.P.inl T
      new_anc := rfl
      paint_new _ := rfl
      split := t.pin
    }
    exact ⟨hp, c.I, c.fin, _, _, _, k,
      PinEmb.ext rfl (Function.Embedding.ext fun j => Empty.elim j)⟩
  · change (c.P.cat T).floor.select c.incl.anc = T.floor.select c.incl.anc
    rw [t.floor_after ht]
    exact h.2

/-- Padding does not change invariant values. -/
theorem pad {P : Pins I} {F : Ctx P → ℝ} (hi : Invariant F)
    (c : Ctx P) (u : c.I ↪ K) (σ : K ↪ ℕ) :
    F (c.pad u σ) = F c := by
  let c' := { c with shade := u.trans σ }
  let e : c.Iso c' := {
    toPinEmb := .refl _
    anc_surj := Function.surjective_id
    pin_surj := Function.surjective_id
    comm := rfl
  }
  obtain ⟨_,k,h,ha⟩ := c'.pad_sum u (σ := σ) rfl
  exact (hi.prod k h ha).trans (hi.iso e)

variable {c d : Ctx (Pins.empty I)}

/-- The diamond for two contexts after padding. -/
theorem padded (wc : c.Weighs X) (wd : d.Weighs X)
    (σ : K ↪ ℕ) {u : c.I ↪ K} {v : d.I ↪ K}
    (he : c.incl.anc.trans u = d.incl.anc.trans v)
    (h : QMat.select u * (QMat.select v).adj =
      (QMat.select c.incl.anc).adj * QMat.select d.incl.anc)
    (hy : (Y - X).PosDef) :
    ∃ b : Ctx (Pins.empty I), b.seen b.incl.anc = Y ∧
      Join (c.pad u σ) b ∧ Join (d.pad v σ) b := by
  let c₁ := c.pad u σ
  let d₁ := d.pad v σ
  have he' : (c₁.incl.anc : I ↪ K) = d₁.incl.anc := he
  have wc₁ := wc.pad u σ
  have wd₁ := wd.pad v σ
  have rc : Readable c₁.incl.anc c₁.P d₁.P :=
    Ctx.pad_reader wc.free d u v σ h
  have rd : Readable c₁.incl.anc d₁.P c₁.P := by
    rw [he']
    exact Ctx.pad_reader wd.free c v u σ (by qmat [h])
  have yc : (Y - c₁.P.floor.select c₁.incl.anc).PosDef := by
    rw [← wc₁.seen] at hy
    exact hy
  have yd : (Y - d₁.P.floor.select c₁.incl.anc).PosDef := by
    rw [he']
    rw [← wd₁.seen] at hy
    exact hy
  obtain ⟨T,ht,hf,hc,hd⟩ := third wc₁.pos wd₁.pos rc rd yc yd
  obtain ⟨β,hβ⟩ := exists_sep (κ := T.J) (Sum.elim c₁.paint d₁.paint)
  refine ⟨plain σ c₁.incl.anc T β, hf, ?_, ?_⟩
  · exact join c₁ β (fun i => hβ (.inl i)) ht rfl hc
  · exact join d₁ β (fun i => hβ (.inr i)) ht he'.symm hd

/-- Controlled invariant values are unique. -/
theorem unique {F : Ctx (Pins.empty I) → ℝ} (hi : Invariant F) (hc : Controlled F)
    (wc : c.Weighs X) (wd : d.Weighs X) : F c = F d := by
  obtain ⟨L,_,u,v,he,h⟩ := exists_common_anchors c.incl.anc d.incl.anc
  let σ := tintNat L
  rw [← pad hi c u σ, ← pad hi d v σ]
  exact diamond_unique hi hc (wc.pad u σ).seen (wd.pad v σ).seen
    (fun _ => padded wc wd σ he h)

end Diamond

theorem geometry : Geometry where
  nested := nested
  unique := by
    intro I _ F hi hc X _ c d w v
    exact Diamond.unique hi hc w v

/-- PP transport and rank laws. -/
public theorem theory : PPTheory :=
  theory_of_geometry geometry

end OAI.NumberTheory.BSD.RADCOM.C10.PP
