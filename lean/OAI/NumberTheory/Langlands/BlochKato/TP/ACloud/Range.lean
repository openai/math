module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Tests
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope

/-! Range gauge. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable (A : ACloud E X) (B : ACloud E Y) (f : A.tame →ₗ[E.R] B.tame)

def shade (r : ℝ≥0) : Set Y :=
  {y | ∃ x : A.tame, (x:X) ∈ A.ball r ∧ (f x:Y) = y}

theorem shade_eq (r) : A.shade B f r =
    Prod.snd '' A.diagram (fun x => (f x:Y)) (A.ball r) := by
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨(x,f x),⟨h,x.property,rfl⟩,rfl⟩
  · rintro ⟨p,⟨h,w,e⟩,rfl⟩
    exact ⟨_,h,e⟩

theorem shade_diagram (r) :
    E.Compact (A.diagram (fun x => (f x:Y)) (A.ball r)) :=
  A.compact_diagram _ (fun m x => congrArg Subtype.val (f.map_smul (E.of m) x))
    (A.compact r) (A.ball_tame r)

theorem shade_right {y r} (h : ∀ s, r < s → y ∈ A.shade B f s) :
    y ∈ A.shade B f r := by
  let D (s : Ioi r) := A.diagram (fun x => (f x:Y)) (A.ball s)
  have mono : Monotone D := fun i j ij _ w => ⟨A.mono ij w.1,w.2⟩
  have : y ∈ Prod.snd '' (⋂ s, D s) := by
    rw [(A.stone.prod B.stone).image_iInter B.stone Point.equivar_snd
      mono.directed_ge (fun _ => A.shade_diagram B f _)]
    exact mem_iInter.mpr fun s => (A.shade_eq B f s) ▸ h s s.property
  obtain ⟨p,w,rfl⟩ := this
  obtain ⟨_,_,e⟩ := mem_iInter.mp w (Classical.arbitrary _)
  exact ⟨_,A.right (fun s hs => (mem_iInter.mp w ⟨s,hs⟩).1),e⟩

def range : ACloud E Y where
  ball := A.shade B f
  stone := B.stone
  torsion := B.torsion
  right := A.shade_right B f
  mono _ _ h _ := by rintro ⟨x,w,e⟩; exact ⟨x,A.mono h w,e⟩
  sep := by simp [shade,A.sep]
  compact r := by rw [shade_eq]; exact (A.shade_diagram ..).image Point.equivar_snd
  add := by
    rintro _ _ _ _ ⟨x,u,rfl⟩ ⟨y,v,rfl⟩
    exact ⟨x+y,A.add u v,by rw [map_add]; rfl⟩
  neg := by
    rintro _ _ ⟨x,u,rfl⟩
    exact ⟨-x,A.neg u,by rw [map_neg]; rfl⟩
  root := by
    rintro n r _ hn ⟨x,h,rfl⟩
    obtain ⟨u,v,e⟩ := A.root hn h
    let z : A.tame := ⟨u,A.bounded v⟩
    have : n • z = x := Subtype.ext e
    exact ⟨f z,⟨z,v,rfl⟩,by rw [← this,map_nsmul]; rfl⟩

theorem range_fee (x : A.tame) (r) :
    (A.range B f).fee (f x) r ≤ A.fee x r :=
  E.valid.anti fun m h => ⟨E.of m • x,h,congrArg Subtype.val (f.map_smul _ _)⟩

theorem range_H (r) : (A.range B f).H r ≤ A.H r := by
  apply E.h_le.mpr
  rintro _ ⟨x,h,rfl⟩
  exact (A.range_fee B f x _).trans (E.le_h h _)

theorem range_rank : (A.range B f).rank ≤ A.rank :=
  iInf_mono fun _ => iInf_mono fun _ =>
    ENNReal.div_le_div (A.range_H B f _) le_rfl

theorem range_tame : (A.range B f).tame ≤ B.tame := by
  intro y h c hc
  have d := ENNReal.half_pos hc.ne'
  obtain ⟨r,w⟩ := h _ d
  obtain ⟨s,v⟩ := A.automatic B f r _ d
  refine ⟨s,(E.payBind w ?_).trans (ENNReal.add_halves c).le⟩
  rintro m ⟨x,u,e⟩
  simp only [mul_smul,← e]
  exact v x u

def rangeMap : A.tame →ₗ[E.R] (A.range B f).tame :=
  (B.tame.subtype.comp f).codRestrict _ fun x => by
    intro c hc
    obtain ⟨r,w⟩ := x.property c hc
    exact ⟨r,(A.range_fee B f x r).trans w⟩

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
