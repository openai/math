module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Louver
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Glass
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Pose
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product

/-!
# Fitting a pair into root letters

Take a common unit-rank slot coefficient supporting both trays
by amplification. In two letters fit the pair by the corresponding
two-factor amplification. It has the Rect property: indeed at split
geometry it agrees with the box of the amplifications intersected
with the amplified grille.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle
open Sheet Arr Ob Term

variable {s : Kit}

/-- Any two positive-rank trays admit amplification to a common
singleton coefficient. -/
private theorem common [s.N.FullScale] (X Y : s.N.Ob) (h : 0 < (X * Y).rk) :
    ∃ Z : s.N.Ob, Z.rk = 1 ∧
      ∃ (f : Fat X (Z.letter Unit 1)) (g : Fat Y (Z.letter Unit 1)),
        0 < (f.twin g).W.rk := by
  obtain ⟨S,hS⟩ := s.N.exists_rk_eq (inv_nonneg.mpr h.le)
  let Z := X * Y * S
  have hz : Z.letter Unit 1 = Z := by simp [letter]
  refine ⟨Z,?_,?_⟩
  · unfold Z
    rw [s.rk_mul, hS, mul_inv_cancel₀ h.ne']
  rw [hz]
  let f : Fat X Z := ⟨Y * S, Z.id, by unfold Z; wt, by wt⟩
  let g : Fat Y Z := ⟨X * S, Y.swap X * S.id, by unfold Z; wt, by wt⟩
  refine ⟨f,g,?_⟩
  have he : (f.twin g).W.rk = (X*Y).rk * S.rk ^ 2 := by
    change (Y * S * (X * S)).rk = _
    simp only [s.rk_mul]; ring
  rw [he,hS]
  positivity

private theorem rdist_fat [s.Law] {I : Type} [Fintype I] {P : Pins I}
    {X Y : s.N.Ob} {A} (h : P.Legal A) (f : Fat X Y)
    {U V : Term s P X} (he : rdist A U V = 0) :
    rdist A (U.fat f) (V.fat f) = 0 := by
  unfold rdist at *
  rw [← fat_sup, ← fat_inf, rk_fat h, rk_fat h, ← sub_mul, he, zero_mul]

/-- Aim an amplification into the two-letter coefficient using the prism. -/
private theorem aim (p : Port s) {X Y : s.N.Ob} (eqn : X = Y)
    (f : Fat Y (p.Cf.letter Unit 1 * p.Cf.letter Unit 1)) (U : Term s (P Bool) X) :
    ∃ g : Fat X (p.Cf.letter Bool 1), g.W = f.W ∧
      (U.fat g).map _ p.r.prism = (U.cast eqn).fat f := by
  subst Y
  have hf := f.f_on
  have hi := f.f_iso
  have hm := p.r.prism_on
  have hj := p.r.prism_iso
  refine ⟨⟨f.W, p.r.prism.inv ⊚ f.f, by wt, by wt⟩, rfl, ?_⟩
  change ((U.amp f.W).map _ (p.r.prism.inv ⊚ f.f)).map _ _ = U.fat f
  rwₒ [map_map, ← comp_assoc, hj.comp_inv, id_comp]
  rfl

public abbrev inset (b : Bool) : anc Unit ↪ anc Bool :=
  (post.repeatEmb (Root.slot b)).anc

public theorem pane [s.N.FullScale] [s.Law] (n : Noise)
    {L M N : Type} [Fintype L] [Fintype M] [Fintype N]
    {A : Individuals (anc Unit) L} {B : Individuals (anc Unit) M} {C : Individuals (anc Bool) N}
    {u : L ↪ N} {v : M ↪ N}
    (h : A.Covers B C (inset false) (inset true) u v)
    (hp : ∀ i j, C.bg (u i) (v j) ≠ 0 → (C.ind (u i)).Passive ∧ (C.ind (v j)).Passive)
    (pos : 0 < (C.tray s).rk) :
    ∃ (Z : s.N.Ob) (e : Z.rk = 1) (z : Fat (C.tray s) (Z.letter Bool 1)),
      0 < z.W.rk ∧ (Port.mk n Z e).r.Rect ((C.term s (P Bool)).fat z) := by
  obtain ⟨Z,e,f,g,hfg⟩ := common (A.tray s) (B.tray s) (by rwa [h.mul s])
  let p := Port.mk n Z e
  obtain ⟨z,hz,hm⟩ := aim p (h.mul s).symm (f.twin g) (C.term s (P Bool))
  refine ⟨Z,e,z, by rwa [hz], ?_⟩
  obtain ⟨w,gw,hw⟩ := h.louver s (Root.slots_split.repeat post) hp
  apply p.r.rect_box _ ((A.term s (P Unit)).fat f) ((B.term s (P Unit)).fat g) (gw.twin f g)
  intro ω
  rw [hm]
  rw [← twin_box, ← pad_extCut _ gw.bound, ← fat_inf]
  apply rdist_fat (p.r.cov_base_legal ω)
  rw [p.r.cov_base_split Root.slots_split]
  exact hw (p.r.cov_base_legal _) (p.r.cov_base_legal _)

end OAI.NumberTheory.BSD.RADCOM.C10.Isle
