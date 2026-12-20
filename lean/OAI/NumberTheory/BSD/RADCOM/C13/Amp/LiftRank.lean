module
public import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Lift
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Projected
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Rank of the lifting condition under twists
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

namespace Context

variable (h : Context M B ta tw ν ρ N) (r : Row B)
variable {S : Finset ℕ} {D : Set (HMat ℕ)} {u v : HMat ℕ} {g : T.A}
include h

private lemma hom (hu : D ⊆ (B.slice S u).dom) (hv : D ⊆ (B.slice S v).dom)
    (hg : g ∈ T.H (v-u)) :
    (B.gen.slice S u).HomOn (B.gen.slice S v)
      (fun w => B.gen.map (w+u) (w+v) g) D where
  on _ := B.gen.map_on ..
  natural ha hb hs := h.ex.map_square (hu ha).2 (hv ha).2 (hu hb).2 (hv hb).2
    (by simpa using hg) (by simpa using hs) (by abel)

variable [W.Metric]

private lemma projected (hs : S ⊆ B.supp) (hd : Domain S D)
    (hu : D ⊆ (B.slice S u).dom) (hv : D ⊆ (B.slice S v).dom)
    (hg : g ∈ T.H (v-u)) :
    ((B.gen.slice S v).over D).Projected
      (fun w => (B.gen.map (w+u) (w+v) g).map (N (w+u))) :=
  ((h.lex.slice S u).over hu).projected_map ((h.ex.slice hs u).over hu hd)
    rfl rfl ((h.hom hu hv hg).over D D)

private lemma span_projected (hs : S ⊆ B.supp) (hd : Domain S D)
    (hu : D ⊆ (B.slice S (v-r.y)).dom) (hv : D ⊆ (B.slice S v).dom) :
    ((B.gen.slice S v).over D).Projected (fun w => r.span N (w+v)) := by
  simp only [Row.span, add_sub_assoc]
  exact (h.projected hs hd hu hv (by simpa using r.pen.left)).sup
    (h.projected hs hd hu hv (by simpa using r.pen.right))

private lemma span_stable :
    ((B.gen.shift r.y).over B.dom).Stable (fun w => r.span N (w+r.y)) :=
  (h.span_projected r (subset_rfl) h.toDomain
    (fun _ hu => ⟨h.width hu, by simpa using hu⟩)
    (fun _ hu => ⟨h.width hu, h.nextY r hu⟩)).stable

lemma span_action (hu : u-r.y ∈ B.dom) (hv : v-r.y ∈ B.dom) (hg : g ∈ T.H (v-u)) :
    (B.gen.map u v g).map (r.span N u) ≤ r.span N v := by
  simpa using (h.span_stable r).action hu hv (show g ∈ _ by simpa using hg)

variable [T.Laws] [Steps]

lemma span_free (hv : v-r.y ∈ B.dom) :
    (B.gen.slice M.free v).LexCut (fun w => r.span N (w+v)) := by
  have e := h.free_slice (h.of_mid r hv)
  have ex := h.ex.slice h.free v
  exact (h.span_projected r h.free ex.toDomain
    (e.trans (h.free_slice hv).symm).subset subset_rfl).lex ex e

lemma lift_free (hu : u ∈ B.dom) (hv : v-r.y ∈ B.dom) (hg : g ∈ T.H (v-u)) :
    (B.gen.slice M.free u).LexCut (fun w => r.lift N (w+u) (w+v) g) := by
  have hd := ((h.free_slice hu).trans (h.free_slice (h.of_mid r hv)).symm).subset
  exact (h.lex.slice ..).inf ((h.span_free r hv).comap hd (h.hom subset_rfl hd hg))

omit [T.Laws] [Steps] in
lemma miss_gap (hu : u ∈ B.dom) (v g) :
    r.miss N u v g = gap ((B.gen.map u v g).map (N u)) (r.span N v) := by
  rw [Row.miss, Row.lift, Arr.gap_map, gap_eq]
  simpa using h.lex.le hu

lemma miss_eq {J : HMat ℕ} (onJ : J.On B.supp) (hJ : J.Step) (hg : g ∈ T.H J)
    (hu : u-r.y ∈ B.dom) (hv : v-r.y ∈ B.dom)
    (e : u.onSet M.markers = v.onSet M.markers) :
    r.miss N u (u+J) g = r.miss N v (v+J) g := by
  let b := r.y + J
  have hy : B.dom ⊆ (B.shift r.y).dom := fun _ hw => ⟨h.width hw, h.nextY r hw⟩
  have hb : B.dom ⊆ (B.shift b).dom := fun _ hw =>
    ⟨h.width hw, by rw [← add_assoc]; exact h.add_step (h.nextY r hw) onJ hJ⟩
  have hp := h.projected subset_rfl h.toDomain hy hb (show g ∈ _ by simpa [b])
  have hs := h.span_projected r subset_rfl h.toDomain
    (fun _ hw => ⟨h.width hw, by simpa [b] using h.add_step hw onJ hJ⟩) hb
  have hm : ((B.gen.shift b).over B.dom).MixedEx .. :=
    ⟨(h.ex.shift b).over hb h.toDomain, h.supp, h.dom_eq⟩
  replace e : (u-r.y).onSet M.markers = (v-r.y).onSet M.markers := by
    rw [HMat.onSet_sub, HMat.onSet_sub, e]
  rw [h.miss_gap r (h.of_mid r hu), h.miss_gap r (h.of_mid r hv), gap_eq_sup, gap_eq_sup]
  simpa only [Pi.sup_apply, b, ← add_assoc, sub_add_cancel] using
    congrArg₂ (· - ·) ((hp.sup hs).len_eq hm hu hv e) (hs.len_eq hm hu hv e)

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp
