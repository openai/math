module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp

/-!
## Absolute-width form of sharpness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open RR
namespace Rectangular

variable {c : Catalog (Profile K) (Pole K)} {E : Point} {X : Rectangular K E}
  {i j : ℕ}

theorem duet_left (ne : i ≠ j) (p : Bool → Pole K) : duet i j p i = p false := by
  simp [duet_def,ne.symm]

theorem duet_right (ne : i ≠ j) (p : Bool → Pole K) : duet i j p j = p true := by
  simp [duet_def,ne]

theorem weight_duet_left (X : Rectangular K E) (ne : i ≠ j) (d p) :
    (X.weight (d + duet i j p)).w i = (X.weight d).w i + Pole.width (p false) := by
  simp only [weight_w,Finsupp.add_apply,duet_left ne,map_add,add_assoc]

theorem weight_duet_right (X : Rectangular K E) (ne : i ≠ j) (d p) :
    (X.weight (d + duet i j p)).w j = (X.weight d).w j + Pole.width (p true) := by
  simp only [weight_w,Finsupp.add_apply,duet_right ne,map_add,add_assoc]

theorem coeff_duet (X : Rectangular K E) (d i j p) :
    (X.weight (d + duet i j p)).coeff {i,j} = (X.weight d).coeff {i,j} := by
  refine X.t.atBox_congr ?_
  intro k h
  simp at h
  simp [duet_def,Ne.symm h.1,Ne.symm h.2]

namespace OK

theorem at_width (h : X.OK c) (ne : i ≠ j) (d) :
    ∃ b p,
      c.Sharp (X.plane i j b) (c.z (X.plane i j b))
        (fun U => (E.length U).toReal) ((X.weight d).coeff {i,j}) ∧
      c.width (p false) = (X.weight d).w i ∧ c.width (p true) = (X.weight d).w j ∧
      b + duet i j p = d := by
  let p (k : Bool) := Pole.pin K ((X.weight d).w (if k then j else i) • Pin.H)
  have hi : Pole.width (p false) = (X.weight d).w i := by simp [p]
  have hj : Pole.width (p true) = (X.weight d).w j := by simp [p]
  let b := d - duet i j p
  have eq : b + duet i j p = d := sub_add_cancel ..
  refine ⟨b,p,?_,by rwa [h.width],by rwa [h.width],eq⟩
  have ei := X.weight_duet_left ne b p
  have ej := X.weight_duet_right ne b p
  rw [eq,hi] at ei
  rw [eq,hj] at ej
  rw [← eq, coeff_duet]
  exact h.sharp ne b
    (add_right_cancel (ei.symm.trans (zero_add _).symm))
    (add_right_cancel (ej.symm.trans (zero_add _).symm))

variable {d : ℕ →₀ Pole K}

theorem pull_duet (h : X.OK c) (ne : i ≠ j) {F} (g : c.Good F)
    {q} (nn : 0 ≤ q) :
    X.W d ⊓ X.J i j (c.Test F) (d + duet i j q) = X.J i j (c.Test F) d := by
  obtain ⟨b,p,s,_,_,e⟩ := h.at_width ne d
  have m := s.pull g (show p ≤ p + q from le_add_of_nonneg_right nn)
  rw [plane_z,plane_z,map_add,← add_assoc] at m
  rw [← e]
  exact m

theorem lower (h : X.OK c) (ne : i ≠ j)
    {F μ ν z r} (g : c.Good F) (rate : c.Rate F μ ν z r)
    (wi : μ < (X.weight d).w i) (wj : ν < (X.weight d).w j) :
    (((X.weight d).w i - μ) * ((X.weight d).w j - ν) - z) *
        (X.weight d).coeff {i,j} ≤
      (E.length (X.J i j (c.Test F) d)).toReal := by
  obtain ⟨b,p,s,u,v,e⟩ := h.at_width ne d
  have m := s.lower (p := p) g rate (by rwa [u]) (by rwa [v])
  rwa [plane_z,e,u,v] at m

theorem upper (h : X.OK c) (ne : i ≠ j)
    {F μ ν z r} (g : c.Good F) (rate : c.Rate F μ ν z r) :
    (E.length (X.J i j (c.Test F) d)).toReal ≤
      max ((X.weight d).w i - μ) 0 * max ((X.weight d).w j - ν) 0 *
        (X.weight d).coeff {i,j} := by
  obtain ⟨b,p,s,u,v,e⟩ := h.at_width ne d
  have m := s.upper (p := p) g rate
  rwa [plane_z,e,u,v] at m

theorem high (h : X.OK c) (ne : i ≠ j)
    {F μ ν z r} (g : c.Good F) (rate : c.Rate F μ ν z r)
    (wi : r < (X.weight d).w i) (wj : r < (X.weight d).w j) :
    (E.length (X.J i j (c.Test F) d)).toReal =
      (((X.weight d).w i - μ) * ((X.weight d).w j - ν) - z) *
        (X.weight d).coeff {i,j} := by
  obtain ⟨b,p,s,u,v,e⟩ := h.at_width ne d
  have m := s.high (p := p) g rate (by rwa [u]) (by rwa [v])
  rwa [plane_z,e,u,v] at m

theorem guard (h : X.OK c) (ne : i ≠ j)
    {A B C r} (g : c.Guard A B C r) (ga : c.Good A.1) (gb : c.Good B.1) (gc : c.Good C.1)
    (wi : r < (X.weight d).w i) (wj : r < (X.weight d).w j) :
    X.J i j (c.Test C.1) (d - duet i j C.2) ≤
      X.J i j (c.Test A.1) (d - duet i j A.2) ⊔ X.J i j (c.Test B.1) (d - duet i j B.2) := by
  obtain ⟨b,p,s,u,v,e⟩ := h.at_width ne d
  have m := s.guard (p := p) g ga gb gc (by rwa [u]) (by rwa [v])
  simpa only [plane_z,map_sub,← add_sub_assoc,e] using m

end OK
end Rectangular

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
