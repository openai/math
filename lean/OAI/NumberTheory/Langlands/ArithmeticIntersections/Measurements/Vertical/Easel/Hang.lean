module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Line

/-!
Hanging evidence survives rendering, shifting, renaming and further installation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

def dub (f : L → M) (e : Equiv.Perm Var) : Signal p M →+* Signal p L where
  toFun x l := MvPolynomial.rename e (x (f l))
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
  map_mul' := by intros; ext; simp

variable {c : LocalScene p N} {K : Kit c.s p N M} {H : Kit c.s p N L}
variable {f : L → M} {e : Equiv.Perm Var} {t : ℝ}

lemma dub_X (o) : dub (p := p) f e (VCut.X o) = VCut.X (e o) := by
  funext l
  exact MvPolynomial.rename_X _ _

lemma dub_bit (b) : dub (p := p) f e (bit b) = bit (f ⁻¹' b) := by
  classical
  funext l
  simp [dub,bit]

def Wall (t) (f : L → M) (e) (K : Kit c.s p N M) (H : Kit c.s p N L) :=
  (((K.shift t).pull f).rename e).Sub H

namespace Wall

variable (h : Wall t f e K H)
include h

lemma port {o} (ho : o ∈ K.osc.dom) :
    e o ∈ H.osc.dom ∧ H.osc.port (e o) = (K.osc.port o).shift t ∧
      H.osc.delta (e o) = dub f e (K.osc.delta o) := by
  unfold Wall at h
  have he : e o ∈ (((K.shift t).pull f).rename e).osc.dom := by simp [ho]
  rw [h.osc.port _ he,h.osc.delta _ he]
  refine ⟨h.osc.dom he,?_,?_⟩
  · simp [Osc.shift_port _ ho]
  · simp [dub]
lemma step {q x b v} (hx : Offer.step c.frame v x b q ∈ K.stock) :
    Offer.step c.frame (higher t v) (dub f e x) b q ∈ H.stock := by
  unfold Wall at h
  refine h.stock ⟨_, ⟨_,⟨_,hx,rfl⟩,rfl⟩, ?_⟩
  simp only [Offer.shift_step,Offer.pull_step,Offer.rename_step]
  rfl

lemma peg {o r b} (hp : Peg c K 0 r b o) : Peg c H t r b (e o) := by
  obtain ⟨hm,he,hd⟩ := h.port hp.mem
  refine ⟨hm, by rw [hd,hp.delta,map_zero], ?_,?_,?_,?_,?_⟩
  · rw [he,Port.shift_lo,hp.lo]; ring
  · rw [he,Port.shift_hi,hp.hi]; ring
  · rw [he,Port.shift_bRow]; exact hp.row
  · rw [he,Port.shift_bPower]; exact hp.power
  · rintro _ ⟨q,rfl⟩
    have := h.step (hp.center (Set.mem_range_self q))
    simpa [higher,dub_X] using this

lemma shot {a k m g y} (hs : Shot c K a 0 k m g y) :
    Shot c H a t k m g (dub f e y) := by
  have he : higher t (a.site (bolt 0 k g).1) = a.site (bolt t k g).1 := by
    simp [bolt,vert,higher,Apt.site,add_comm]
  unfold Shot
  rw [← he]
  exact h.step hs

end Wall

namespace Design

variable {cut : I → Cell Plane} (g : Design cut)

private lemma sweep_port (r u t l b) :
    ((g.sweep 0 r u).port l b).shift t = (g.sweep t r u).port l b := by
  ext
  all_goals simp [Port.shift,VCut.port,VCut.line_row,VCut.line_power]
  all_goals simp only [sweep,VCut.row,VCut.power,VCut.lo,VCut.hi,zero_add]
  all_goals split_ifs <;> ring

namespace Line

variable {g} {l : Line g}

def rename (l : Line g) (e : Equiv.Perm Var) : Line g :=
  ⟨e ∘ l.edge, fun u => e ∘ l.peg u⟩

lemma dub_patch (u j) :
    dub (p := p) f e (l.patch u j) = (l.rename e).patch u j :=
  dub_X _

lemma dub_back (y : Signal p M) :
    dub f e (l.back y) = (l.rename e).back (dub f e y) := by
  simp [back,middle,dub_patch,dub_X,rename]

lemma Hung.rename {a k m n i y} (hx : l.Hung c K a 0 k m n i y) (h : Wall t f e K H) :
    (l.rename e).Hung c H a t k m n i (dub f e y) where
  cuts u := by
    obtain ⟨hm,he,hd⟩ := h.port (hx.cuts u).mem
    obtain ⟨_,_,he'⟩ := (hx.cuts u).port
    rw [he',sweep_port] at he
    exact ⟨(hx.cuts u).good,hm,⟨_,_,he⟩, (hx.cuts u).delta ▸ hd⟩
  wing u j := h.peg (hx.wing u j)
  whisk := by simpa only [dub_back] using h.shot hx.whisk
  side u j v hv := by simpa only [dub_patch] using h.shot (hx.side u j v hv)

end Line

end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
