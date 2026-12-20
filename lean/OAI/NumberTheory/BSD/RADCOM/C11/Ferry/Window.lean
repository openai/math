module
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Naturality
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Port
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open Arr

variable {C : Sheet} {W V : C.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

section Basic
variable [C.Length] [C.Ranked]

structure Window (L : Label W.End α) (N : Label V.End β)
    (E : Set α) (k : α → β) (f : C.Arr) : Prop where
  event : MeasurableSet E
  map : Measurable k
  mono : f.Mono
  im : f.im = L.cut E
  label : N.Intertwines (L.map k) f

namespace Window

variable {L : Label W.End α} {N : Label V.End β} {E : Set α} {k : α → β}
variable {f : C.Arr} (w : Window L N E k f)
include w

theorem on : f :ₒ V ⟶ W := w.label.on

theorem map_cut {H} (hH : MeasurableSet H) :
    f.map (N.cut H) = L.cut (E ∩ k ⁻¹' H) := by
  rw [w.label.map_cut, w.im, L.cut_map w.map hH,
    L.cut_inter w.event (hH.preimage w.map)]

theorem len_cut {H} (hH : MeasurableSet H) :
    len (L.cut (E ∩ k ⁻¹' H)) = len (N.cut H) := by
  rw [← w.map_cut hH, w.mono.len_map]
  exact w.on.src.symm ▸ N.cut_le_full H

theorem split : ∃ r : C.Arr, (r :ₒ W ⟶ V) ∧ f ⊚ r = L.proj E ∧ r ⊚ f = V.id := by
  obtain ⟨r, hor, eq⟩ := (exists_comp_eq_iff (f := L.proj E) w.mono
    ((L.on_proj E).tgt.trans w.on.tgt.symm)).2 ((L.im_proj E).trans w.im.symm).le
  rw [L.src_proj, w.on.src] at hor
  refine ⟨r, hor, eq, w.mono.cancel (by simp [hor.tgt, w.on.src]) (by simp [w.on.src]) ?_⟩
  rw [← comp_assoc, eq, comp_id w.on.src]
  exact ((L.projOn E).comp_eq_iff w.on.tgt).2 (w.im.trans (L.im_proj E).symm).le

end Window
end Basic

variable [C.Linear KB] [C.Ab] {X : AG.Space KB} {S : Shell C}
variable {p : Port S W X} {c : Chart S ℝ} {f : C.Arr}

def Port.restrict (p : Port S W X) (f : C.Arr) (t : p.op.A →ₐ[KB] V.End) : Port S V X where
  op := p.op.withAct t
  q := p.q
  base := p.q.domain p.base f

theorem Port.Valid.ev_integral (hp : p.Valid c) (h : p.Acts c f) (l : AG.Line X) :
    c.Integral (p.ev l) (p.ev l) f := by
  have on := h.integral.on
  rw [hp.eta] at on
  exact hp.good.integral_line_of_centralizes (p := ⟨f, on⟩)
    (fun a => Ob.Hom.ext (h.comm a).symm) h.integral (p.op.lframe_spec l)

variable [C.Length] [C.Ranked] {L : Label W.End α} {N : Label V.End β}

/-- A vertical family with admissible label. -/
structure Port.Marked (p : Port S W X) (c : Chart S ℝ) (L : Label W.End α) : Prop where
  valid : p.Valid c
  acts (H) : p.Acts c (L.proj H)

theorem Port.Marked.ev_reg (h : p.Marked c L) (l H) :
    c.Reg (p.ev l) (L.cut H) :=
  (h.valid.ev_integral (h.acts H) l).im h.valid.law

theorem Port.Marked.map (h : p.Marked c L) (k : α → β) :
    p.Marked c (L.map k) where
  valid := h.valid
  acts H := by
    obtain ⟨E, hE⟩ := L.event_map_mem k H
    rw [Label.proj, ← hE]
    exact h.acts E

namespace Window

variable {E : Set α} {k : α → β} (w : Window L N E k f) (h : p.Marked c L)
include w h

theorem reg : c.Reg p.base f.im := by
  rw [w.im]
  exact (h.acts E).integral.im h.valid.law

theorem exists_intertwines : ∃ t : p.op.A →ₐ[KB] V.End, Intertwines t p.op.act f := by
  apply Intertwines.exists_left _ w.on w.mono
  intro a
  rw [w.im, ← L.im_proj, ← im_comp, (h.acts E).comm]
  exact im_comp_le_im ..

variable {t : p.op.A →ₐ[KB] V.End} (j : Intertwines t p.op.act f)
include j

theorem valid : (p.restrict f t).Valid c :=
  h.valid.robust.domainAct w.mono (w.reg h) j

-- Keep the actor argument for uniform application.
set_option linter.unusedSectionVars false in
theorem tight : c.Tight (p.restrict f t).base p.base f :=
  h.valid.good.full.domain h.valid.law w.mono (w.on.tgt.trans h.valid.eta.symm) (w.reg h)

theorem retracted : Retracted c (p.restrict f t).base p.base := by
  obtain ⟨r, hor, hr, eq⟩ := w.split
  have ha := w.tight h j
  have eta := (w.valid h j).eta
  refine ⟨f, r, ha.toIntegral, (ha.integral_post h.valid.law w.mono
    (hor.tgt.trans eta.symm)).1 ?_, by rw [eq, eta]⟩
  rw [hr]
  exact (h.acts E).integral

theorem tight_ev (l) : c.Tight ((p.restrict f t).ev l) (p.ev l) f :=
  h.valid.robust.tight_domain_twist w.mono (w.reg h) j (p.op.lframe_spec l)

theorem marked : (p.restrict f t).Marked c N where
  valid := w.valid h j
  acts H := by
    have a := (h.map k).acts H
    have ha := w.tight h j
    have law := h.valid.law
    constructor
    · apply (ha.integral_post law w.mono ((N.on_proj H).tgt.trans (w.valid h j).eta.symm)).1
      rw [w.label.comm]
      exact a.integral.comp law ha.toIntegral
    · intro x
      change (t x).arr ⊚ _ = _ ⊚ (t x).arr
      apply w.mono.cancel (by simp [w.on.src]) (by simp [w.on.src])
      rw [← comp_assoc, ← comp_assoc, j.comm, w.label.comm, comp_assoc, comp_assoc,
        w.label.comm, j.comm, ← comp_assoc, a.comm, comp_assoc]

theorem bound (l) {H} (hH : MeasurableSet H) (b : ℝ)
    (hb : c.deg (p.ev l) (L.cut (E ∩ k ⁻¹' H)) ≤ len (L.cut (E ∩ k ⁻¹' H)) * b) :
    c.deg ((p.restrict f t).ev l) (N.cut H) ≤ len (N.cut H) * b := by
  rw [← (w.tight_ev h j l).deg_map_mono h.valid.law w.mono
    ((w.marked h j).ev_reg l H), w.map_cut hH, ← w.len_cut hH]
  exact hb

theorem opt (l) {H} (hH : MeasurableSet H) (r : ℝ)
    (hb : ∀ U, U ≤ L.cut E → c.Reg (p.ev l) U →
      (c.D (p.ev l)).score r U ≤ (c.D (p.ev l)).score r (L.cut (E ∩ k ⁻¹' H))) :
    (c.D ((p.restrict f t).ev l)).Opt r (N.cut H) := by
  have hcut := (w.marked h j).ev_reg l H
  refine ⟨hcut, Eq.symm ?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, hcut, rfl⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  have a := w.tight_ev h j l
  have law := h.valid.law
  have score {Z} (hz : c.Reg ((p.restrict f t).ev l) Z) :
      (c.D ((p.restrict f t).ev l)).score r Z =
      (c.D (p.ev l)).score r (f.map Z) := by
    unfold Deg.score
    rw [w.mono.len_map]
    · exact congrArg (· - _) (a.deg_map_mono law w.mono hz).symm
    rw [a.on.src]; exact law.le hz
  rw [score hU, score hcut, w.map_cut hH]
  apply hb _ _ (a.map law hU)
  rw [← w.im]
  exact f.map_le_im _

end Window

section Join
open CategoryTheory
variable [C.Tensor] {Y : AG.Space KB} {Z : C.Ob}
variable {P : Op W X} {R : Op Z Y} {g : C.Arr} {l r : Y ⟶ X}

variable {t : P.A →ₐ[KB] V.End} {u : R.A →ₐ[KB] (V*V).End}

/-- Restrict product comparison along compatible intertwining monos.
Spot algebra maps unchanged literally, so generation is unchanged. -/
def joinRestrict (j : P.Joins P R l r g) (hf : Intertwines t P.act f)
    (h : Intertwines u R.act (g ⊚ f*f)) (m : (g ⊚ f*f).Mono) :
    (P.withAct t).Joins (P.withAct t) (R.withAct u) l r (V*V).id where
  on := ⟨rfl, rfl⟩
  iso := Ob.iso_id _
  left := j.left
  right := j.right
  natural_left a := by
    change _ ⊚ (t a).arr * _ = (u (j.left.φ a)).arr ⊚ _
    rw [id_comp (by simp), comp_id (by simp)]
    apply m.cancel (by rw [h.on.src]; simp) (by rw [h.on.src]; simp)
    rw [h.comm, ← comp_assoc _ g, ← j.natural_left, comp_assoc, comp_assoc,
      ← comp_mul_comp (by simp [hf.on.src]) (by simp [hf.on.src]),
      ← comp_mul_comp (by simp [hf.on.tgt]) (by simp [hf.on.tgt]),
      comp_id hf.on.src, id_comp hf.on.tgt, hf.comm]
  natural_right a := by
    change _ ⊚ _ * (t a).arr = (u (j.right.φ a)).arr ⊚ _
    rw [id_comp (by simp), comp_id (by simp)]
    apply m.cancel (by rw [h.on.src]; simp) (by rw [h.on.src]; simp)
    rw [h.comm, ← comp_assoc _ g, ← j.natural_right, comp_assoc, comp_assoc,
      ← comp_mul_comp (by simp [hf.on.src]) (by simp [hf.on.src]),
      ← comp_mul_comp (by simp [hf.on.tgt]) (by simp [hf.on.tgt]),
      comp_id hf.on.src, id_comp hf.on.tgt, hf.comm]

end Join
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
