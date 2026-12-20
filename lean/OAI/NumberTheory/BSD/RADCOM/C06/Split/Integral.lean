module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.IntegralDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-!
# Integral labels: tensor operations and slicing
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet Ob Arr Coh

namespace IntegralOn

variable {W : Coh} {A B D : W.C.Ob} {X Y : W.G.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {L : Label X.End α} {M : Label Y.End α} {f : W.G.Arr}

lemma of_measurable (h : ∀ s, MeasurableSet s → W.Integral A A (L.proj s)) :
    L.IntegralOn A where
  proj s := by
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [proj_nonmeas _ hs, ← proj_empty L]
      exact h _ .empty

lemma const (ha : W.Bundle A) (hx : X = W.η.ob A) (x : α) :
    (Label.const X.End x).IntegralOn A := by
  subst X
  refine of_measurable fun s hs ↦ ?_
  rw [proj_const _ hs]
  split
  · exact W.integral_id ha
  · exact W.integral_zero ha ha

lemma map (h : L.IntegralOn A) {g : α → β} (hg : Measurable g) :
    (L.map g).IntegralOn A :=
  of_measurable fun s hs ↦ by rw [proj_map _ hg hs]; exact h.proj _

lemma reg (h : L.IntegralOn A) (s : Set α) : W.Reg A (L.cut s) := by
  have e := (h.proj s).reg_map h.bundle.reg_full
  rw [← (h.proj s).on.src] at e
  exact e

lemma transport (h : L.IntegralOn A) (hf : W.Isom A B f) (e : L.Intertwines M f) :
    M.IntegralOn B where
  proj s := by
    rw [e.proj_eq hf.iso]
    exact hf.toIntegral.comp ((h.proj s).comp hf.inv.toIntegral)

section
variable [W.Strict] [Nonempty α]

lemma tensorLeft (h : L.IntegralOn A) (hb : W.Bundle B) :
    (L.tensorLeft (W.η.ob B)).IntegralOn (B*A) where
  proj s := by rw [proj_tensorLeft]; exact (W.integral_id hb).mul (h.proj s)

lemma tensorRight (h : L.IntegralOn A) (hb : W.Bundle B) :
    (L.tensorRight (W.η.ob B)).IntegralOn (A*B) where
  proj s := by rw [proj_tensorRight]; exact (h.proj s).mul (W.integral_id hb)

lemma insertFactor {N : Label (W.η.ob A * W.η.ob D).End α} (h : N.IntegralOn (A*D))
    (ha : W.Bundle A) (hb : W.Bundle B) (hd : W.Bundle D) :
    (N.insertFactor (W.η.ob B)).IntegralOn (A*B*D) := by
  refine (h.tensorRight hb).transport ?_ (N.into_insert_right _)
  rw [mul_assoc, mul_assoc]
  exact (W.isom_id ha).mul (W.isom_swap hd hb)

end

variable {i p : W.C.Arr}

lemma of_mono (h : L.IntegralOn A) (hi : i :ₒ B ⟶ A) (m : i.Mono)
    (hs : W.Saturated A i.im) (e : M.Intertwines L (W.η.arr i)) : M.IntegralOn B where
  proj s := by
    have ey : Y = W.η.ob B := e.on.src.symm.trans (by wt)
    apply (W.integral_cancel_mono h.bundle hi m hs (by wt)).mp
    rw [e.comm]
    exact (h.proj s).comp (W.integral_eta (h.bundle.of_mono hi m) h.bundle hi)

lemma of_epi (h : L.IntegralOn A) (hp : p :ₒ A ⟶ B) (j : p.Epi)
    (hb : W.Bundle B) (e : L.Intertwines M (W.η.arr p)) : M.IntegralOn B where
  proj s := by
    have ey : Y = W.η.ob B := e.on.tgt.symm.trans (by wt)
    apply (W.integral_cancel_epi h.bundle hb hp j (by wt)).mp
    rw [← e.comm]
    exact (W.integral_eta h.bundle hb hp).comp (h.proj s)

end IntegralOn

variable {C : Sheet} [C.Length] [C.Ranked] {α : Type*} [MeasurableSpace α]

section
variable {s : C.Slice} {X Y : C.Ob} {L : Label X.End α} {M : Label Y.End α}

/-- Restriction of a label along a slice. -/
@[expose] def OnSlice (s : C.Slice) (L : Label X.End α) (M : Label Y.End α) : Prop :=
  ∃ K : Label s.mid.End α, K.Intertwines L s.i ∧ K.Intertwines M s.p

lemma onSlice_whole (L : Label X.End α) : OnSlice X.whole L L :=
  ⟨L, L.intertwines_id, L.intertwines_id⟩

lemma exists_onSlice (v : s.Valid) (hx : s.host = X) (hy : s.obj = Y)
    (hl : L.Stable s.lo) (hh : L.Stable s.hi) :
    ∃ M : Label Y.End α, OnSlice s L M := by
  subst X Y
  obtain ⟨K, i⟩ := L.exists_pull v.i v.mono hh
  have g := i.comap_stable hl
  rw [v.comap_lo] at g
  obtain ⟨M, p⟩ := K.exists_push v.p v.epi g
  exact ⟨M, K, i, p⟩

namespace OnSlice
variable (h : OnSlice s L M)
include h

lemma stable_lo : L.Stable s.lo :=
  let ⟨_, i, p⟩ := h
  i.map_stable p.stable_ker

lemma stable_hi : L.Stable s.hi :=
  let ⟨_, i, _⟩ := h
  i.stable_im

lemma pull_cut (E : Set α) : s.pull (M.cut E) = s.lo ⊔ s.hi ⊓ L.cut E := by
  obtain ⟨_, i, p⟩ := h
  rw [Slice.pull, p.comap_cut, map_sup, i.map_cut, s.hi_eq, s.lo_eq, sup_comm]

end OnSlice
end

section
variable {W : Coh} {s : W.C.Slice} {X Y : W.G.Ob} {L : Label X.End α} {M : Label Y.End α}

lemma IntegralOn.slice (h : L.IntegralOn s.host) (v : W.Sat s)
    (e : OnSlice (W.η.slice s) L M) : M.IntegralOn s.obj := by
  obtain ⟨K, i, p⟩ := e
  exact (h.of_mono v.valid.i v.valid.mono v.hi i).of_epi v.valid.p v.valid.epi v.obj p

end

lemma Triangle.slice [C.Tensor] [C.Biexact] [C.Rectangle] [C.ProductLength]
    [Group α] [MeasurableMul₂ α] {a b c : C.Slice}
    {L : Label (a.host * b.host).End α} {M : Label (b.host * c.host).End α}
    {N : Label (a.host * c.host).End α}
    {L' : Label (a.obj * b.obj).End α} {M' : Label (b.obj * c.obj).End α}
    {N' : Label (a.obj * c.obj).End α}
    (va : a.Valid) (vb : b.Valid) (vc : c.Valid)
    (hl : OnSlice (a*b) L L') (hm : OnSlice (b*c) M M') (hn : OnSlice (a*c) N N')
    (h : Triangle L M N) : Triangle L' M' N' := by
  obtain ⟨_, il, pl⟩ := hl
  obtain ⟨_, im, pm⟩ := hm
  obtain ⟨_, j, q⟩ := hn
  exact (h.of_mono va.i vb.i vc.i il im j ((va.mono.mul vb.mono).mul vc.mono)).of_epi
    va.p vb.p vc.p pl pm q ((va.epi.mul vb.epi).mul vc.epi)

end OAI.NumberTheory.BSD.RADCOM.Label
