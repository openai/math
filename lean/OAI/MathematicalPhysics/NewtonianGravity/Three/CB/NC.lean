module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Engine
public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
public import OAI.MathematicalPhysics.NewtonianGravity.CircuitNC

/-! # NC closure rules for the header types -/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB

open NC Filter Rev

universe u
variable {α : Type u} {C : Ctx α} {m : Mode} {d : ℕ} {A : Alphabet d}

namespace Format

variable {w : α → ℕ} {s : α → ℕ} {b : α → ℕ}

@[nc] theorem runs_mk
    (hw : Runs m C w) (hs : Runs m C s) (hb : Runs m C b) :
    Runs m C (fun a => (⟨w a, s a, b a⟩ : Format)) :=
  hw.pair (hs.pair hb)

variable {x : α → Format}

@[nc] theorem runs_tuple (h : Runs m C x) : Runs m C (fun a => (x a).tuple) := h

@[nc] theorem runs_width (h : Runs m C x) : Runs m C (fun a => (x a).width) :=
  (runs_tuple h).fst

@[nc] theorem runs_shift (h : Runs m C x) : Runs m C (fun a => (x a).shift) :=
  (runs_tuple h).snd.fst

@[nc] theorem runs_bands (h : Runs m C x) : Runs m C (fun a => (x a).bands) :=
  (runs_tuple h).snd.snd

end Format

namespace Boot

variable {k : α → ℕ} {w : α → ℕ} {y : α → ℕ} {p : α → ℕ}

@[nc] theorem runs_mk
    (hk : Runs m C k) (hw : Runs m C w) (hy : Runs m C y)
    (hp : Runs m C p) :
    Runs m C (fun a => (⟨k a, w a, y a, p a⟩ : Boot)) :=
  hk.pair (hw.pair (hy.pair hp))

variable {x : α → Boot}

@[nc] theorem runs_tuple (h : Runs m C x) : Runs m C (fun a => (x a).tuple) := h

@[nc] theorem runs_n (h : Runs m C x) : Runs m C (fun a => (x a).n) :=
  (runs_tuple h).fst

@[nc] theorem runs_width (h : Runs m C x) : Runs m C (fun a => (x a).width) :=
  (runs_tuple h).snd.fst

@[nc] theorem runs_data (h : Runs m C x) : Runs m C (fun a => (x a).data) :=
  (runs_tuple h).snd.snd.fst

@[nc] theorem runs_prog (h : Runs m C x) : Runs m C (fun a => (x a).prog) :=
  (runs_tuple h).snd.snd.snd

end Boot

namespace Clock

variable {l : α → Bool} {i : α → ℕ}

@[nc] theorem runs_mk
    (hl : Runs m C l) (hi : Runs m C i) :
    Runs m C (fun a => (⟨l a, i a⟩ : Clock)) :=
  hl.pair hi

variable {x : α → Clock}

@[nc] theorem runs_tuple (h : Runs m C x) : Runs m C (fun a => (x a).tuple) := h

@[nc] theorem runs_lane (h : Runs m C x) : Runs m C (fun a => (x a).lane) :=
  (runs_tuple h).fst

@[nc] theorem runs_idx (h : Runs m C x) : Runs m C (fun a => (x a).idx) :=
  (runs_tuple h).snd

end Clock

namespace Gateway

variable {l : α → A.Label} {k : α → ℕ} {s : α → ℕ}

@[nc] theorem runs_mk
    (hl : Runs m C l) (hk : Runs m C k) (hs : Runs m C s) :
    Runs m C (fun a => (⟨l a, k a, s a⟩ : Gateway A)) :=
  hl.pair (hk.pair hs)

variable {x : α → Gateway A}

@[nc] theorem runs_tuple (h : Runs m C x) : Runs m C (fun a => (x a).tuple) := h

@[nc] theorem runs_label (h : Runs m C x) : Runs m C (fun a => (x a).label) :=
  (runs_tuple h).fst

@[nc] theorem runs_mag (h : Runs m C x) : Runs m C (fun a => (x a).mag) :=
  (runs_tuple h).snd.fst

@[nc] theorem runs_slide (h : Runs m C x) : Runs m C (fun a => (x a).slide) :=
  (runs_tuple h).snd.snd

end Gateway

namespace Step

variable {b : α → Boot} {c : α → Clock} {t : α → Op A} {y : α → ℕ} {w : α → ℕ}

@[nc] theorem runs_mk
    (hb : Runs m C b) (hc : Runs m C c) (ht : Runs m C t)
    (hy : Runs m C y) (hw : Runs m C w) :
    Runs m C (fun a => (⟨b a, c a, t a, y a, w a⟩ : Step A)) :=
  hb.pair (hc.pair (ht.pair (hy.pair hw)))

variable {x : α → Step A}

@[nc] theorem runs_tuple (h : Runs m C x) : Runs m C (fun a => (x a).tuple) := h

@[nc] theorem runs_boot (h : Runs m C x) : Runs m C (fun a => (x a).boot) :=
  (runs_tuple h).fst

@[nc] theorem runs_clock (h : Runs m C x) : Runs m C (fun a => (x a).clock) :=
  (runs_tuple h).snd.fst

@[nc] theorem runs_op (h : Runs m C x) : Runs m C (fun a => (x a).op) :=
  (runs_tuple h).snd.snd.fst

@[nc] theorem runs_mem (h : Runs m C x) : Runs m C (fun a => (x a).mem) :=
  (runs_tuple h).snd.snd.snd.fst

@[nc] theorem runs_wit (h : Runs m C x) : Runs m C (fun a => (x a).wit) :=
  (runs_tuple h).snd.snd.snd.snd

end Step

@[nc] theorem Step.runs_w {s : α → Step A} (h : Runs m C s) :
    Runs m C (fun a => (s a).w) :=
  Boot.runs_width (Step.runs_boot h)

@[nc] theorem Alphabet.runs_out {l : α → A.Label} (h : Runs m C l) :
    Runs m C (fun a => A.out (l a)) :=
  h.finite _

@[nc] theorem Alphabet.runs_slide {l : α → A.Label} (h : Runs m C l) :
    Runs m C (fun a => A.slide (l a)) :=
  h.finite _

namespace Pulse

variable {i j : α → Fin d}

@[nc] theorem runs_turn (hi : Runs m C i) : Runs m C (fun a => turn (i a)) :=
  hi.finite _

@[nc] theorem runs_double (hi : Runs m C i) : Runs m C (fun a => double (i a)) :=
  hi.finite _

@[nc] theorem runs_square (hi : Runs m C i) : Runs m C (fun a => square (i a)) :=
  hi.finite _

@[nc] theorem runs_cubic (hi : Runs m C i) : Runs m C (fun a => cubic (i a)) :=
  hi.finite _

@[nc] theorem runs_move (hi : Runs m C i) : Runs m C (fun a => move (i a)) :=
  hi.finite _

@[nc] theorem runs_mix (hi : Runs m C i) (hj : Runs m C j) :
    Runs m C (fun a => mix (i a) (j a)) :=
  (hi.pair hj).finite (fun p => mix p.1 p.2)

end Pulse

namespace Token

variable {t : α → Token d}

@[nc] theorem runs_tuple (h : Runs m C t) : Runs m C (fun a => (t a).tuple) := h

private theorem of_tuple (h : Runs m C (fun a => (t a).tuple)) : Runs m C t := h

@[nc] theorem runs_gate {g : α → Gate} (h : Runs m C g) :
    Runs m C (fun a => (gate (g a) : Token d)) :=
  of_tuple h.inl.inr

@[nc] theorem runs_pulse {p : α → Pulse d} {r : α → Bool} {w : α → Wire}
    (hp : Runs m C p) (hr : Runs m C r) (hw : Runs m C w) :
    Runs m C (fun a => pulse (p a) (r a) (w a)) :=
  of_tuple (hp.pair (hr.pair hw)).inl.inr.inr

@[nc] theorem runs_read {i : α → Axis d} {k b y : α → ℕ} {w : α → Wire}
    (hi : Runs m C i) (hk : Runs m C k) (hb : Runs m C b) (hy : Runs m C y) (hw : Runs m C w) :
    Runs m C (fun a => read (i a) (k a) (b a) (y a) (w a)) :=
  of_tuple (hi.pair (hk.pair (hb.pair (hy.pair hw)))).inr.inr.inr

/-- Case analysis on a token during a discrete computation. -/
theorem runs_cases (ht : Runs m C t) {β : Type*} [Encode β] {z : α → β}
    (hs : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      (∀ᶠ a in D.l, t (p a) = skip) → Runs m D (fun a => z (p a)))
    (hg : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      ∀ {g}, Runs m D g →
        (∀ᶠ a in D.l, t (p a) = gate (g a)) → Runs m D (fun a => z (p a)))
    (hp : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      ∀ {v r w}, Runs m D v → Runs m D r → Runs m D w →
        (∀ᶠ a in D.l, t (p a) = pulse (v a) (r a) (w a)) → Runs m D (fun a => z (p a)))
    (hr : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      ∀ {i k b y w}, Runs m D i → Runs m D k → Runs m D b → Runs m D y → Runs m D w →
        (∀ᶠ a in D.l, t (p a) = read (i a) (k a) (b a) (y a) (w a)) →
          Runs m D (fun a => z (p a))) :
    Runs m C z := by
  apply (runs_tuple ht).sum_cases
  · intro δ D p e v _ h
    exact hs e (h.mono (fun _ ha => tuple_injective ha))
  intro δ D p e v hv h
  apply hv.sum_cases
  · intro δ' D' p' e' g rg h'
    apply hg (e.trans e') rg
    filter_upwards [e'.tendsto.eventually h, h'] with a ha ha'
    exact tuple_injective (ha.trans (congrArg _ ha'))
  intro δ' D' p' e' v' rv h'
  have h₂ : ∀ᶠ a in D'.l, (t (p (p' a))).tuple = .inr (.inr (v' a)) := by
    filter_upwards [e'.tendsto.eventually h, h'] with a ha ha'
    exact ha.trans (congrArg _ ha')
  apply rv.sum_cases
  · intro _ _ _ e'' s r h''
    apply hp ((e.trans e').trans e'') r.fst r.snd.fst r.snd.snd
    filter_upwards [e''.tendsto.eventually h₂, h''] with a ha ha'
    exact tuple_injective (ha.trans (congrArg (fun z => Sum.inr (Sum.inr z)) ha'))
  · intro _ _ _ e'' s r h''
    apply hr ((e.trans e').trans e'') r.fst r.snd.fst r.snd.snd.fst r.snd.snd.snd.fst
      r.snd.snd.snd.snd
    filter_upwards [e''.tendsto.eventually h₂, h''] with a ha ha'
    exact tuple_injective (ha.trans (congrArg (fun z => Sum.inr (Sum.inr z)) ha'))

@[nc] theorem runs_rev (ht : Runs m C t) : Runs m C (fun a => (t a).rev) := by
  apply runs_cases ht
  · intro δ D p e h
    exact (ht.lift e).congr (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro δ D p e _ _ h
    exact (ht.lift e).congr (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro δ D p e _ _ _ hv hr hw h
    exact (runs_pulse hv hr.bool_not hw).congr
      (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro δ D p e _ _ _ _ _ _ _ _ _ _ h
    exact (ht.lift e).congr (h.mono (fun _ ha => by rw [ha]; rfl))

end Token

@[nc] theorem Boot.runs_Fits {x : α → Boot} (h : Runs m C x) :
    Runs m C (fun a => (x a).Fits) :=
  ((runs_n h).size.le (runs_width h)).and
    (((runs_data h).size.le (runs_width h)).and ((runs_prog h).size.le (runs_width h)))

private theorem overflow (n w : ℕ) :
    n.size ≤ w ∧ w < (n + 1).size ↔ n + 1 = 2 ^ w := by
  rw [← Nat.not_le, Nat.size_le, Nat.size_le]
  omega

@[nc] theorem Clock.runs_next {x : α → Clock} {w b : α → ℕ}
    (h : Runs m C x) (hw : Runs m C w) (hb : Runs m C b) :
    Runs m C (fun a => (x a).next (w a) (b a)) := by
  have hi := runs_idx h
  have hl := runs_lane h
  have p := ((hi.size.le hw).and (hw.lt hi.succ.size)).iff_congr
    (Eventually.of_forall (fun _ => overflow ..))
  exact p.ite (runs_mk (hl.bool_xor (hb.testBit (.const 0))) (.const 0))
    (runs_mk hl hi.succ)

@[nc] theorem Gateway.runs_erase {x : α → Gateway A} {b : α → ℕ}
    (h : Runs m C x) (hb : Runs m C b) :
    Runs m C (fun a => (x a).erase (b a)) :=
  ((Alphabet.runs_slide (runs_label h)).isSome.eq (.const true)).ite
    ((hb.testBit (.const 1)).cond (hb.xor (.const (2 ^ 1))) hb)
    hb

@[nc] theorem Engine.runs_fmt (E : Engine A) {w : α → ℕ} (h : Runs m C w) :
    Runs m C (fun a => E.fmt (w a)) :=
  Format.runs_mk h ((Runs.const E.a).mul h) (.const _)

@[nc] theorem Gateway.runs_Fits {x : α → Gateway A} {f : α → Format}
    (h : Runs m C x) (hf : Runs m C f) :
    Runs m C (fun a => (x a).Fits (f a)) :=
  let hm := runs_mag h
  let hs := runs_slide h
  let hw := Format.runs_width hf
  let hp := hw.pow (.const 2) (IsPoly.const 2)
  ((Format.runs_shift hf).le hm).and ((hm.le hp).and
    (((Runs.const 4).le hs).and (hs.le hm)))

namespace Token

@[nc] theorem runs_want {w : α → Wire} {i y : α → ℕ}
    (hw : Runs m C w) (hi : Runs m C i) (hy : Runs m C y) :
    Runs m C (fun a => want (w a) (i a) (y a)) :=
  (hw.bne (Wire.runs_bit hi)).bool_and (Wire.runs_read hw hy)

variable {t : α → Token d} {f : α → Format}

@[nc] theorem runs_Fits (ht : Runs m C t) (hf : Runs m C f) :
    Runs m C (fun a => (t a).Fits (f a)) := by
  apply runs_cases ht
  · intro _ _ _ _ h
    exact (Runs.const True).congr (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ e _ hg h
    exact (Gate.runs_Fits hg (Format.runs_width (hf.lift e))).congr
      (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ e _ _ _ _ _ hw h
    exact (Wire.runs_Fits hw (Format.runs_width (hf.lift e))).congr
      (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ e _ _ _ _ _ _ hk hb hy hw h
    have f := hf.lift e
    have n := Format.runs_width f
    have r := (hk.le (n.pow (.const 2) (IsPoly.const 2))).and
      ((hb.le (Format.runs_bands f)).and ((hy.lt n).and (Wire.runs_Fits hw n)))
    exact r.congr (h.mono (fun _ ha => by rw [ha]; rfl))

theorem runs_next {b wit : α → ℕ}
    (ht : Runs m C t) (hb : Runs m C b) (hw : Runs m C wit)
    (fit : ∀ᶠ a in C.l, (t a).Fits (f a)) (poly : C.Poly (fun a => (f a).width)) :
    Runs m C (fun a => (t a).next (b a) (wit a)) := by
  apply runs_cases ht
  · intro _ _ _ e h
    exact (hb.lift e).congr (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ D _ e g hg h
    have hy : D.Poly (fun a => (g a).target) := by
      apply IsPoly.mono (e.poly poly)
      filter_upwards [h, e.tendsto.eventually fit] with a ha hi
      rw [ha] at hi
      exact Nat.le_of_lt hi.1
    exact (Gate.runs_act hg (hb.lift e) hy).congr
      (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ e _ _ _ _ _ _ h
    exact (hb.lift e).congr (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ D _ e _ _ _ y _ _ _ hi hy he h
    have py : D.Poly y := by
      apply IsPoly.mono (e.poly poly)
      filter_upwards [h, e.tendsto.eventually fit] with a ha hi'
      rw [ha] at hi'
      exact Nat.le_of_lt hi'.2.2.1
    have m := hb.lift e
    exact (runs_toggle m hy ((runs_want he hy m).bool_and ((hw.lift e).testBit hi)) py).congr
      (h.mono (fun _ ha => by rw [ha]; rfl))

end Token

@[nc] theorem Op.runs_Fits {x : α → Op A} {f : α → Format}
    (h : Runs m C x) (hf : Runs m C f) :
    Runs m C (fun a => Op.Fits (x a) (f a)) := by
  apply h.sum_cases
  · intro _ _ _ e _ ht h'
    exact (Token.runs_Fits ht (hf.lift e)).congr (h'.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ e _ hg h'
    exact (Gateway.runs_Fits hg (hf.lift e)).congr (h'.mono (fun _ ha => by rw [ha]; rfl))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB
