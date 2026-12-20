module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decode
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Carriage of mask projectors

Criteria for carrying mask projectors between good trial cells via a
compatible arrow, possibly after tensoring a spectator on the source.

We apply the simultaneous-approximation clause of Decoder: if matched
observations (all sufficiently large trial indices, plus clock observations)
of two cells are related appropriately, the whole mask algebra participates
in the same relation in the rank closure.

For the bridge loop a similar argument will apply to specialized observations.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Arr Cut Set

variable {C : Sheet} [C.Length]

namespace Carrier

variable {c c' : Cell C}

public lemma bounded (hc : c.Good) (e : Expr) : c.kern e ≤ c.host.full := by
  induction e with
  | var => exact hc.gen_le _
  | top => exact bot_le
  | bot => exact le_rfl
  | inf _ _ h₁ h₂ => exact sup_le h₁ h₂
  | sup _ _ h₁ _ => exact inf_le_of_left_le h₁

/-- Carry the target clock from a source observation of the same subband,
and success observations with fixed time lag and skipped prefix. -/
public structure Observes (c c' : Cell C) (k : ℕ) (g : ℝ) (R : C.Cut → C.Cut → Prop) : Prop where
  box : c'.box.band ≤ c.box.band
  clk (A' : Box) (ha : A' ≤ c'.box) :
    ∃ A : Box, A ≤ c.box ∧ A.band = A'.band ∧ R (c.clk A) (c'.clk A')
  widths (n) : c'.w (n+k) = c.w n
  wins (n : ℕ) {e e' l : ℝ} (hg : e = e' + l*g)
      (he : c.Legal ⟨n,e,l⟩) (he' : c'.Legal ⟨n+k,e',l⟩) (i s) :
    R (c.win ⟨n,e,l⟩ i s) (c'.win ⟨n+k,e',l⟩ i s)

/-- Same observation time; compatibility of subboxes. -/
public structure Direct (c c' : Cell C) (k : ℕ) (R : C.Cut → C.Cut → Prop) : Prop where
  box : c'.box ≤ c.box
  clk (A : Box) (ha : A ≤ c'.box) : R (c.clk A) (c'.clk A)
  widths (n) : c'.w (n+k) = c.w n
  wins (n : ℕ) {e l : ℝ}
      (he : c.Legal ⟨n,e,l⟩) (he' : c'.Legal ⟨n+k,e,l⟩) (i s) :
    R (c.win ⟨n,e,l⟩ i s) (c'.win ⟨n+k,e,l⟩ i s)

/-- Preservation rules on expression kernels. -/
public structure Endures (c c' : Cell C) (R : C.Cut → C.Cut → Prop) : Prop where
  bot : R ⊥ ⊥
  full : R c.host.full c'.host.full
  mono_left {a b b'} : c.kern a ≤ c.kern b → R (c.kern b) (c'.kern b') →
    R (c.kern a) (c'.kern b')
  sup {a b a' b'} : R (c.kern a) (c'.kern a') → R (c.kern b) (c'.kern b') →
    R (c.kern a ⊔ c.kern b) (c'.kern a' ⊔ c'.kern b')
  inf {a b a' b'} : R (c.kern a) (c'.kern a') → R (c.kern b) (c'.kern b') →
    R (c.kern a ⊓ c.kern b) (c'.kern a' ⊓ c'.kern b')

variable {R : C.Cut → C.Cut → Prop} {k : ℕ} {g : ℝ}

omit [C.Length] in
lemma observes (h : Direct c c' k R) : Observes c c' k 0 R where
  box := h.box.1
  clk A ha := ⟨A, ha.trans h.box, rfl, h.clk A ha⟩
  widths := h.widths
  wins n _ _ _ hg := by
    rw [hg, mul_zero, add_zero]
    exact h.wins n

private lemma makeMatch (hc : c.Good) (h : Observes c c' k g R) (r : Endures c c' R) :
    c.Match c' (fun x y => R (c.kern x) (c'.kern y)) c.box.nuHi (-(c.box.nuHi*g)) where
  band := h.box
  top := r.bot
  bot := r.full
  inf := r.sup
  sup := r.inf
  slope := le_rfl
  disj := by
    intro I _ _
    exact r.mono_left (b := .bot) (bounded hc _) r.full
  subband := by
    intro I hi hne
    obtain ⟨A,ha,he,hR⟩ :=
      h.clk _ (c'.box.withBand_le (Band.inter_le_right hne))
    refine r.mono_left (b := clock A) ?_ hR
    exact hc.clock_le ⟨he.trans_le (Band.inter_le_left hne), ha.2⟩ (c.box.withBand_le hi)
  successes w m := by
    obtain ⟨a,ha,hw⟩ := Filter.frequently_atTop.mp (hc.repeat_width w) m
    exact ⟨a,ha,a+k,ha.trans (Nat.le_add_right ..),hw,(h.widths a).trans hw,
      fun e he he' i s => h.wins a (by rw [add_assoc, neg_add_cancel, add_zero]) he he' i s⟩

public theorem Observes.in_closure [Decoder] [C.Complete]
    (h : Observes c c' k g R) (hc : c.Good) (hc' : c'.Good) (r : Endures c c' R)
    {M} (hm : MeasurableSet M) :
    (c.mask M, c'.mask M) ∈ closure {p : C.Cut × C.Cut |
      p.1 ≤ c.host.full ∧ p.2 ≤ c'.host.full ∧ R p.1 p.2} := by
  refine closure_mono ?_ (Decoder.simultaneous hc hc' (makeMatch hc h r) hm)
  rintro _ ⟨⟨x,y⟩,hr,rfl⟩
  exact ⟨bounded hc x, bounded hc' y, hr⟩

/-! ## Generic carriage -/

variable [C.Tensor] [C.Rectangle]
variable {Y : C.Ob} {f : C.Arr}

omit [C.Length] in
private lemma mul_endures (hf : f :ₒ c.host * Y ⟶ c'.host) :
    Endures c c' (fun U V => f.map (U * Y.full) ≤ V) where
  bot := by rw [bot_mul_cut, map_bot]
  full := by rw [← hf.tgt]; exact map_le_full ..
  mono_left le h := (f.map_mono (mul_le_mul' le le_rfl)).trans h
  sup h h' := by rw [sup_mul_cut, map_sup]; exact sup_le_sup h h'
  inf h h' := le_inf
    ((f.map_mono (mul_le_mul' inf_le_left le_rfl)).trans h)
    ((f.map_mono (mul_le_mul' inf_le_right le_rfl)).trans h')

variable [C.Complete] [C.ProductLength] [Decoder]

/-- Generic carriage with a spectator. -/
public theorem Direct.comm_mul
    (h : Direct c c' k (fun U V => f.map (U * Y.full) ≤ V))
    (hc : c.Good) (hc' : c'.Good) (hf : f :ₒ c.host * Y ⟶ c'.host)
    {M} (hm : MeasurableSet M) :
    c'.proj M ⊚ f = f ⊚ (c.proj M * Y.id) := by
  have carries {N} (hn : MeasurableSet N) : f.map (c.mask N * Y.full) ≤ c'.mask N := by
    have closed : IsClosed {p : C.Cut × C.Cut | f.map (p.1 * Y.full) ≤ p.2} :=
      isClosed_le (f.continuous_map.comp (continuous_fst.mul continuous_const)) continuous_snd
    have hi := closure_minimal (fun _ hp => hp.2.2) closed
      ((observes h).in_closure hc hc' (mul_endures hf) hn)
    exact hi
  have s := Decoder.decoded hc
  have t := Decoder.decoded hc'
  have p : (c.proj M * Y.id).Proj (c.host * Y) := by
    have := c.proj_on M
    constructor
    · exact this.mul ⟨rfl,rfl⟩
    · rwₒ [← comp_mul_id, (s.proj_spec hm).idem]
  symm
  rw [p.intertwine_iff (t.proj_spec hm).toProj hf]
  let : C.FlatRects := ProductLength.flatRects
  rw [im_mul, Ob.im_id, (s.proj_spec hm).im, (t.proj_spec hm).im,
    ker_mul_id, s.ker_proj hm, t.ker_proj hm]
  exact ⟨carries hm.compl, carries hm⟩

public theorem Direct.comm
    (h : Direct c c' k (fun U V => f.map U ≤ V))
    (hc : c.Good) (hc' : c'.Good) (hf : f :ₒ c.host ⟶ c'.host)
    {M} (hm : MeasurableSet M) :
    c'.proj M ⊚ f = f ⊚ c.proj M := by
  simpa only [Ob.id_one, mul_one] using Direct.comm_mul (Y := 1) (k := k) (f := f)
    (by simpa only [Ob.full_one, mul_one] using h) hc hc'
    (by rw [mul_one]; exact hf) hm

end Carrier
end OAI.NumberTheory.BSD.RADCOM.Trials
