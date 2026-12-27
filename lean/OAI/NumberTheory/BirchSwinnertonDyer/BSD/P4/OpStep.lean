module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnNil

/-!
# Coherence of Has with Step

`Matches` is a zone condition on matrices to guarantee a pair of word
operations are compatible along a Step. `.pt_le` for fee inequalities,
`.rel` in the reverse inequality (the exact-fee case follows either way).

For single gates (e.g. global operations) the condition follows directly
from the matrix match.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {C : Context} {W V : WX C}
variable {x y : W.α → Wrd W.I} {x' y' : V.α → Wrd V.I}
variable {ps : List (Cut W.T)} {qs : List (Cut V.T)}

/-- Spelled with the tray literal, useful for passing Has arguments. -/
lemma Station.Slot.wxBlank (h : W.station.Slot ps x) :
    WX.Tray.Blank (W := W) ⟨x,ps⟩ := WX.Tray.Solid.blank h

namespace WX.Step

variable (s : W.Step V)

/-- Single-step compatibility on zones.
Heterogeneous equality to allow different presentations of shapes;
used with `MatchTray` which fixes the shape identification. -/
structure Matches (ps : List (Cut W.T)) (qs : List (Cut V.T))
    (f : ∀ i, WOp (x i) (y i)) (g : ∀ i, WOp (x' i) (y' i)) : Prop where
  zones (t : V.Probe) : ∃ z,
    (s.probe t).Zoned W.dial ps f z ∧ t.Zoned V.dial qs g (z.reaxis s.e) ∧
    ∀ ℓ, (z.reaxis s.e).Labels ℓ →
      (g t.i).mat t.p ℓ ≍ (f (s.r t.i)).mat t.p (ℓ ∘ s.e)

variable {s}
variable {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (x' i) (y' i)}
variable {d : W.T} {e : V.T}

namespace Matches

variable {k : Gate W.b W.I} {j : Gate V.b V.I}

lemma of_gate (hk : k.WF) (hj : j.WF)
    (hf : ∀ i, (f i).Single (k.key i)) (hg : ∀ i, (g i).Single (j.key i))
    (hz : ∀ i, (k.key (s.r i)).zone.reaxis s.e = (j.key i).zone)
    (h : ∀ i p ℓ, (j.key i).Labels ℓ →
      (g i).mat p ℓ ≍ (f (s.r i)).mat p (ℓ ∘ s.e)) :
    s.Matches (k.cuts W.dial) (j.cuts V.dial) f g where
  zones t := by
    refine ⟨_,(s.probe t).zoned_gate _ hk (hf _),?_⟩
    change t.Zoned _ _ _ ((k.key (s.r t.i)).zone.reaxis s.e) ∧ _
    rw [hz]
    exact ⟨t.zoned_gate _ hj (hg _), fun ℓ a => h _ _ _ ((WKey.labels_zone ..).mp a)⟩

lemma of_glob (hf : ∀ i, (f i).Single .glob) (hg : ∀ i, (g i).Single .glob)
    (h : ∀ i p ℓ, (g i).mat p ℓ ≍ (f (s.r i)).mat p (ℓ ∘ s.e)) :
    s.Matches [] [] f g :=
  of_gate Gate.wf_glob Gate.wf_glob hf hg (fun _ => rfl) (fun _ _ _ _ => h ..)

lemma of_works (hf : W.station.Works k d f) (hg : V.station.Works j e g)
    (key : ∀ i, (k.key (s.r i)).reaxis s.e = j.key i)
    (h : ∀ i p ℓ, (j.key i).Labels ℓ →
      (g i).mat p ℓ ≍ (f (s.r i)).mat p (ℓ ∘ s.e)) :
    s.Matches (k.cuts W.dial) (j.cuts V.dial) f g :=
  of_gate hf.wf hg.wf hf.single hg.single (by intro; simp [key]) h

lemma grows (hx : W.station.Slot ps x) (hy : V.station.Slot qs (s.word x))
    (e : s.MatchTray ⟨x,ps⟩ ⟨s.word x,qs⟩) :
    hx.Grows s.r s.e s.sub hy (s.slotTxnG hx.wxBlank hy.wxBlank e) :=
  fun t => ⟨s.descends_probe hx hy e t, s.push_slotTxn hx hy e t⟩

section
variable (h : s.Matches ps qs f g)
variable (hf : W.station.Has ps d f) (hg : V.station.Has qs e g)
variable (hx : s.MatchTray ⟨x,ps⟩ ⟨x',qs⟩) (hy : s.MatchTray ⟨y,ps⟩ ⟨y',qs⟩)
include h

lemma pt_le (le : s.tm.lin d ≤ e) (v : Pt (W.station.slot x ps)) :
    (s.slotTxnG hf.tgt.wxBlank hg.tgt.wxBlank hy).pt ((W.station.eval ps d f).pt v) ≤
      (V.station.eval qs e g).pt ((s.slotTxnG hf.src.wxBlank hg.src.wxBlank hx).pt v) := by
  have X : s.word x = x' := hx.w
  have Y : s.word y = y' := hy.w
  subst x' y'
  refine hf.pt_grow_le hg (grows _ _ hx) (grows _ _ hy) (fun t => ?_) le v
  obtain ⟨z,hz,hz',m⟩ := h.zones t
  refine ⟨z,hz,hz',fun ℓ a => ?_⟩
  unfold WOp.testMat
  erw [eq_of_heq (m ℓ a)]

lemma pt_eq (eq : s.tm.lin d = e) (v : Pt (W.station.slot x ps)) :
    (s.slotTxnG hf.tgt.wxBlank hg.tgt.wxBlank hy).pt ((W.station.eval ps d f).pt v) =
      (V.station.eval qs e g).pt ((s.slotTxnG hf.src.wxBlank hg.src.wxBlank hx).pt v) :=
  Pt.eq_of_le (h.pt_le hf hg hx hy eq.le v) ((s.tm.add v.deg d).trans (by rw [eq]; rfl))

lemma rel (le : e ≤ s.tm.lin d) :
    (s.slotTxnG hf.src.wxBlank hg.src.wxBlank hx).Rel
      (s.slotTxnG hf.tgt.wxBlank hg.tgt.wxBlank hy)
      (W.station.eval ps d f) (V.station.eval qs e g) := by
  refine Txn.rel_pt s.rays hg.tgt.wxBlank.pm.toIsWeak
    hf.src.wxBlank.pm.spannedHigh hf.tgt.wxBlank.pm.spannedHigh (fun v => ?_)
  refine le_trans (Sat.pt_relax _ le _) (le_of_eq ?_)
  erw [← hg.eval_relax le]
  exact (h.pt_eq hf (hg.relax le) hx hy rfl v).symm

lemma natRel (h0 : W.station.Has ps 0 f) (j0 : V.station.Has qs 0 g)
    (hx : s.MatchTray ⟨x,ps⟩ ⟨x',qs⟩) (hy : s.MatchTray ⟨y,ps⟩ ⟨y',qs⟩) :
    (s.slotTxnG h0.src.wxBlank j0.src.wxBlank hx).NatRel
      (s.slotTxnG h0.tgt.wxBlank j0.tgt.wxBlank hy)
      (W.station.eval0 ps f) (V.station.eval0 qs g) :=
  (h.rel h0 j0 hx hy (by simp)).nat
end

section
variable (h : s.Matches [] [] f g)
variable (hf : W.station.Has [] d f) (hg : V.station.Has [] e g)
variable (hx : s.word x = x') (hy : s.word y = y')
include h hg

lemma ptX_le (le : s.tm.lin d ≤ e) (v : Pt (W.XG (.clear _) x)) :
    (s.txnToG (.clear _) hf.tgt.valid hy).pt ((W.station.evalX d f).pt v) ≤
      (V.station.evalX e g).pt ((s.txnToG (.clear _) hf.src.valid hx).pt v) := by
  have a := h.pt_le hf hg ⟨hx,.nil⟩ ⟨hy,.nil⟩ le v
  rw [slotTxn_nil, slotTxn_nil] at a
  exact a

lemma ptX_eq (eq : s.tm.lin d = e) (v : Pt (W.XG (.clear _) x)) :
    (s.txnToG (.clear _) hf.tgt.valid hy).pt ((W.station.evalX d f).pt v) =
      (V.station.evalX e g).pt ((s.txnToG (.clear _) hf.src.valid hx).pt v) :=
  Pt.eq_of_le (h.ptX_le hf hg hx hy eq.le v) ((s.tm.add v.deg d).trans (by rw [eq]; rfl))

lemma relX (le : e ≤ s.tm.lin d) :
    (s.txnToG (.clear _) hf.src.valid hx).Rel
      (s.txnToG (.clear _) hf.tgt.valid hy)
      (W.station.evalX d f) (V.station.evalX e g) := by
  have a := h.rel hf hg ⟨hx,.nil⟩ ⟨hy,.nil⟩ le
  rw [slotTxn_nil, slotTxn_nil] at a
  exact a

end

lemma natRelX (h : s.Matches [] [] f g)
    (hf : W.station.Has [] 0 f) (hg : V.station.Has [] 0 g)
    (hx : s.word x = x') (hy : s.word y = y') :
    (s.txnToG (.clear _) hf.src.valid hx).NatRel
      (s.txnToG (.clear _) hf.tgt.valid hy)
      (W.station.evalX0 f) (V.station.evalX0 g) :=
  (h.relX hf hg hx hy (by simp)).nat

end Matches
end WX.Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
