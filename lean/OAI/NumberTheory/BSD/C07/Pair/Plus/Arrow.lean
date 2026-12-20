module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coupled
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Key
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceValid

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

variable [RFClosed]

namespace Marks

variable {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
  {pkt : PacketSys S G κ} (M : Marks pkt E cv)

def arrow (z : Axis) (i : κ) (a b : κ → ℚ) (s : MarkVal) :
    pkt.W (Herm.diag a) ⟶ₒ pkt.W (Herm.diag b) :=
  (M i (keyOut E cv z (b i - a i) s)).run _ _

def voice (z : Axis) (i : κ) (f : ℚ → κ → ℚ) :
    Voice (fun d => pkt.W (Herm.diag (f d))) where
  op d e := M.arrow z i (f d) (f e)

theorem voice_op (z i f d e s) :
    (M.voice z i f).op d e s = M.arrow z i (f d) (f e) s :=
  rfl

variable {z z' : Axis}

theorem arrow_one (hz : z.Fits cv) (i a) :
    M.arrow z i a a 1 = (pkt.W (Herm.diag a)).id := by
  rw [arrow, sub_self, hz.keyOut_one, MarkerAct.one, GOp.run_one]

variable {i j : κ} {a b c d : κ → ℚ} {s t : MarkVal}

theorem arrow_key (hz : z.Fits cv) (x : (geoMarkAlg E cv).Lbl Unit)
    (h : x.qwt = b i - a i) :
    M.arrow z i a b (key z x) = (M i x).run _ _ := by
  rw [arrow, ← h, hz.keyOut_key]

theorem voice_key (hz : z.Fits cv) {f p q} (hf : LineFit i f)
    (x : (geoMarkAlg E cv).Lbl Unit) (h : x.qwt = q - p) :
    (M.voice z i f).op p q (key z x) = (M i x).run _ _ :=
  M.arrow_key hz x (by rw [hf.live, hf.live, h])

theorem arrow_degree (hab : AxisStep i a b) :
    Herm.diag a + (M i (keyOut E cv z (b i - a i) s)).deg = Herm.diag b := by
  rw [MarkerAct.deg, wt_keyOut, ← hab.diag_sub, add_sub_cancel]

variable {M} in
theorem Valid.respects_arrow (h : M.Valid) (z i a b s) :
    pkt.Respects (M.arrow z i a b s) :=
  (h.mark i).respects _ _ _

variable {M} in
theorem Valid.arrow_comm (h : M.Valid) (hne : i ≠ j)
    (hab : AxisStep i a b) (hac : AxisStep j a c)
    (hbd : AxisStep j b d) (hcd : AxisStep i c d) :
    M.arrow z i c d s ∘ₒ M.arrow z' j a c t = M.arrow z' j b d t ∘ₒ M.arrow z i a b s := by
  have hi : d i - c i = b i - a i := by rw [hac i hne, hbd i hne]
  have hj : d j - b j = c j - a j := by rw [hab j hne.symm, hcd j hne.symm]
  unfold arrow
  rw [hi, hj]
  rw [← GOp.run_mul_right _ _ (M.arrow_degree hac), ← GOp.run_mul_right _ _ (M.arrow_degree hab),
      (h.commuting i j _ _).eq]

variable [GeoMarkAlg]

theorem arrow_add (hz : z.Fits cv)
    (hs : s ∈ marks E (z.w (b i - a i))) (ht : t ∈ marks E (z.w (b i - a i))) :
    M.arrow z i a b (s+t) = M.arrow z i a b s + M.arrow z i a b t :=
  (M i).add (hz.keyOut_add hs ht) ..

variable {M} in
theorem Valid.arrow_smul (h : M.Valid) (hz : z.Fits cv)
    (r : Kalg) (hs : s ∈ marks E (z.w (b i - a i))) :
    M.arrow z i a b (r • s) = (S.kRF G).act r (M.arrow z i a b s) := by
  rw [arrow, hz.keyOut_smul r hs]
  exact (h.mark i).linear.smul ..

theorem arrow_mul (hz : z.Fits cv) (hab : AxisStep i a b)
    (ht : t ∈ marks E (z.w (c i - b i))) (hs : s ∈ marks E (z.w (b i - a i))) :
    M.arrow z i a c (t*s) = M.arrow z i b c t ∘ₒ M.arrow z i a b s := by
  have h := hz.keyOut_mul ht hs
  rw [sub_add_sub_cancel] at h
  rw [arrow, h, MarkerAct.mul]
  exact GOp.run_mul_right _ _ (M.arrow_degree hab) _

end Marks

omit [RFClosed] in
/-- The nonzero part of a subaction is itself a voice on some tail. -/
def Voice.HasTail {C : Stage} {X : ℚ → C.Obj} (v : Voice X) (E : Geo)
    (K : C.Scalars Kalg) (z : Axis) (p : Set ℚ) (U : ∀ d, (X d).Cut) : Prop :=
  ∃ q ⊆ p, (∀ d ∈ p, d ∉ q → U d = ⊥) ∧ ∃ w : Voice (fun d => (U d).sub),
    w.Valid E K z q ∧ w.Intertwines v E z q (fun d => (U d).incl)

class MarksVoiceAPI : Prop where
  valid_voice {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
      {pkt : PacketSys S G κ} {M : Marks pkt E cv}
      (h : M.Valid) {m d} (hp : pkt.Base m d)
      {z : Axis} (hz : z.Fits cv) {i f} (hf : LineFit i f) :
    (M.voice z i f).Valid E (S.kRF G) z (Set.Ioi 0)
  packet_voice {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
      {pkt : PacketSys S G κ} {M : Marks pkt E cv}
      (h : M.Valid) {d} (hp : pkt.Base .axial d)
      {z : Axis} (hz : z.Fits cv) {i f} (hf : LineFit i f)
      (B : Box) (w : ℝ) (v : Col κ) (g : Dyad) (e : ℝ) :
    ((M.voice z i f).push (rfG _ (.slot B w))).HasTail E S.k.G.toScalars z (Set.Ioi 0)
      (fun t => OrderDual.ofDual (pkt.Y (Herm.diag (f t)) B w v g e))

alias Marks.Valid.valid_voice := MarksVoiceAPI.valid_voice
alias Marks.Valid.packet_voice := MarksVoiceAPI.packet_voice

end OAI.NumberTheory.BSD.C07
