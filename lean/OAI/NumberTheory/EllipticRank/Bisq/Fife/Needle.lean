module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Signal
public import OAI.NumberTheory.EllipticRank.Bisq.Ticket
public import OAI.NumberTheory.EllipticRank.Bisq.Pile

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

/-- Certificate of raw flags. `wave` amplifies; `flake` chops to dust;
`tune` reinterprets as Spot; `air` plays. -/
structure Needle (z : Archive) [z.Paver] where
  book : XTR.Cert (I := Button z.E) z.rawDeck XTR.precision XTR.certRadius replicas (ticket z.E).menu
  pure (v ω t) : z.PureCut ((book.flag v ω).cut t)

theorem needle [z.Paver] (r : z.CutRecord (ticket z.E)) : Nonempty (Needle z) := by
  have h : ∃ b : XTR.Cert (I := Button z.E) z.rawDeck XTR.precision XTR.certRadius
      replicas (ticket z.E).menu, ∀ v ω t, z.PureCut ((b.flag v ω).cut t) := by
    rw [replicas_eq]; exact ⟨r.book,r.pure⟩
  obtain ⟨b,p⟩ := h
  exact ⟨⟨b,p⟩⟩

namespace Needle

open Signal
variable [z.Paver] (n : Needle z) (v w : Temp z.E)

def wave := amp (n.book.flag v)

@[legal] theorem legal_wave : Legal n.wave := by unfold wave; legal

theorem quiet : n.wave (silence z.E) = silent z := by
  funext i; unfold wave amp silence silent
  rw [n.book.zero]
  ext1 t
  simp only [Flag.cut_scale tone, Flag.cut_zero, div_le_iff₀ tone, zero_mul]

def flake (i : Ear z.E) : Dust z :=
  (tooth v).chop (n.wave v i)

@[legal] theorem legal_flake : Legal n.flake := by
  classical
  have e : n.flake = fun v i =>
      if Soft v then fine.chop (n.wave v i) else big.chop (n.wave v i) := by
    funext v i; unfold flake tooth; split <;> rfl
  rw [e]
  unfold Soft
  legal

theorem clean [z.Ukulele] [z.PaverOK] (i t) : z.PureCut ((n.flake v i).val.cut t) := by
  apply Tooth.pure
  intro
  rw [wave,amp,Flag.cut_scale tone]
  exact n.pure ..

@[simp] theorem flake_silence (i) : n.flake (silence z.E) i = Dust.null z := by
  rw [flake,quiet,silent,Tooth.chop_zero]

theorem thin (h : Soft v) (i) : (n.flake v i).Box short := by
  rw [flake,tooth,ite_eq_left h]
  exact fine.fits _

def stem : Signal z := fun i => (n.flake v i).toRaw

@[legal] theorem legal_stem : Legal n.stem := by unfold stem; legal

variable {v w}

/-- A booking symmetry makes chopped signals coincide in RMS. -/
theorem transpose (p : HPerm (Ear z.E)) (e : tooth w = tooth v)
    (h : XTR.precision.Tiny (rate (fun i => n.book.flag w (p i)) (n.book.flag v)).val) :
    topS.Tiny (rate (fun i => n.stem w (p i)) (n.stem v)).val := by
  unfold stem flake
  rw [e]
  exact amp_chop _ _ _ h

theorem profile_wave (mv : Audible v) (mw : Audible w) (a : ℝˢ) (m : topS.Mod a) :
    (profile (n.wave v) (n.wave w) (z.main.G.res a)).val =ₐ[topS.v]
      Normal.htail (volume v w) a ^ 2 := by
  obtain ⟨c,rfl⟩ : ∃ c, a = alpha*c := ⟨_,(mul_div_cancel₀ a tone.ne').symm⟩
  have h : (profile (n.book.flag v) (n.book.flag w) (z.main.G.res c)).val =ₐ[XTR.precision.v]
      Normal.htail (XTR.sigma v w) c ^ 2 :=
    n.book.law (coord mv) (coord mw) (by trop)
  rw [volume,Normal.htail_scale _ _ tone.le,mul_pow]
  have e := profile_amp (n.book.flag v) (n.book.flag w) c (by trop)
  unfold Scale.res' at e
  rw [wave,wave,e]
  generalize profile _ _ _ = p at h ⊢
  generalize Normal.htail _ _ ^ 2 = u at h ⊢
  have d : topS.Tiny (alpha^2 * p.val - alpha^2 * u) := by rw [← mul_sub]; trop only [h]
  have e : topS.Tiny (((z.main.G.res alpha).val ^ 2 * p.val) - alpha^2*p.val) := by
    rw [← sub_mul,sq_sub_sq]
    rtrop only
  rtrop only [d,e]

theorem fee (mv : Audible v) : topS.Tiny (rate (n.stem v) (n.wave v)).val := by
  have f := rate_error (n.wave v) (tooth v)
  change rate (n.stem v) (n.wave v) ≤ _ at f
  have l := n.profile_wave mv (faint _) _ (tooth v).mod.neg
  have r := n.profile_wave (faint _) mv _ (tooth v).mod.neg
  rw [vol_comm] at r
  rw [quiet] at l r
  have g := crisp mv
  unfold loud at g
  unfold Scale.res' at f
  rtrop [rr (n.stem v) (n.wave v)]

theorem profile_stem (mv : Audible v) (mw : Audible w) (a : ℝˢ) (m : topS.Mod a) :
    (profile (n.stem v) (n.stem w) (z.main.G.res a)).val =ₐ[topS.v]
      Normal.htail (volume v w) a ^ 2 := by
  rtrop [n.fee mv,n.fee mw,vol_mod mv mw,n.profile_wave mv mw a m,
    Signal.change (n.stem v) (n.stem w) (n.wave v) (n.wave w) (z.main.G.res a)]
