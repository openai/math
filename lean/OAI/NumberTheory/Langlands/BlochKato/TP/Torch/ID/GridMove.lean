module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Black
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.PinAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-! Slot functoriality of pins -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup Filter
open scoped Ac Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [B.R.Ambient] [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI]

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI] in
private lemma slots [Jet.SetupAPI] [SlotsAPI] (hl : (Level.lie q).IsTape l) : l.HasSlots := by
  obtain ⟨_,_,_,ph⟩ := ((Level.isTape_lie _).mp hl).2
  exact (ph.slotSetup hl.full).slots.ambient

variable (G : Grid T) (hl : (Level.lie q).IsTape l) (hw : 0 ≤ w)
  {r' : ℝ} {s : Tape B.P r'} {m : s.Label q.G} (hm : (Level.lie q).IsTape m)
  {v : ℝ} (hv : 0 ≤ v) {p : Pin}
include G hl hw hm hv

private lemma push (g : Mor (t.T w).obj (s.T v).obj)
    (h : ∀ᶠ f in solar l, g.push ((t.T w).sat (l.kernel w f)) ≤ (s.T v).sat (m.kernel v f))
    (hp : 0 ≤ p) (fit : p.Fits q) :
    ((t.T w).map (s.T v) g).push (kPin q l w p) ≤ kPin q m v p := by
  have n := hl.tape.neutral hw
  have k := hm.tape.neutral hv
  have x := G.black hl hw hp fit
  apply (G.black hm hv hp fit).detect hm hv hp
  refine ⟨(clear_push n k g x.clear).1, fun a b c => ?_⟩
  rw [← solar_eq hl hm]
  filter_upwards [h,(x.toNight hl hw).shade a b c] with f ker shade
  exact shade_push (smul_nonneg b.le hp) n k x.clear g ker shade

variable [Jet.SetupAPI] [SlotsAPI]

private lemma move (g : Mor (t.T w).obj (s.T v).obj)
    (h : ∀ᶠ f in Profile.thin q.G, l.SlotOK 0 f → m.SlotOK 0 f →
      ∃ a, l.eval w f ≫ₐ a = g ≫ₐ m.eval v f)
    (hp : 0 ≤ p) (fit : p.Fits q) :
    ((t.T w).map (s.T v) g).push (kPin q l w p) ≤ kPin q m v p := by
  refine push G hl hw hm hv g ?_ hp fit
  filter_upwards [h.filter_mono (solar_thin l),solar_slot hl,
    (solar_slot hm).filter_mono (solar_eq hl hm).le] with f z b c
  obtain ⟨a,e⟩ := z (b _) (c _)
  exact push_eval ((slots hl).valid.eval_ker (b w) hw)
    ((slots hm).valid.eval_ker (c v) hv) e

private lemma reflect (g h : Mor (t.T w).obj (s.T v).obj)
    (comm : ∀ᶠ f in Profile.thin q.G, l.SlotOK 0 f → m.SlotOK 0 f →
      ∃ a b, l.eval w f ≫ₐ a = g ≫ₐ m.eval v f ∧ l.eval w f ≫ₐ b = h ≫ₐ m.eval v f ∧
        ∃ C : B.R.Bundle, ∃ c : Mor _ C.obj, ShortExactA (bip.lift a b) c)
    (hp : 0 ≤ p) (fit : p.Fits q) :
    ((t.T w).map (s.T v) g).pull (kPin q m v p) ⊓
    ((t.T w).map (s.T v) h).pull (kPin q m v p) = kPin q l w p := by
  refine le_antisymm ?_ ?_

  · rcases hw.eq_or_lt with e|pos
    · have : (⊥ : (t.T w).Cut) = ⊤ := eq_of_le_of_rk_ge bot_le (by
        rw [hl.tape.rk_T hw,Sb.rk_bot,← e,mul_zero])
      exact le_top.trans (this.ge.trans bot_le)
    have n := hl.tape.neutral hw
    have k := hm.tape.neutral hv
    have y := G.black hm hv hp fit
    have cl := clear_inf n (clear_pull k n g y.clear) (clear_pull k n h y.clear)
    apply (G.black hl hw hp fit).detect hl hw hp
    refine ⟨cl, fun a b c => ?_⟩
    have eq := (solar_eq hl hm).le
    filter_upwards [comm.filter_mono (solar_thin l),solar_slot hl,(solar_slot hm).filter_mono eq,
      ((y.toNight hm hv).shade a b c).filter_mono eq,
      (solar_aims hl pos).mass_lt tendsto_const_nhds pos] with f z i j shade mass
    obtain ⟨_,_,eg,eh,C,d,ex⟩ := z (i _) (j _)
    apply shade_back (smul_nonneg b.le hp) ((slots hl).valid.eval_ker (i w) hw)
      ((slots hm).valid.eval_ker (j v) hv) ((slots hl).valid.eval_epic (i w) mass) eg eh ex shade
    · exact (push_sat _ (rat cl) (rat y.clear)).mpr (Mor.push_le_iff.mpr inf_le_left)
    · exact (push_sat _ (rat cl) (rat y.clear)).mpr (Mor.push_le_iff.mpr inf_le_right)
  · rw [le_inf_iff, ← Mor.push_le_iff, ← Mor.push_le_iff]
    constructor <;> refine move G hl hw hm hv _ (comm.mono ?_) hp fit <;>
      intro f z i j <;> obtain ⟨_,_,eg,eh,_⟩ := z i j
    · exact ⟨_, eg⟩
    · exact ⟨_, eh⟩


omit hm hv

lemma Grid.knob (post : ∀ {q' : LieQuotient T.K} (le : q' ≤ q) {p : Pin},
      0 ≤ p → p.Fits q' → kPin q' (l.post (LieQuotient.projOfLE le)) w p = kPin q l w p) :
    Knob q l w where
  clear hp fit := (G.black hl hw hp fit).clear
  dark hp fit := (G.black hl hw hp fit).dark
  detect hp fit _ hx d := (G.black hl hw hp fit).detect hl hw hp (night hl hw hx d)
  rank hp fit := (G.black hl hw hp fit).rank hl hw hp
  zero := Grid.zero hl hw
  sup hp fp hd fd := G.sup hl hw hp fp hd fd
  post := post
  kernel hm _ hv g h _ hp fit := by
    refine push G hl hw hm hv g ?_ hp fit
    filter_upwards [h.filter_mono (solar_thin l),solar_rat hl hw,
      (solar_rat hm hv).filter_mono (solar_eq hl hm).le] with _ k r s
    exact (push_sat _ r s).mpr k
  slots hm _ hv g h _ hp fit := move G hl hw hm hv g h hp fit
  reflect hm _ hv g h c _ hp fit := ID.reflect G hl hw hm hv g h c hp fit

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
