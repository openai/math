module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Contest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

namespace Winner
variable {f : File} (w : Winner V f)

theorem shock_range (S n) :
    0 ≤ echo w.Z w.r S n ∧ echo w.Z w.r S n ≤ d2 (w.Z S) (w.Z ∅) := by
  have lz : Legal w.Z := w.raw.legal
  exact ⟨ex_nn _, by rw [← ex_zero]; exact ex_down (by rtrop)⟩

theorem upper (S) : d2 (w.Z S) (w.Z ∅) ≤ V.dim := by
  have lz : Legal w.Z := w.raw.legal
  unfold d2; focus_sum; intro i
  unfold e; stage (w.Z S i) (w.Z ∅ i) [w.raw.unit S i,w.raw.unit ∅ i]
  intro; intros; cash

theorem bang :
    (w.r.val * V.dim.val)^2 ≼ share w.S w.n * (echo w.Z w.r w.S w.n).val^2 := by
  obtain ⟨i,m⟩ : ∃ i, i ∈ deck := by
    have h : 0 < HFinset.card deck := by rw [deck_card]; xrtrop +cash
    standardize with h; exact Finset.card_pos.mp h
  have a := w.best {i} (by standardize with m; simpa) 1 (by xrtrop +cash)
  unfold prize at a
  have lz : Legal w.Z := w.raw.legal
  have b := ex_fee (w.Z {i}) (w.Z ∅) (G.res (radius w.r 1))
  rw [← echo] at b
  have c : HFinset.card ({i} : Mask) = 1 := by standardize; simp
  have d : (radius w.r 1)^2 ≺ w.r.val := by
    unfold radius toe; rw [flex_one]; rtrop only [w.raw.pos]
  xrtrop +cash only [w.coarse,w.cap,w.raw.big,w.raw.pos,w.raw.signal i m,a,b,c,d]

theorem shock : 0 < echo w.Z w.r w.S w.n ∧
    ¬ ledgerD.Tiny (echo w.Z w.r w.S w.n).val ∧
    ledgerD.Mod (echo w.Z w.r w.S w.n).val := by
  xrtrop +cash only [w.coarse,w.raw.mass,w.raw.big,w.raw.pos,w.raw.pays,w.cap,w.bang,
    w.upper w.S,w.shock_range w.S w.n]

theorem mesh : HFinset.card w.S ≤ short := by
  rw [← deck_card]; have h := w.subset; standardize with h; exact Finset.card_le_card h

theorem fits : 0 < w.n ∧ HFinset.card w.S ≤ extent := by
  have a := w.raw.growth _ w.subset
  unfold Kayak.cap at a
  xrtrop (effort := 5000000) +cash only [w.coarse,w.raw.big,w.raw.pos,w.mesh,w.cap,w.bang,w.shock_range w.S w.n,a]

theorem saturated (S n) (h : radius w.r n = 1) : echo w.Z w.r S n = 0 := by
  have lz : Legal w.Z := w.raw.legal
  unfold echo ex; rw [h]; focus_sum; intro i
  unfold Flag.excess
  rw [show G.res 1 = 1 from by rtrop]
  stage (w.Z S i) (w.Z ∅ i) [w.raw.unit S i,w.raw.unit ∅ i]
  intro; intros; cash

theorem best' (S) (m : S ⊆ deck) (n : ℕˢ) :
    share S n * (echo w.Z w.r S n).val^2 ≼
      share w.S w.n * (echo w.Z w.r w.S w.n).val^2 := by
  rcases le_total n bank with h|h
  · have a := w.best _ m n h; unfold prize at a
    xrtrop (effort := 5000000) +cash only [w.coarse,w.cap,w.mesh,w.shock,h,a]
  have a := w.saturated S n (by
    unfold radius toe
    rtrop only [w.coarse,w.raw.pays,w.raw.pos,flex_mono h,flex_bank,flex_ge bank])
  rw [a]; rtrop only

def amp := radius w.r w.n

theorem tuning :
    w.amp = toe w.r * flex w.n ∧ 0 < w.amp ∧ w.amp < 1 ∧ ¬ ledgerD.Tiny w.amp := by
  have b : w.amp ≠ 1 := fun h => w.shock.1.ne' (w.saturated _ _ h)
  unfold amp radius toe at *
  xrtrop +cash only [w.coarse,w.raw.pays,w.raw.pos,w.fits.1,flex_ge w.n,b]

def gain := w.amp⁻¹
theorem high : 1 ≤ w.gain ∧ ledgerD.Mod w.gain := by
  unfold gain
  exact ⟨(one_le_inv₀ w.tuning.2.1).mpr w.tuning.2.2.1.le, by trop [w.tuning]⟩

theorem mg : G.Mod w.gain := w.high.2.mono w.coarse

/-- Gain in G.R (reciprocal amplitude). -/
def ampR := G.res w.gain

/-- Winning excess in zoomed coordinates. -/
def mass := w.ampR ^ 2 * echo w.Z w.r w.S w.n

theorem size : 1 ≤ w.ampR ∧ 0 < w.mass ∧ ledgerD.Mod w.mass.val ∧
    ¬ ledgerD.Tiny w.mass.val := by
  unfold mass ampR
  rtrop only [w.high,w.shock,w.coarse]

theorem damp {x : G.R} (n : 0 ≤ x) (h : x/V.dim ≤ mist w.r) :
    Small water w.mass (w.ampR ^ 2 * x) := by
  unfold Small water mass ampR; unfold mist at h
  xrtrop (effort := 5000000) +cash only [n,h,w.high,w.raw.big,w.cap,w.bang,w.shock,w.coarse]
