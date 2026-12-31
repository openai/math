module

public import OAI.NumberTheory.Langlands.Bose.ReadLaw.WindowReads
public import OAI.NumberTheory.Langlands.Bose.Placements
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Mixed upgrades and changes of variable

Tools for the marginal estimate: two upgrades on the same observable
combine as an upgrade between maxima of the respective profiles. An
upgrade of `y` is equivalent to that of `y+z` if the full exposure of
`z` is already available.
-/

public section

namespace OAI.NumberTheory.Langlands.Bose

open Tensor

section
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {p : Price Space K} {τ b} {s : Back Space K A} (H : ReadLaw p τ b s)
  {x : Sheet Space A} {y z : A} {l : Lens Space} {g f : Space → ℝ}

include H

theorem ReadLaw.upgrade_add (h : l.Upgrade g f)
    (hy : Reads p b s x y g) (hz : Reads p b s x z f) :
    Under p s (x * l.sheet b y) (x * l.sheet b (y+z)) ∧
    Under p s (x * l.sheet b (y+z)) (x * l.sheet b y) := by
  have hz' := H.mono hz hy.pl h.le
  constructor
  · have r := H.add' hy hz'
    have k := H.add' (H.upgrade_read h r) ((H.neg hz).right _)
    rw [add_neg_cancel_right] at k
    have u := ((H.upgrade_del h (y+z)).del_right x).mul_right (l.sheet b y)
    exact u.trans (H.upgrade_free h k)
  · have k := H.add' (H.upgrade_read h hy) (hz.right _)
    have u := ((H.upgrade_del h y).del_right x).mul_right (l.sheet b (y+z))
    exact u.trans (H.upgrade_free h k)

theorem ReadLaw.window_add [ChordAPI] {B : Body} {k a c} (h : InBand a c B k)
    (hy : Reads p b s x y (fun z => B z.snd)) (hz : Reads p b s x z (fun z => k z.snd)) :
    Under p s (x * window b B k y) (x * window b B k (y+z)) ∧
    Under p s (x * window b B k (y+z)) (x * window b B k y) :=
  H.upgrade_add h.upgrade hy hz
end

theorem Lens.Upgrade.pair {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l l' : Lens E} {g g' f f'} (h : l.Upgrade g f) (h' : l'.Upgrade g' f') :
    (l.append l').Upgrade (fun z => max (g z) (g' z)) (fun z => max (f z) (f' z)) := by
  let k z := max (g z) (g' z)
  have w := h'.mono (show g' ≤ k from fun _ => le_max_right _ _)
  have r := h.mono (show g ≤ fun z => max (f' z) (k z) from fun z =>
    le_trans (le_max_left _ (g' z)) (le_max_right _ _))
  have hk : ∀ z, max (f z) (max (f' z) (k z)) = max (f z) (f' z) := fun z => by
    rw [← max_assoc, max_eq_left (max_le_max (h.le z) (h'.le z))]
  simpa only [hk] using w.trans r

open scoped RealInnerProductSpace

theorem inner_jump (x : ℝ) (z : Space) : ⟪pt x 0, z⟫ = x * z.fst := by
  rw [← pt_eta z, inner_pt, inner_zero_left, add_zero, pt_fst]

variable {K L ι : Type} [Field K] [Finite ι] {p : Price Space K} {τ b}
  {s : Back Space K (L → K)} {f : L → ι}

theorem jump_labels (f : L → ι) (B : Body) (T : ℝ) :
    (labels (K := K) B.base f).place (pt T 0 + ·) = labels (B.sites T) f := by
  classical
  rw [place_labels _ _ (add_right_injective _)]
  congr 1
  unfold Body.base Body.sites
  rw [Finset.image_image]
  congr 1
  funext z
  change pt T 0 + pt 0 z = pt T z
  conv_lhs => rw [← pt_eta (pt T 0 + pt 0 z)]
  change pt (T+0) (0+z) = pt T z
  rw [add_zero, zero_add]

theorem ReadLaw.sites_read (H : ReadLaw p τ b s) {x : Sheet Space (L → K)}
    {B : Body} {T : ℝ} (h : Free p s x (labels (B.sites T) f))
    (y : L → K) (hy : ∀ l l', f l = f l' → y l = y l')
    (hd : ∀ l, τ.abs (y l) ≤ 1) :
    Reads p b s x y (fun z => T * z.fst + B z.snd) := by
  have hd' : ∀ l, τ.charge (y l) ≤ ↑(-0 / b) := fun l => by
    simpa only [Tariff.charge_le_iff, neg_zero, zero_div, WithBot.coe_zero, Tariff.size_zero]
      using hd l
  simpa only [Body.supp_sites, add_zero] using
    H.labels_read (B.sites_nonempty T) h y hy 0 hd'

variable {B C : Body} {a d a' d' : ℝ} {g k : ℂ → ℝ}

open _root_.MeasureTheory

theorem ReadLaw.pay_pair [ChordAPI] (H : ReadLaw p τ b s)
    (hg : InBand a d B g) (hk : InBand a' d' C k)
    {x : Sheet Space (L → K)} {y : L → K} {T : ℝ}
    (h₁ : Reads p b s x y (fun z => B z.snd))
    (h₂ : Reads p b s x y (fun z => T * z.fst + C z.snd)) :
    Pays p s x (window b B g y * (window b C k y).place (pt T 0 + ·))
      (∫ z : Space,
        Max.max (g z.snd) (T * z.fst + k z.snd) -
        Max.max (B z.snd) (T * z.fst + C z.snd)
        ∂(beta b)) := by
  have hu := hg.upgrade.pair (hk.upgrade.translate (pt T 0))
  simp only [inner_jump] at hu
  have hw := H.upgrade_pay hu (H.max h₁ h₂)
  rwa [Lens.sheet_append, Lens.sheet_translate] at hw

end OAI.NumberTheory.Langlands.Bose
