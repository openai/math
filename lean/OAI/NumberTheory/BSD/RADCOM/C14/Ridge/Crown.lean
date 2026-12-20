module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Tag
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-! Coherence of the sum flag (crown) of a ridge. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum Filter

variable {W : Coh} [W.Here] {D : Drum W}

/-- Stability and low cost, and monotone under slot inclusions. -/
structure Leeward (D : Drum W) (U : Thread W) : Prop extends D.Calm U where
  up {A B : Box} : A ≤ B → ∀ w, (D.up A B w).map (U A w) ≤ U B w

section
variable {U V : Thread W}

omit [W.Here] in
theorem Leeward.stitched {a} (x : Leeward D U)
    (rate : ∀ B w, len (U B w) = W.r (D.S B w) * a) : D.Stitched U a :=
  ⟨x.stable, x.up, rate⟩

variable [BackAPI] [DrumAPI] (h : D.Good)
include h

theorem Leeward.sup (x : Leeward D U) (y : Leeward D V) : Leeward D (U ⊔ V) where
  toCalm := x.toCalm.sup h y.toCalm
  up l w := by simp only [Pi.sup_apply, Arr.map_sup]; exact sup_le_sup (x.up l w) (y.up l w)

omit [DrumAPI] in
theorem leeward_bot : Leeward D ⊥ where
  toCalm := h.calm_bot
  up _ _ := by simp

theorem leeward_sup {ι : Type*} {s : Finset ι} {U : ι → Thread W}
    (x : ∀ i, Leeward D (U i)) : Leeward D (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact leeward_bot h
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    exact (x a).sup h ih

end

variable {R : Type*} [Fintype R] {rel : Setoid R} {Z : Ridge W R}
variable (z : Z.Good D rel) (h : D.Good)

namespace Wind
include z

theorem leeward (r s) : Leeward D (Z.tier r s) :=
  ⟨⟨(z.stitched r s).stable, z.low r s⟩,(z.stitched r s).up⟩

theorem reg (r s B w) : W.Regular (D.S B w) (Z.tier r s B w) :=
  ((z.stitched r s).stable B).regular w

theorem in_sector (r s B w) : Z.tier r s B w ≤ Z.sector r B w :=
  (z.ladder r).le s B w

theorem crown_ladder : Ladder D.full Z.crown := by
  rw [← z.crown_floor]
  exact ladder_sup (fun r _ => z.ladder r)

theorem len_crown (s B w) : len (Z.crown s B w) = ∑ r, len (Z.tier r s B w) := by
  rw [crown_apply]
  exact (z.direct B w).len_sup (fun r => in_sector z r s B w)

theorem crown_mean : D.mean Z.crown = ∑ r, pay (fun s => D.frac (Z.tier r s)) := by
  rw [← pay_sum]
  exact pay_congr fun s => by rw [Drum.frac, len_crown z, Finset.sum_div]; rfl

variable [BackAPI] [DrumAPI]
include h

theorem crown_leeward (s) : Leeward D (Z.crown s) :=
  leeward_sup h (fun r => leeward z r s)

theorem crown_stitched (s) : D.Stitched (Z.crown s) (∑ r, Z.frac r s) :=
  (crown_leeward z h s).stitched fun B w => by
    rw [len_crown z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (z.stitched r s).len B w

theorem crown_host (s B w) : W.BHost (D.S B w) (Z.crown s B w) :=
  (((crown_leeward z h s).stable B).regular w).toBHost

theorem le_bar {p : Nat.Primes} {d} (hd : 0 ≤ d) (s B w r) :
    D.bar p d B w (Z.tier r s B w) ≤ D.bar p d B w (Z.crown s B w) :=
  (W.extended p).bar_mono hd (crown_host z h s B w) (by
    rw [crown_apply]
    exact Finset.le_sup (f := fun r => Z.tier r s B w) (Finset.mem_univ r))

variable [BackLocal]

theorem bar_crown {p : Nat.Primes} {d} (hd : 0 ≤ d) {B w}
    (dir : Direct ((W.place p).bred d (D.S B w)) (fun r => D.bar p d B w (Z.sector r B w)))
    (s) :
    D.bar p d B w (Z.crown s B w) = Finset.univ.sup (fun r => D.bar p d B w (Z.tier r s B w)) := by
  symm
  refine ((W.place p).strict_bred hd _).eq_of_eq ((W.place p).bar_le ..)
    (Finset.sup_le fun r _ => le_bar z h hd ..) ?_
  have sub (r) : D.bar p d B w (Z.tier r s B w) ≤ D.bar p d B w (Z.sector r B w) :=
    (W.extended p).bar_mono hd (reg z r (-Z.M) B w).toBHost (in_sector z r s B w)
  rw [(dir.indep_sub sub).charge_sup]
  unfold Drum.bar
  rw [(W.extended p).bmass_bar hd (crown_host z h s B w), len_crown z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => (W.extended p).bmass_bar hd (reg z ..).toBHost

theorem crown_song : D.Song Z.crown := by
  refine song_of (crown_ladder z) fun s =>
    ⟨(crown_stitched z h s).canon h, (crown_leeward z h s).low, ?_⟩
  filter_upwards [z.here, z.crossing] with p here cr d A B down w
  rw [bar_crown z h down.nonneg (here down.mem _ down.nonneg A w), Arr.map_finset_sup]
  exact Finset.sup_le fun r _ => (cr down w r s).trans (Finset.sup_le fun r' _ =>
    le_bar z h down.nonneg s B w r')

end Wind
end OAI.NumberTheory.BSD.RADCOM.C14.Ridge
