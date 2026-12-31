module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Climate
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Chirp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# A projection target at each p-power level

This is a small abstraction of a unary patch. We use a probe at
each level. Nothing here requires tower compatibility of probe maps!
Their fee can grow with level. We will apply *other* maps (restoration
or cutoff increase) to obtain kernel estimates using tower compatibility.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime] {R : Type} [Ring R]

structure Hall (p : ℕ) [Fact p.Prime] (X : Warp R (Paint K)) (x : ℕ) where
  Y : Warp R (Paint K)
  rent : ℕ → ℝ
  probe (m : ℕ) : (X.F m).Probe (Y.F m) (timer p (tack K x)) (rent m)

variable {X : Warp R (Paint K)} {x : ℕ}

namespace Hall

variable (h : Hall p X x)

abbrev fee (m : ℕ) := timer p (tack K x) (h.rent m)
abbrev peek (m : ℕ) (k) := (h.probe m).peekAt k
abbrev veil (m : ℕ) (k) := (h.probe m).veilAt k

def look (m : ℕ) (k) := (h.peek m k).whisper hush
def hid (m : ℕ) (k) := (h.veil m k).whisper hush

structure Lit : Prop where
  good (m) : (h.probe m).OK
  rent : ∃ c : ℝ, ∀ m, h.rent m ≤ c * (m + 1)
  climate : ∀ U, x ∈ U → Climate p h.Y U

theorem fee_snd (m : ℕ) : (h.fee m).2 = 0 := rfl


@[simp] theorem look_cut (m) {k l} (i : k ⊆ l) :
    (h.look m k).cut i = h.look m l := by
  unfold look peek Probe.peekAt
  rw [← Ghost.whisper_cut, Op.cut_cut]

@[simp] theorem hid_cut (m) {k l} (i : k ⊆ l) :
    (h.hid m k).cut i = h.hid m l := by
  unfold hid veil Probe.veilAt
  rw [← Ghost.whisper_cut, Op.cut_cut]

namespace Lit

variable {h} (hh : h.Lit)
include hh

theorem hid_look (m k) :
    (h.hid m k).comp (h.look m k) = Ghost.id hush _ k := by
  unfold hid veil look peek
  rw [← Ghost.whisper_comp, (hh.good m).vp]
  exact Ghost.whisper_pay _ (.hush (add_nonneg (hh.good m).nn (hh.good m).nn)
    (by change (0 : Paint K).2 = (h.fee m + h.fee m).2; simp [fee_snd]))

theorem look_hid (m k) :
    (h.look m k).comp (h.hid m k) = Ghost.id hush _ k := by
  unfold look peek hid veil
  rw [← Ghost.whisper_comp, (hh.good m).pv]
  exact Ghost.whisper_pay _ (.hush (add_nonneg (hh.good m).nn (hh.good m).nn)
    (by change (0 : Paint K).2 = (h.fee m + h.fee m).2; simp [fee_snd]))

theorem through {m k} {F : Fabric R (Paint K)} {a b : Ghost hush F (h.Y.F m) k}
    (e : (h.look m k).comp a = (h.look m k).comp b) : a = b := by
  simpa only [← Ghost.assoc, hh.hid_look, Ghost.id_comp] using
    congrArg (fun z => (h.hid m k).comp z) e

end Lit
end Hall


theorem timer_pos : 0 < Real.log p := (tuner p).pos

theorem timer_room {f : ℕ → ℝ} (h : ∃ c : ℝ, ∀ m, f m ≤ c * (m + 1)) :
    ∀ᶠ (n : ℕ) in uf.f, f (height p n) * Real.log p ≤ (n:ℝ)^4 := by
  obtain ⟨c,h⟩ := h
  have t : Tendsto (fun n : ℕ => (n:ℝ)) uf.f atTop :=
    tendsto_natCast_atTop_atTop.mono_left uf_le
  filter_upwards [t.eventually (eventually_ge_atTop c),
    t.eventually (eventually_ge_atTop 2),
    t.eventually (eventually_ge_atTop (Real.log p))] with n hn hn' hl
  have pp : p.Prime := Fact.out
  have lg : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast pp.two_le)
  have ht : height p n ≤ n+1 := by
    rw [height, Nat.ceil_le, div_le_iff₀ timer_pos, unit_eq]
    push_cast
    gcongr
  have h₂ : (height p n : ℝ)+1 ≤ (n:ℝ)^2 := le_trans (b := (n:ℝ)+1+1)
    (add_le_add_left (by exact_mod_cast ht) _) (by nlinarith)
  calc
    _ ≤ (n:ℝ)*((height p n : ℝ)+1) * Real.log p := by
        apply mul_le_mul_of_nonneg_right _ timer_pos.le
        exact (h _).trans (by gcongr)
    _ ≤ (n:ℝ)*((n:ℝ)^2) * n := by have := timer_pos (p := p); gcongr
    _ = _ := by ring


theorem Hall.Lit.paid {h : Hall p X x} (hh : h.Lit)
    {S : Finset (Place ℚ)} (hp : (rat p).toPlace ∈ S) (d e : ℝ) :
    ∀ᶠ n in uf.f, slip S x n + h.fee (height p n) ≤ slipway S x d e := by
  filter_upwards [slip_toll_eventually (K := K) S x d e, timer_room (p := p) hh.rent] with n a b
  refine le_trans (add_le_add_right ?_ _) a
  apply tack_mono
  change (tuner p).arrow _ ≤ _
  rw [(tuner p).eq_arrow]
  unfold dye
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun v => (n:ℝ)^4 • Pin.base v)
    (fun v _ => smul_nonneg (by positivity) (Pin.base_nonneg _)) hp)
  exact smul_le_smul_of_nonneg_right b (Pin.base_nonneg _)

theorem erased_nonempty {S : Finset (Place ℚ)} (hp : (rat p).toPlace ∈ S) :
    (S.erase archPin).Nonempty :=
  ⟨_, Finset.mem_erase.mpr ⟨by simp [archPin, FinPlace.toPlace],hp⟩⟩


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
