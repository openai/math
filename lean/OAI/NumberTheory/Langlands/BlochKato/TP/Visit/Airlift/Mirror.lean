module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Copy

/-! Rounding data for valid cuts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Studio Filter

variable {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)

variable (D) in
abbrev Form (v) := T.copy (D.tower v).Full

variable {v w : ℕ →₀ Pole K}

variable (D) in
def send (m : ℕ) [NeZero m] (g : Form D T v) (σ) :=
  ((D.tower v).proj m (T.rep g σ)).val

def Within (r : ℝ) (z : B.Plot T v) : Prop :=
  z ∈ (B.cloud T v).ball r.toNNReal

def diff (p : ℕ) (z : B.Plot T v) (g : Form D T v) :=
  p • z - (B.bass v).lat T g

lemma diff_act (p : ℕ) (z : B.Plot T v) (g : Form D T v) (a : T.target.M) :
    diff B T p (a • z) (a • g) = a • diff B T p z g := by
  rw [diff, diff, act_map, smul_sub, smul_comm p]

variable {B T}

lemma within_iff {r : ℝ} (hr : 0 ≤ r) (z : B.Plot T v) :
    Within B T r z ↔ z ∈ (B.bass v).disk T r := by
  rw [← ProLattice.cloud_ball _ _ hr]
  rfl

namespace Within
variable {r : ℝ} {z : B.Plot T v}

lemma mono (hz : Within B T r z) {r'} (le : r ≤ r') : Within B T r' z :=
  (B.cloud T v).mono (Real.toNNReal_le_toNNReal le) hz

lemma act (hz : Within B T r z) (a : T.target.M) : Within B T r (a • z) :=
  (B.cloud T v).stable _ a hz

end Within


namespace Stair

variable (B T) in
def clip (f : Stair v w) : B.Plot T v →ₗ[T.target.R] B.Plot T w :=
  B.cut T v w f.shadow

variable (D T) in
open Classical in
def mirror (f : Stair v w) (g : Form D T v) : Form D T w :=
  if e : v = w then e ▸ g
  else T.extend (D.shear .elliptic v w f.shadow) g

lemma self (ok : B.Endorsed T) {f : Stair v v} (s : f.Sound D.b)
    (z : B.Plot T v) : f.clip B T z = z := by
  obtain ⟨_,_,_,q⟩ := s
  apply (ok.cut_iff q z z).mpr
  rw [ok.rise_refl q.high, sub_self]
  exact Submodule.zero_mem _

variable {f : Stair v w}

lemma clip_diff (ok : B.Endorsed T) (s : f.Sound D.b) (p z g) :
    f.clip B T (diff B T p z g) =
      diff B T p (f.clip B T z) (f.mirror D T g) := by
  by_cases e : v = w
  · subst w
    rw [self ok s, self ok s, mirror, dite_eq_left rfl]
  obtain ⟨_,_,_,q⟩ := s
  rw [mirror,dite_eq_right e,diff,diff,map_sub,map_nsmul]
  exact congrArg (_ - ·) (ok.cut_lat q g)


lemma sent_eq (f : Stair v w) (e : v = w) (m) [NeZero m] (g : Form D T v) (σ) :
    send D T m g σ = send D T m (f.mirror D T g) σ := by
  subst w
  rw [mirror,dite_eq_left rfl]

lemma sent (ok : B.Endorsed T) (s : f.Sound D.b) (m) [NeZero m] (g : Form D T v) :
    ∀ᶠ σ in T.env,
      send D T m g σ - send D T m (f.mirror D T g) σ ∈ D.X (Coef.pair m) f.shadow := by
  by_cases e : v = w
  · refine Eventually.of_forall fun σ => ?_
    rw [← sent_eq f e, sub_self]
    exact Submodule.zero_mem _
  obtain ⟨_,_,_,q⟩ := s
  rw [mirror,dite_eq_right e]
  filter_upwards [T.rep_extend (D.shear .elliptic v w f.shadow) g] with σ h
  rw [send, send, h]
  exact ok.proj_shear q m _


lemma level (ok : B.Endorsed T) (s : f.Sound D.b) (eq : v = w)
    (r : ℝ) (z : B.Plot T v) :
    Within B T r (f.clip B T z) ↔ Within B T r z := by
  subst w
  rw [self ok s]

lemma tame (ok : B.Endorsed T) (s : f.Sound D.b)
    {z} (hz : z ∈ (B.cloud T v).tame) :
    f.clip B T z ∈ (B.cloud T w).tame := by
  obtain ⟨_,_,_,q⟩ := s
  exact ok.cut_tame q hz

end Stair

variable (B)

lemma loud : 1 ≤ B.loudness := le_trans (by decide) B.strings.two_le

lemma adequate (v) : (B.bass v).C ≤ B.loudness := by
  have le : (B.bass v).C ≤ (B.bass v).C ^ 6 :=
    Nat.le_self_pow (by decide) _
  apply le.trans
  rw [B.bass_C]
  exact (Nat.le_add_right (B.C^6) ⌈B.strings.c⌉₊).trans (Nat.le_add_right _ _)


end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
