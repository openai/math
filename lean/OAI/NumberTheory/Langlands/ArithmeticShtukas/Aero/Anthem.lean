module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Escrow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Award
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Afterglow

/-!
# Scheduling the award across appointments

Moving-charge endpoint used on the Lite side of detection.
The sensor roster is chosen before the moving pole and the
appointment; only the actual sensor arrows may depend on the station.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Telemetry Supply Emission Filter

universe u

/-- Rig on the seed: its speakers and sensors. -/
structure Rig (C : TriCat.{0}) (P : Type) where
  seed : C.ac
  voice : Type u
  sp : voice → Mor seed seed
  box : P → C.ac
  rx : ∀ i, Mor seed (box i)

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {s : Street g K L} {q p : Pole g K} {b : Spark g}

abbrev Flash (q : Pole g K) :=
  Afterglow g (.last g.N_pos) q.d MainIdx

structure Listens (r : Flash q) (a : Pilot q p) (b : Spark g)
    (n : ℕ) : Prop where
  good : r.Good mainU b
  late : r.Late mainU n
  land : r.land = .absolute a.host
  pal : r.pal b = a.both b

omit [Serre.Available] in
/-- High-frequency match of flash and pilot. -/
lemma Tour.Good.listens {I} {w : Tour q p I} {U : UFrame I}
    (g : w.Good U b) (n : ℕ) :
    ∀ᶠ i in U.f, Listens (w.flash i MainIdx) (w.pilot i) b n :=
  (g.ok.flash g.fits mainU n).mono fun _ h => ⟨h.1,h.2,rfl,rfl⟩

/-- Station-wise rig assignments. -/
structure Band (D : Depot L) (R : RGov g K L) (q : Pole g K) (b : Spark g) where
  pose : Type
  valid : pose → Prop
  rig : Flash q → ∀ i : R.Pad mainU, Rig.{u} (R.hub D b.face i).C.triCat pose

variable {D : Depot L} {R : RGov g K L}

abbrev Band.Wins (m : Band D R q b) (h : ℚ) (n : ℕ) {I : Type} [Finite I]
    (k : I → m.pose) (r : Flash q) (i : R.Pad mainU) :=
  Award (m.rig r i).sp (fun j => (m.rig r i).rx (k j))
    ((R.hub D b.face i).P.price (fare b.face h n))

/-- Fixed-height endpoint. -/
def AwardsAt (m : Band s.D s.R q b) (e : Estate s) (c : Multiplier)
    (h : ℚ) (n : ℕ) : Prop :=
  ∀ N δ : ℝ, 0 < N → 0 < δ →
    ∃ (I : Type) (_ : Finite I) (k : I → m.pose),
    (∀ j, m.valid (k j)) ∧
      ∃ t : ℝ, 0 < t ∧
      ∃ (J : Type) (U : UFrame J), U.CI ∧
        ∀ p : Pole g K, q.d.p ≠ p.d.p →
          ∃ w : Tour q p J, w.Good U b ∧
            ∀ᶠ j in U.f,
              ∀ i, (w.pilot j).Pad b s.R i → (w.pilot j).Paid b e c h n i N →
                m.Wins h n k (w.flash j MainIdx) i ((w.pilot j).due b e c i) t (δ * t)

/-- Detection award endpoint. -/
def Awards (m : Band s.D s.R q b) (e : Estate s) (c : Multiplier) : Prop :=
  ∃ h : ℚ, 0 < h ∧ ∀ᶠ n in atTop, AwardsAt m e c h n

/-- Station-wise licence: supplied when funded at the wider wage. -/
def Licence (m : Band D R q b) (y x : Wage D R)
    (d : Dial) (h : ℚ) (n : ℕ) : Prop :=
  ∀ M δ : ℝ, 0 < M → 0 < δ →
    ∃ (I : Type) (_ : Finite I) (k : I → m.pose),
    (∀ j, m.valid (k j)) ∧
      ∃ (t : ℝ), 0 < t ∧ ∃ deadline,
        ∀ (p : Pole g K) (a : Pilot q p) (r : Flash q),
          Listens r a b deadline →
          ∀ i, a.Pad b R i →
            ∀ χ, Wage.Mandate y x b d h n M a i χ →
              m.Wins h n k r i χ t (δ * t)

theorem awards {m : Band s.D s.R q b} {e : Estate s} {y x : Wage s.D s.R}
    {d : Dial} {h : ℚ} (short : b.Short) (hh : 0 < h)
    (esc : Escrow e y x)
    (test : Test (y.dues h) (x.dues h) b d)
    (lic : ∀ᶠ n in atTop, Licence m y x d h n) :
    Awards m e x.c := by
  refine ⟨h,hh,?_⟩
  filter_upwards [lic, eventually_gt_atTop 0] with n l hn
  intro N δ hp hd
  obtain ⟨M,hm,J,U,ci,u⟩ := esc short hh test q N hp
  obtain ⟨I,fin,k,va,t,ht,D,win⟩ := l M (δ/2) hm (half_pos hd)
  refine ⟨I,fin,k,va,t/2,half_pos ht,J,U,ci,fun p ne => ?_⟩
  obtain ⟨w,g,u⟩ := u p ne
  refine ⟨w,g,?_⟩
  filter_upwards [u, g.listens D] with j bnf listens
  exact fun i pad pays => Award.resize (Pilot.gain_pos _).le bnf.gain
    (win p _ _ listens i pad _ (bnf.claim n hn pad pays))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
