module

public import OAI.NumberTheory.Beal.SpectralBound.Evaluation
public import OAI.NumberTheory.Beal.SpectralBound.CostBounds
import OAI.NumberTheory.Beal.Cone.Geometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval
open Real

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} [NeZero m] {H : ℝ}

/-- Probe on reduced coordinate tuples, on the middle sector. -/
abbrev Middle (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  Probe L.series S.P.angle.mid (fun _ => Coord s.m → ModO K m)

def peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Read L.series (fun _ => S.P.env) :=
  (Q.focus S.P.angle.all 0).read (fun _ x => residue m (f x))

theorem sees_peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek Q f) x ↔
      W.Assigns (fun _ => S.P.env) x ∧
      W.Has (Q.focus S.P.angle.all 0) (fun n w => residue m (f (x n w))) :=
  World.sees_read (.of_forall fun _ => S.P.typed _)

theorem sees_peek_tap (hx : W.Assigns (fun _ => S.P.env) x)
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek (Probe.tap (up H) : Middle L m) f) x ↔
      Tapped W S.P.angle.cut H m (fun n w => f (x n w)) := by
  rw [sees_peek, and_iff_right hx]
  exact (tapped_iff (c := S.P.angle.cut) (hx.typed (.of_forall fun _ => S.P.typed f))
    (hx.zero.map (fun _ => f))).symm

def allowance (S : State s q A) (m : ℕ) (d H : ℝ) :=
  ∑ _ : Coord s.m,
    S.P.angle.ω * ((H - d) * (Module.finrank ℚ K * log m))

omit [Fintype A] in
/-- Coordinate-tuple version of the reserve cost computation
(cf. `OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound`). -/
private theorem cap_allowance (d H : ℝ) :
    (Probe.tap (up H) : Middle L m).cap (up d) = Asymptotic.const L.U (allowance S m d H) := by
  rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Sector.dot_up, Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
    allowance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring

private theorem peek_upgrade (Q : Middle L m)
    (hle : Q ≤ Probe.tap (up H)) {d gain : ℝ}
    (hc : Asymptotic.const L.U gain ≤ Q.cap (up d))
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Afford (peek (Probe.tap (up H) : Middle L m) f) (peek Q f) (allowance S m d H - gain) := by
  unfold Afford peek
  refine (Probe.read_ub (.of_forall fun _ => S.P.typed _) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ S.P.angle.mid_le, Probe.defect_of_ge hle,
    map_sub, ← cap_allowance]
  unfold Probe.cap at *
  exact le_sub_comm.mp (by rwa [sub_sub_sub_cancel_left])

abbrev Doors (z : Scene s) (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  ∀ j : A × Fin q, L.FlagOverlap S.κ_pos s S.P.angle.cut (S.d j.1) z.t z.U (z.loss v) m

variable (P : Doors z L m)

/-- Archive plus overlap probes on Z. -/
def reserveReading : Read L.series (fun _ => S.P.env) :=
  S.archive.read L ⊔ Finset.univ.sup fun j => peek (P j).probe (S.Z j)

private theorem archive_le_reserveReading : S.archive.read L ≤ reserveReading P := le_sup_left

private theorem up_X (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.X j)) (reserveReading P)
      (allowance S m (S.d j.1) H) := by
  let d := S.d j.1
  have hle : d ≤ H := (le_add_of_nonneg_right z.U_pos.le).trans (hr.ceil _)
  rw [← sub_zero (allowance ..)]
  refine (peek_upgrade (Probe.tap (up d))
    (Probe.tap_mono (by simp [hle])) (by simp [Probe.cap, d]) _).mono le_rfl ?_
  refine le_trans ?_ (archive_le_reserveReading P)
  exact Read.le_iff.mpr fun W x hx => (sees_peek_tap hx.assigns (S.X j)).mpr
    ((sees_archive.mp hx).2.1 j).dvd

private theorem up_Z (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.Z j)) (reserveReading P)
      (allowance S m (S.d j.1) H - S.P.angle.ω * z.gain v) := by
  have hle := (P j).ceil.trans (Probe.tap_mono (b := up H)
    (fun _ _ => by simpa using hr.ceil j.1))
  refine (peek_upgrade (P j).probe hle ?_ (S.Z j)).mono le_rfl
    (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))
  simpa only [Angle.cut_J, Angle.mass_mid] using! (P j).le_cap

private theorem afford_sup {R T B : Read L.series (fun _ => S.P.env)} {c d : ℝ}
    (h : Afford R B c) (k : Afford T B d) : Afford (R ⊔ T) B (c+d) := by
  unfold Afford at *
  simpa using h.sup k

theorem upgrade [Nonempty A] (hr : Ready z S m H) :
    Afford ((S.archivePlus m H).read L) (reserveReading P)
      (S.denom * (S.resCost .idle m H - z.gain v)) := by
  rw [mul_sub, ← S.sum_j_const (z.gain v), S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  let both (j : A × Fin q) :=
    peek (Probe.tap (up H) : Middle L m) (S.X j) ⊔
    peek (Probe.tap (up H) : Middle L m) (S.Z j)
  have hrsv : (S.reserve .idle m H).read L ≤ Finset.univ.sup both := by
    refine Read.le_iff.mpr fun W x hx => (sees_idle_reserve hx.assigns).mpr fun j => ?_
    obtain ⟨a,b⟩ := World.sees_sup.mp ((World.sees_finset_sup.mp hx).2 j (Finset.mem_univ j))
    exact ⟨(sees_peek_tap hx.assigns _).mp a, (sees_peek_tap hx.assigns _).mp b⟩
  rw [State.archivePlus, add_comm, Test.read_add]
  refine (Afford.sum ?_).attach.mono (sup_le_sup hrsv (archive_le_reserveReading P)) le_rfl
  intro j
  rw [Fintype.sum_sum_type, add_sub_assoc]
  simp only [Act.idle, add_zero]
  exact afford_sup (up_X P hr j) (up_Z P hr j)

theorem reserveReading_unswap
    (hr : Ready z S m H)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (reserveReading P) y := by
  refine World.sees_sup.mpr ⟨archive_unswap hy h₂ (archive_of_mix h₁),
    World.sees_finset_sup.mpr ⟨hy, fun j _ => (sees_peek _ _).mpr ⟨hy,?_⟩⟩⟩
  obtain ⟨-,hn,hf,hz⟩ := sees_mix.mp h₁
  refine (hf j).flagOverlap (P j) (hz j) ?_
  exact feeds_scaled (r := 1) (by simpa using hn) j (by rw [one_mul]; exact hr.top _)

end Eval
end OAI.NumberTheory.Beal.SpectralBound
