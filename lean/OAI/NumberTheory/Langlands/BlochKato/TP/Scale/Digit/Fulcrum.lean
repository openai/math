module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Rungs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Send
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Test.Principle

/-!
# Digit for reductions of towers
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit

open Amp Filter

variable {E : Point} (Z : Zoom E) (I : ℕ → Type)
  (T : ℕ → BellTower E) (A : ∀ n, ProLattice E (T n).Full)
  (low : ∀ n m [NeZero m], ℝ → Set ((T n).V m)) {C : ℕ}

local notation "F" => fun n => I n → BellTower.Full (T n)
local notation "V" => fun n => I n → BellTower.V (T n) (mg n)
local notation "ρ" =>
  fun n => LinearMap.piMap fun _ : I n => BellTower.proj (T n) (mg n)

private lemma projection_low
    (ok : ∀ᶠ n in uf.f, (T n).Rungs (A n) (low n))
    {r : HR} {v : Z.Obj V} :
    Z.Low (fun n s => { v : V n | ∀ i, v i ∈ low n (mg n) s }) r v ↔
      ∃ p : Z.Obj F, Z.lin ρ p = v ∧
        Z.Low (fun n s => { v : F n | ∀ i, v i ∈ (A n).ball s }) r p := by
  suffices img : ∀ s : ℕ → ℝ, (∀ᶠ n in uf.f, 1 ≤ s n) →
      Z.set (fun n => { v : V n | ∀ i, v i ∈ low n (mg n) (s n) }) =
        (Z.lin ρ) '' Z.set (fun n => { v : F n | ∀ i, v i ∈ (A n).ball (s n) }) by
    constructor
    · rintro ⟨s, c, hs, hc, hc', hle, hv⟩
      rw [img s hs] at hv
      obtain ⟨p, hp, e⟩ := hv
      exact ⟨p, e, s, c, hs, hc, hc', hle, hp⟩
    · rintro ⟨p, rfl, s, c, hs, hc, hc', hle, hp⟩
      exact ⟨s, c, hs, hc, hc', hle, by rw [img s hs]; exact ⟨_, hp, rfl⟩⟩
  intro s hs
  have stable : ∀ᶠ n in uf.f, E.Stable { v : F n | ∀ i, v i ∈ (A n).ball (s n) } :=
    hs.mono fun n hn m _ hp i => (A n).stable hn m (hp i)
  refine Eq.trans (Z.set_congr ?_) (Z.set_image (Point.Transfer.linearStable ρ) stable)
  filter_upwards [ok, hs] with n h hn
  rw [← h.image _ hn]
  ext v
  constructor
  · intro hv
    change ∀ i, ∃ x ∈ (A n).ball (s n), _ at hv
    choose p hp e using hv
    exact ⟨p, hp, funext e⟩
  · rintro ⟨p, hp, rfl⟩ i
    exact ⟨_, hp i, rfl⟩

private lemma spacing (C : ℕ) {s : ℕ → ℝ} {d : HZ} (hd : Den d) {c : HR} (hc : QP c)
    (hs : uf.cls s ≤ c * (d.intReal * topCut)) :
    ∀ᶠ n in uf.f, (C : ℝ) * s n < mg n := by
  have bd : uf.std (C : ℝ) * uf.cls s < M.intReal := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by ultra; simp)
    _ = d.intReal * (uf.std (C : ℝ) * c * topCut) := by ring
    _ < d.intReal * Q.intReal := mul_lt_mul_of_pos_left
      ((Q_space ((qp_std _).mul hc)).lt (zero_le_one.trans den_Q.one_le))
      (zero_lt_one.trans_le hd.one_le)
    _ ≤ M.intReal := by
      rw [← intReal_mul]
      generalize hu : d * Q = u
      have huv : u ∣ M := hu ▸ (hd.mul den_Q).dvd_M
      rw [← u.cls_rep, cls_dvd] at huv
      unfold M
      ultra
      refine huv.mono fun n h => ?_
      exact_mod_cast Int.le_of_dvd (Int.natCast_pos.mpr (mg_pos n)) h
  unfold M at bd
  ultra at bd
  simpa using bd

private lemma detect
    (ok : ∀ᶠ n in uf.f, (T n).Rungs (A n) (low n) ∧ (A n).C ≤ C)
    {d : HZ} (hd : Den d) {p : Z.Obj F} (hp : Z.lin ρ p = 0)
    (hl : Z.Low (fun n s => { v : F n | ∀ i, v i ∈ (A n).ball s })
      (d.intReal * topCut) p) : p = 0 := by
  obtain ⟨s, c, hs, -, hc, hle, hl⟩ := hl
  rw [Z.mem_set] at hl
  apply Z.ext
  have hp' := Z.rep_lin ρ p
  rw [hp] at hp'
  filter_upwards [Z.eventually ok, Z.eventually hs, Z.eventually (spacing C hd hc hle),
    hl, hp', Z.rep_zero (X := V), Z.rep_zero (X := F)] with ω h h1 hs low' e e0 e0'
  rw [e0] at e
  rw [e0']
  funext i
  have he : (T _).proj _ (Z.rep p ω i) = 0 := congrFun e.symm i
  obtain ⟨y, hy⟩ := (h.1.ker _ _).mp he
  have hz : y = 0 := (A _).detect h1
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast h.2)
      (zero_le_one.trans h1)) hs)
    (hy ▸ low' i)
  simp [hy, hz]

variable {X Y : Type} [AddCommGroup X] [Module Z.target.R X]
  [AddCommGroup Y] [Module Z.target.R Y]

theorem onPitch_rungs {B : Ball Z.target.R (Z.Obj V)}
    (W : Window B X) (ice : HR → Submodule Z.target.R Y)
    (lat : Z.Obj F →ₗ[Z.target.R] Y) (hz : HZ →+* Module.End Z.target.R Y)
    (ok : ∀ᶠ n in uf.f, (T n).Rungs (A n) (low n) ∧ (A n).C ≤ C)
    (bhz : B.hz = Z.hz _)
    (mem : ∀ {r}, 1 ≤ r → ∀ v, v ∈ B.b r ↔
      Z.Smudge (fun n s => { v : V n | ∀ i, v i ∈ low n (mg n) s }) r v)
    (mono : Monotone ice)
    (scale : ∀ {d}, Den d → ∀ r, Set.BijOn (hz d) (ice r) (ice (d.intReal * r)))
    (comm : ∀ d p, lat (Z.hz _ d p) = hz d (lat p))
    (round : ∀ y : Y, ∃ p, lat p - y ∈ ice 1)
    (lat_mem : ∀ {r}, 1 ≤ r → ∀ p, lat p ∈ ice r ↔
      Z.Low (fun n s => { v : F n | ∀ i, v i ∈ (A n).ball s }) r p) :
    OnPitch W ice lat (Z.lin ρ) hz := by
  have bij : Set.BijOn (hz drone) (ice room) (ice topCut) := by
    have := scale den_drone room
    rwa [show drone.intReal * room = topCut from pitch_mul_room] at this
  refine ⟨Test.valid ?_ W, bij, ?_⟩
  · have o := ok.mono fun _ h => h.1
    refine
      { mono := fun _ h => mono h
        scale := fun {_} hd {_} _ => scale hd _
        stable := ?_
        round := round
        low := ?_
        lift := ?_
        detect := ?_ }
    · intro d p
      exact ⟨_, comm _ _, bhz.symm ▸ Z.lin_hz _ d p⟩
    · intro r hr p hp
      exact (mem hr _).mpr (Gauge.smudge_of_low
        ((projection_low Z I T A low o).mpr ⟨_, rfl, (lat_mem hr _).mp hp⟩))
    · intro r hr v hv
      obtain ⟨d, hd, hv⟩ := (mem hr v).mp hv
      obtain ⟨p, e, hp⟩ := (projection_low Z I T A low o).mp hv
      exact ⟨d, hd, p, bhz.symm ▸ e, (lat_mem (hd.raise hr) p).mpr hp⟩
    · intro d hd p e hp
      rw [detect Z I T A low ok hd e ((lat_mem (hd.raise topCut_ge) p).mp hp), map_zero]
      exact (ice _).zero_mem
  · intro y hy
    have inv := scale den_drone pitch⁻¹
    rw [show drone.intReal * pitch⁻¹ = 1 from mul_inv_cancel₀ pitch_pos.ne'] at inv
    refine ⟨fun hz => ?_, fun h => inv.mapsTo h⟩
    obtain ⟨z, hz, e⟩ := inv.surjOn hz
    have h : pitch⁻¹ ≤ room := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right topCut_ge pitch_pos.le
    exact bij.injOn (mono h hz) hy e ▸ hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit
