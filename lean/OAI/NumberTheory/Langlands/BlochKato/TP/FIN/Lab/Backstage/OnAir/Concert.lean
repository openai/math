module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Backstage.OnAir.Kernels

/-!
# Construct the vertex approximants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [Ring R] {K : Kit p ι} {J : Finset ℕ} (G : Pilot R K J)

namespace Backstage.OnAir

variable {G} {B : Backstage G} {d : Panel p} {W : K.Wing}
variable (h : B.OnAir d W)

structure Program (B : Backstage G) (d : Panel p) (W : K.Wing) where
  m : ℕ
  P : d.Split W m
  deep (x) : ran (B.normal x (d.fast ^ m)) ≤ ran (B.lift x)

include h in
lemma concert : Nonempty (Program B d W) := by
  have deep (x) : ∀ᶠ m in atTop, ran (B.normal x (d.fast ^ m)) ≤ ran (B.lift x) := by
    obtain ⟨k,e⟩ := (h.lift x).deep
    filter_upwards [eventually_ge_atTop k] with m le
    exact (ran_le _ (dvd_trans (pow_dvd_pow _ le)
      (pow_dvd_pow_of_dvd d.fast_lo m))).trans e
  obtain ⟨m,hm⟩ := (eventually_all.mpr deep).exists
  exact ⟨m,(d.split h.sound m).some,hm⟩

def program := h.concert.some

abbrev spin (x) : G.T →ₗ[R] (K.Wide → G.U x) :=
  ((h.normal x).mvLinear h.program.P.S) ∘ₗ (across (G.ins x))

def u (x) (t : G.T) (n : ℕ) : G.X x :=
  (h.program.P.lift (B.normal x) (across (G.ins x) t) h.sound (h.program.deep x) n).choose

lemma turn (x) (t : G.T) (n : ℕ) :
    h.program.P.Turn (B.normal x) (across (G.ins x) t) n (col (B.lift x) (h.u x t n)) :=
  (h.program.P.lift _ _ h.sound (h.program.deep x) n).choose_spec

lemma proj (x t i) : h.spin x t (.inr i) = G.ins x (t i) :=
  h.program.P.spin_proj _ _ _

lemma deep (x t n) : h.u x t (n+1) - h.u x t n ∈ LinearMap.range (G.z d x ^ n) :=
  (h.fire x).pow_range d n (Panel.Split.turn_deep h.sound
    (h.lift x).sync (h.lift x).inj (h.program.deep x) (h.turn x t n) (h.turn x t _))

lemma growth (x t) (k : ℤ) :
    ∀ᶠ n : ℕ in atTop, h.u x t (n+1) - h.u x t n ∈ (G.g x).ball (k - n) := by
  obtain ⟨b,hb⟩ := (Gauge.pi (fun _ => B.cube x)).cover (across (G.ins x) t)
  obtain ⟨C,bound⟩ := h.program.P.turn_growth h.sound (B.cube x).unit.toAddSubgroup
    (h.stableU x) b (fun i => hb i trivial) _ (h.turn x t)
  filter_upwards [eventually_ge_atTop (4*(k.toNat+C))] with n hn
  apply (Gauge.pi_ball ..).mpr
  intro i
  apply (G.gauge x).ball_mono (by omega : k-n ≤ -(↑(C+3*n/4 : ℕ):ℤ))
  rw [Gauge.mem_ball,neg_neg,Gauge.scale_nat]
  apply h.reflect
  rw [map_nsmul,Pi.sub_apply,map_sub]
  exact bound n i

end Backstage.OnAir

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
