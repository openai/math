module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge.Razor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Shade

/-!
# The frame conditions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

variable {p : Primes} (T : Tint ℤ_[p]) (o : Gauge)

theorem rep_det_pos {g : Γ} (hg : g ∈ gSub) (h : κ p g = 1) :
    (1 - rep p T g).det = (1 - T.val g).norm := by
  rw [rep_at, h, map_one, one_smul, ← raw_det_pos T hg, raw_at]

theorem det_factor : (1 - rep p T o.σ).det = factor T o :=
  rep_det_pos T (σ_mem o) (by rw [κ]; exact congrArg Units.val (o.kills _))

variable {T o}

theorem Seed.ready (h : Seed p T) : Ready (arena p gConductor) (rep p T) where
  continuous := by
    simp only [show ⇑(rep p T) = _ from funext (rep_at p T),
      Algebra.algebraMap_self_apply]
    exact (κ_continuous p).smul (mat_cont h.continuous)
  quiet q hq g hg := by
    have ⟨ne,nd⟩ := not_or.mp (mem_arena.not.mp hq)
    have s := sound_iff.mpr nd
    have m := inertia_mem s hg
    have b := beta_inertia s (Ne.symm ne) hg
    rw [rep_at, κ_quiet p q (by simpa) g hg, map_one, one_smul,
      h.factors m (one_mem _) (by rw [b, beta_one]), T.one]
    exact same (fun z => by rw [mat_act, skew_pos m, one_mul, one_act])

theorem Seed.arch (h : Seed p T) : rep p T c = refE.cof.act p c := by
  rw [← blue_rep, rep_at]
  erw [rep_at]
  rw [h.real, (blue_seed p).real]

structure Light (T : Tint ℤ_[p]) (o : Gauge) : Prop where
  factor_ne : factor T o ≠ 0
  shaded : ∀ q : Primes, q.val ∣ gConductor → q ≠ p → Shaded (rep p T) q

theorem Light.frame (l : Light T o) (h : Seed p T) (x : ℤ_[p]) :
    Frame (arena p gConductor) (rep p T) (fun _ => 1) x where
  pos := by rw [refE.card_shape]; decide
  le := refE.card_shape.le
  mem := arena_self ..
  ready := h.ready
  bright q hq ne := (l.shaded q ((mem_arena.mp hq).resolve_left ne) ne).bright ne
  spread := o.razor _ _ refE.card_shape (by
    rw [det_factor]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr l.factor_ne) x

theorem Light.latch (l : Light T o) : Latch (rep p T) :=
  ⟨o.σ, congrArg Units.val (o.kills (cyc ℚ p)), by rw [det_factor]; exact l.factor_ne⟩

theorem vertical (u : IsUnit (factor T o)) (x : ℤ_[p]) :
    Vertical (rep p T) x :=
  o.razor _ _ refE.card_shape (by rw [det_factor]; exact (u.map _).ne_zero) x

theorem norm_one_sub_ne {u : (Gauss ℤ_[p])ˣ} (hn : gN u = 1) (hu : u ≠ 1) :
    (1 - u.val).norm ≠ 0 := by
  rw [← neg_sub u.val, QuadraticAlgebra.norm_neg]
  exact norm_sub_one_ne (congrArg Units.val hn) (fun h => hu (Units.ext h))

theorem blue_ne {g : Γ} (hg : g ∈ gSub) (hc : cyc ℚ p g = 1) (hb : beta p g ≠ 1) :
    (1 - (blue p).val g).norm ≠ 0 := by
  rw [blue_pos p hg]
  exact norm_one_sub_ne (by rw [map_inv, gN_beta p hg, hc, inv_one]) (by simpa)

theorem blue_light (hb : beta p o.σ ≠ 1) : Light (blue p) o where
  factor_ne := blue_ne (σ_mem o) (o.kills _) hb
  shaded q hq ne := by
    obtain ⟨g, hg, hm, hb⟩ := exists_ramified (by simpa [sound_iff]) ne.symm
    have hc : cyc ℚ p g = 1 := Units.ext (κ_quiet p q (by simpa) _ hg)
    exact ⟨g,hg,by rw [rep_det_pos _ hm (congrArg Units.val hc)]; exact blue_ne hm hc hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
