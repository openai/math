module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Upgrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Series

/-!
Semisimplicity consequence of the Tile formula. Use it as an
intertwiner from symbols to q-series, at fixed level and with edge
values detected. By the Upgrade theorem and the split-to-cusp
hypothesis these witness genuine cusp forms on Γ₀; now use Petersson
semisimplicity.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Tile

open Filter Auto

section
variable {K : Level} {X : Raw ℂ}

private def bad (K : Level) : Set Nat.Primes := {q | K q ≠ ⊤}
private theorem bad_fin (K : Level) : (bad K).Finite := K.full

private def spec (K : Level) : Spec where
  S := insert dyad (bad_fin K).toFinset
  U := ∅
  two := Finset.mem_insert_self ..
  disjoint := by simp

private theorem full {q} (h : q ∉ (spec K).S) : K q = ⊤ := by
  simp [spec,bad] at h
  exact h.2

private structure Good (K : Level) (X : Raw ℂ) : Prop where
  central : Central X
  fixed : Fixed K X

private theorem Good.tuned (h : Good K X) : Tuned (spec K) X :=
  ⟨h.central, by simp [spec], fun q u _ => h.fixed.fixedAt (full u)⟩

private theorem Good.hecke {q} (h : Good K X) (hq : q ∉ (spec K).S) :
    Good K (hecke q X) :=
  ⟨(localOp_hecke _).central h.central, h.fixed.hecke (full hq)⟩

private def level (K : Level) := 2*stride (spec K) K^2
private theorem level_ne (K : Level) : level K ≠ 0 := by
  unfold level; exact mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne _))

variable {f g : ℍ → ℂ} {k : Khat} {Y : Raw ℂ}

private def Match (K : Level) (k : Khat) (X : Raw ℂ) (f : ℍ → ℂ) :=
  QSeries 1 f (stripe (spec K) X k)

private theorem Match.sub (h : Match K k X f) (t : Match K k Y g) :
    Match K k (X-Y) (f-g) := by
  rw [Match, stripe_sub]; exact QSeries.sub h t

private theorem Match.smul (h : Match K k X f) (c : ℂ) :
    Match K k (c • X) (c • f) := by
  rw [Match,stripe_smul]; exact QSeries.smul h c

private theorem Match.hecke {q} (m : Match K k X f) (h : Good K X)
    (hq : q ∉ (spec K).S) : Match K k (hecke q X) (Hecke.T q f) := by
  unfold Match at *
  convert m.heckeT q using 1
  funext n
  have t := (laws h.tuned k).hecke q hq n
  have : q ∉ (spec K).U := by simp [spec]
  rw [operator,_root_.ite_eq_right this] at t
  by_cases hd : q.val ∣ n <;> simp [t,this,hd]

private theorem Match.ext (m : Match K k X f) (m' : Match K k X g) : f = g :=
  QSeries.ext m m'

private theorem match_form (k : Khat) (h : Good K X) :
    ∃ f, Match K k X f ∧ IsForm (Gamma (level K)) 2 f := by
  obtain ⟨f,-,hf,t⟩ := series two_stride (paint_piece h.tuned h.fixed k)
  exact ⟨_,hf,t rfl⟩

private theorem eventually_out (K : Level) : ∀ᶠ q in cofinite, q ∉ (spec K).S := by
  change (((spec K).S : Set Nat.Primes)ᶜ)ᶜ.Finite
  simp

private theorem match_upgrade (k : Khat) (h : Good K X) :
    ∃ f, Match K k X f ∧ IsForm (Gamma0 (level K)) 2 f := by
  have : NeZero (level K) := ⟨level_ne K⟩
  obtain ⟨f,m,hf⟩ := match_form k h
  refine ⟨_,m,Hecke.upgrade hf (QSeries.period m one_ne_zero) ?_⟩
  filter_upwards [eventually_out K] with q hq
  obtain ⟨g,m',hg⟩ := match_form k (h.hecke hq)
  rw [(m.hecke h hq).ext m']
  exact hg.invariant

private def Split (K : Level) (x : Raw ℂ) :=
  ∀ N : ℕ, N ≠ 0 → ∃ᶠ r : Nat.Primes in cofinite,
    (r : ℕ) ≡ 1 [MOD N] ∧
    ∃ y : Raw ℂ, Central y ∧ Fixed K y ∧ hecke r y - ((r : ℕ)+1) • y = x

private theorem match_cusp (k : Khat) (sp : Split K X) :
    ∃ f, Match K k X f ∧ IsCuspForm (Gamma0 (level K)) 2 f := by
  have : NeZero (level K) := ⟨level_ne K⟩
  obtain ⟨r,⟨e,Y,hc,hf,rfl⟩,hr⟩ := ((sp _ (level_ne K)).and_eventually (eventually_out K)).exists
  have hY : Good K Y := ⟨hc,hf⟩
  obtain ⟨g,m,hg⟩ := match_upgrade k hY
  have e' : ((r.val+1 : ℕ) • Y) = ((r.val : ℂ)+1) • Y := by
    rw [← Nat.cast_add_one,Nat.cast_smul_eq_nsmul]
  rw [e']
  exact ⟨_, (m.hecke hY hr).sub (m.smul _),
    Hecke.split_cusp hg (by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr e)⟩

private theorem match_detect (h : Good K X) (m : ∀ k, Match K k X 0) : X = 0 := by
  apply Raw.edge_ext
  intro k
  have t := (laws h.tuned k).one.symm.trans
    (congrFun (QSeries.unique (m k) QSeries.zero zero_lt_one) 1)
  simpa [eval] using t

end

public theorem semisimple (K : Level) :
    ∀ᶠ q in cofinite, ∀ x : Raw ℂ, Central x → Fixed K x →
      (∀ N : ℕ, N ≠ 0 → ∃ᶠ r : Nat.Primes in cofinite,
        (r : ℕ) ≡ 1 [MOD N] ∧
        ∃ y : Raw ℂ, Central y ∧ Fixed K y ∧ hecke r y - ((r : ℕ)+1) • y = x) →
      ∀ a : ℂ, hecke q (hecke q x - a • x) = a • (hecke q x - a • x) →
        hecke q x = a • x := by
  have : NeZero (level K) := ⟨level_ne K⟩
  filter_upwards [eventually_out K, eventually_large_prime (level K)] with q hq hℓ
  intro x hc hx sp a e
  have cp : (level K).Coprime q.val :=
    (q.property.coprime_iff_not_dvd.mpr
      (fun d => hℓ.not_ge (Nat.le_of_dvd (NeZero.pos _) d))).symm
  have h : Good K x := ⟨hc,hx⟩
  have t := h.hecke hq
  have hd : Good K (hecke q x - a • x) :=
    ⟨t.central.sub (hc.smul a), t.fixed.sub (hx.smul a)⟩
  refine sub_eq_zero.mp (match_detect hd (fun k => ?_))
  obtain ⟨f,m,hf⟩ := match_cusp k sp
  have md := (m.hecke h hq).sub (m.smul a)
  have mt := md.hecke hd hq
  rw [e] at mt
  exact (sub_eq_zero.mpr (Hecke.semisimple cp hf (mt.ext (md.smul a)))) ▸ md

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
