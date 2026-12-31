module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Dies
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Segment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ButtonsWind

/-!
# Playing annual slices across a trail

Assume the `Strikes` criterion. A single-mode slice is a pressed family
of steps on a fixed battery; along each trail, build enabling steps
by lifting each usable button in the press.

The lift is exact (even at every cabin position). Consequently rank of
the target pedestal can be checked syntactically from the new press,
not by transporting under an ultrafilter. No non-edge compatibility
is promised: we target slice syntax, so this suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac

open Filter Nickel Cube

namespace Nickel

private lemma count_eventually_pos {t : ℚ} (ht : 0 < t) :
    ∀ᶠ k in atTop, 0 < count k t := by
  obtain ⟨b, h⟩ := exists_nat_gt (t⁻¹)
  filter_upwards [eventually_ge_atTop b] with k hb
  apply Nat.floor_pos.mpr
  have lt : t⁻¹ < (k.factorial : ℚ) :=
    h.trans_le (Nat.cast_le.mpr (hb.trans (Nat.self_le_factorial k)))
  rw [← one_div, div_lt_iff₀' ht] at lt
  exact lt.le

end Nickel

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma Rise.tendsto_rate_fst (x : Rise l y I) :
    Tendsto Sigma.fst (x.burst U).f U.f :=
  (Cabin.fst U _).tendsto

namespace Arena.Trail

variable {a : Arena x t s U f D ι} (k : a.Trail)
  {P : Input a.engine} {Q : Input k.engine}

private lemma station_kit (g : a.Ground) (i : x.Rows) :
    k.edict.st.K i = a.old.st.K i.1 := by
  exact congrArg Tray.kit (g.status.tray_ep (g.ok k.seen) i)

lemma repeat_reserve (g : a.Ground) {E}
    (h : Forge.Reserve a.old.st E) :
    Forge.Reserve k.edict.st (E ∘ Sigma.fst) := by
  have lt := x.tendsto_rate_fst (U := U)
  obtain ⟨⟨valid, fits⟩, reg, roles, ⟨⟨_, b, db⟩, ⟨_, r, dr⟩⟩⟩ := h
  exact
    ⟨⟨(lt.eventually valid).mono (fun i hi => by rw [k.station_kit g]; exact hi),
      lt.eventually fits⟩, lt.eventually reg, lt.eventually roles,
      ⟨⟨_, b, lt.eventually db⟩, ⟨_, r, lt.eventually dr⟩⟩⟩

/-- Annual EP actions over a D hop (index `i`), with exactly the
original gains and the prescribed pedestal at each cabin position. -/
structure Vibe {n : ℕ} {i : I} (z : Hop a.engine i n) where
  act {v w} (h : v ≤ w) : (k.twins i).fleet.ACar (z.gain w - z.gain v) z.ped z.ped

variable {k}

namespace Vibe

variable {n : ℕ} {i : I} {z : Hop a.engine i n}

def hop (v : k.Vibe z) (j : x.cabin.J) : Hop k.engine ⟨i,j⟩ n where
  ped := (k.twins i).each z.ped j
  gain := z.gain
  act _ _ _ h := v.act h j

def Matches (v : k.Vibe z) : Prop :=
  (∀ u w (e : Edge u w),
    (k.twins i).fleet.Echo (a.j.level i) (z.walk () e.le) (v.act e.le)) ∧
  (∀ j u, (v.hop j).walk () (le_refl u) = Ent.id _ _ _)

instance : Nonempty (k.Vibe z) := ⟨⟨fun _ _ => 0⟩⟩

omit [VelocityKit] in
/-- Specify only the edge actions; force the reflexive step to be identity. -/
private lemma extend
    (edge : ∀ v w, Edge v w → (k.twins i).fleet.ACar (z.gain w - z.gain v) z.ped z.ped) :
    ∃ m : k.Vibe z, (∀ v w (e : Edge v w), m.act e.le = edge v w e) ∧
      ∀ j u, (m.hop j).walk () (le_refl u) = Ent.id _ _ _ := by
  classical
  let m : k.Vibe z := ⟨fun {v w} _ =>
    if e : Edge v w then edge v w e else
    if h : v = w then by
      subst w
      exact fun _ => Ent.id _ _ ⟨z.gain v, _⟩
    else fun _ => 0⟩
  refine ⟨m, fun v w e => dite_eq_left e, ?_⟩
  intro j u
  have h : ¬Edge u u := fun e => Nat.succ_ne_self _ e.codim.symm
  simp only [Hop.walk, hop, m, dite_eq_right h]
  rfl

end Vibe

variable {E : I → Tokens} {d : I → ℕ} {n : ℕ} {w : Qty} {t' : ℚ}

open Stamping

private lemma vibrate_year (h : k.Strikes P Q) (g : a.Ground) {i : I}
    (pos : 0 < count (d i) t') {z : Hop a.engine i (n+1)} {Y f₀}
    (play : (forge n w P).Play a.old.st E d t' z Y () f₀) :
    ∃ v : k.Vibe z, v.Matches ∧ ∀ j : x.cabin.J,
      (k.engine.bench ⟨i,j⟩).rank (v.hop j).ped = 1 ∧
      ∃ f', (forge n w Q).Play k.edict.st (E ∘ Sigma.fst) (d ∘ Sigma.fst)
        t' (v.hop j) Y () f' := by
  let ticket (j : x.cabin.J) :=
    (forge n w Q).Atom k.edict.st (E ∘ Sigma.fst) (d ∘ Sigma.fst) ⟨i,j⟩ ()
  obtain ⟨f', mate, pr⟩ := (k.twins i).fleet.echo_presses
      (a.j.level i) _ (fun j _ => ticket j) (by
    rintro aim A b ⟨_, chip, hb, mk⟩
    obtain ⟨b', pr, mv⟩ := h i _ A chip.plain chip.legal b hb mk
    refine ⟨b', mv, fun j => ⟨?_, pr j⟩⟩
    rw [k.station_kit g]
    exact chip) play.2.1
  have cost (u w) (e : Edge u w) : deg (Y e.step.choose) = z.gain w - z.gain u :=
    (play.1 u w e).choose
  obtain ⟨v, he, refl⟩ := Vibe.extend (k := k) (z := z)
    (fun u w e j => (Panel.auto (f' j e.step.choose)).regrade (cost u w e))
  refine ⟨v, ⟨?_, refl⟩, fun j => ?_⟩
  · intro u w e
    rw [he u w e, Hop.walk, (play.1 u w e).choose_spec () rfl]
    exact (mate _).regrade _
  · let bench := k.engine.bench ⟨i,j⟩
    have one : ∀ A b, ticket j A b → bench.rank b.carrier = 1 :=
      fun _ _ ha => ha.2.1
    exact ⟨
      (pr j).carrier bench.rank_tensor bench.rank_unit (fun _ => one),
      f' j,
      fun u w e => ⟨cost u w e, fun _ _ => congrFun (he u w e) j⟩,
      (pr j).mono (fun _ _ _ hb => ⟨(), hb⟩),
      (pr j).runs (fun _ => pos) bench.rank_tensor bench.rank_unit one⟩

variable {q : Motion a.engine (n+1)} [AddCommGroup D]

abbrev vibeMotion (v : ∀ i, k.Vibe (q i)) : Motion k.engine (n+1) :=
  fun i => (v i.1).hop i.2

theorem Strikes.vibrate (h : k.Strikes P Q) (g : a.Ground)
    {θ : ℚ →+ Entry I D} (hd : Tendsto d U.f atTop) (ht : 0 < t')
    (sl : (forge n w P).Slice a.old.st E d θ t' q) :
    ∃ v : ∀ i, k.Vibe (q i), (∀ᶠ i in U.f, (v i).Matches) ∧
      (forge n w Q).Slice k.edict.st (E ∘ Sigma.fst) (d ∘ Sigma.fst)
        (x.repeatRate θ) t' (vibeMotion v) := by
  obtain ⟨Y, radii, setup, steps⟩ := sl
  obtain ⟨step, enables, presses, runs⟩ := steps (fun _ => ())
  let ok (i : I) (v : k.Vibe (q i)) :=
    v.Matches ∧ ∀ j,
      (k.engine.bench ⟨i,j⟩).rank (v.hop j).ped = 1 ∧
      ∃ f', (forge n w Q).Play k.edict.st (E ∘ Sigma.fst) (d ∘ Sigma.fst)
        t' (v.hop j) (fun r => Y r i) () f'
  let v := fun i => Classical.epsilon (ok i)
  have annual : ∀ᶠ i in U.f, ok i (v i) := by
    filter_upwards [hd.eventually (count_eventually_pos ht), enables, presses, runs]
      with i pos e p r
    exact Classical.epsilon_spec (vibrate_year h g pos (f₀ := fun j => (step j).val i)
      ⟨e, p, r⟩)
  refine ⟨v, annual.mono (fun _ h => h.1), ?_⟩
  have lt := x.tendsto_rate_fst (U := U)
  apply Forge.slice_of_play (p := forge n w Q) (fun j => Y j ∘ Sigma.fst)
  · have ap := radii.approaches
    exact ⟨radii.nonneg,
      ⟨ap.supports, lt.eventually ap.current, lt.eventually ap.le, ap.tendsto.comp lt⟩,
      lt.eventually radii.disj, fun j => lt.eventually (radii.pay j), lt.eventually radii.gain⟩
  · exact (lt.eventually annual).mono fun i ok => (ok.2 i.2).1
  · exact k.repeat_reserve g setup.usage
  · exact (lt.eventually annual).mono fun i ok _ => (ok.2 i.2).2

end Arena.Trail

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
