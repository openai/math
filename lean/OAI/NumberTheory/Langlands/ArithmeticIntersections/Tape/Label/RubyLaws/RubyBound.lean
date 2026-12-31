module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Estimate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Red.RubyLatch
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Capacity estimate for the Koszul kernel
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

namespace RubyLaws

variable [R.Ambient] [FocusSlopeAPI] [DeviationAPI]
    [T2Space G] [SecondCountableTopology G]
    {s : Sample P G} {m : ℝ} {F : Filter (Profile G)} [F.NeBot]
    {x : TimeGroup G}

open scoped Topology
open KernelSource TimeGroup

variable {p q : Nat.Primes} {u v z : ℝ}
    {X Y : R.C} {S T : Sb X} {g : Mor S.obj Y}
    {D : Sb (bip ((t.T u).obj ⊗ₒ X) ((t.T v).obj ⊗ₒ X))}

variable (hl : l.RubyLaws F (scale x))
    (hk : l.source.Good s m)
    (hFu : F ≤ l.source.focusing u x) (hFv : F ≤ l.source.focusing v x)
    (hp : p ∈ t.uses) (hq : q ∈ t.uses) (ne : p ≠ q)
    (hu : 0 < u) (hv : 0 < v) (huz : u ≤ z) (hvz : v ≤ z)
    (hg : S.incl.push g.ker = T) (hn : NeutralObj D.obj)
    (h1 : l.source.Obs F u S (bip.fst.push D))
    (h2 : l.source.Obs F v S (bip.snd.push D))
    (h3 : l.source.Obs F z T ((deltaPair (t.radT p u z) (t.radT q v z) X).push D))

include hl hk hFu hFv hp hq ne hu hv huz hvz hg hn h1 h2 h3

private theorem bound_aux {d : ℝ} (hd : 0 ≤ d)
    (van : ∀ᶠ f in F, (P.place q).VanishesTo (l.ruby q v z f) d) {ε : ℝ} (he : 0 < ε) :
    scale x * R.rk D.obj ≤
      l.source.mult * R.capacity (-d + u * scale x) Y +
        (l.source.mult * R.capacity (u * scale x) T.obj +
         l.source.mult * R.capacity (v * scale x) T.obj) + (ε + ε + ε) := by
  have aim := aims_of_le hFu
  have c0 : Tendsto (fun f => f.moment - d) F (𝓝 (-d)) := by
    simpa using aim.moment.sub_const d
  have c := hk.tendsto_capacity_slot hu hFu Y c0
  have c1 := hk.tendsto_capacity_moment_slot hu hFu T.obj
  have c2 := hk.tendsto_capacity_moment_slot hv hFv T.obj
  apply le_of_tendsto_of_tendsto (aim.moment_div_mass.mul_const _)
    ((c.add (c1.add c2)).add_const _)
  filter_upwards [aim.mass_pos, hl.red hp hu huz, hl.red hq hv hvz, van,
      hk.eventually_ker_eval hu hFu h1.ambient, hk.eventually_ker_eval hv hFv h2.ambient,
      h1.owes ε he, h2.owes ε he, h3.owes ε he]
      with f hf r1 r2 vd k1 k2 o1 o2 o3
  rw [div_mul_eq_mul_div, div_le_iff₀' hf,
    ← add_div, ← add_div, mul_add, mul_div_cancel₀ _ hf.ne', mul_add f.mass, mul_add f.mass]
  exact r1.pair_estimate r2 (hl.tape.places.coprime hp hq ne) hd vd
    (hl.tape.places.weight hq) hg hn f.moment_nonneg o1 o2 o3 k1 k2

theorem pair_bound : scale x * R.rk D.obj ≤ t.mult *
    (R.capacity ((u + v - z) * scale x) Y +
        R.capacity (u * scale x) T.obj + R.capacity (v * scale x) T.obj) := by
  let d (e : ℝ) := max ((z-v)*scale x - e) 0
  have h0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto d (𝓝[>] 0) (𝓝 ((z-v)*scale x)) := by
    have ha : 0 ≤ (z-v)*scale x := mul_nonneg (sub_nonneg.mpr hvz) (scale_pos x).le
    simpa only [sub_zero, max_eq_left ha] using
      (h0.const_sub ((z-v)*scale x)).max
        (show Tendsto (fun _ => (0:ℝ)) _ (𝓝 0) from tendsto_const_nhds)
  have ha := hd.neg.add_const (u * scale x)
  have ct := ((R.continuous_capacity Y).continuousAt.tendsto.comp ha).const_mul l.source.mult
  have ct := (ct.add_const (l.source.mult * R.capacity (u*scale x) T.obj +
    l.source.mult * R.capacity (v*scale x) T.obj)).add ((h0.add h0).add h0)
  simp only [add_zero] at ct
  rw [show (u+v-z)*scale x = -((z-v)*scale x) + u * scale x by ring,
    add_assoc, mul_add, mul_add]
  apply ge_of_tendsto ct
  filter_upwards [self_mem_nhdsWithin] with e he
  exact hl.bound_aux hk hFu hFv hp hq ne hu hv huz hvz hg hn h1 h2 h3
    (le_max_right ..) (hl.vanishes hq hv hvz e he) he

end RubyLaws
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
