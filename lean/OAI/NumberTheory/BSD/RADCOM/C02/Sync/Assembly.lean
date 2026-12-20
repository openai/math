module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Core
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Soundcheck
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Sampler
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Desk
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Blend

/-!
# Core synchronization: building the final rooms and console

From a clear trivially centered family with transfers we construct:

* a final room for each place, by sampling from the room means
  (after zoom) and taking an ultralimit of uniform products;
* an auxiliary room, similarly taking single samples at a different
  zoom.

`SampleTable.Good` ensures the budget and slope bounds survive. This gives
the `Soundcheck` for applying the synchronization argument.

-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ} {R : Rhythm ν}
variable {F : Frame} [Copies F] {S : Signals F}
variable {r : R.Beat → Room S} (hr : Clear r) (triv : ∀ i, TrivialCenter (r i).W)

include hr triv

private lemma final_room (p : SampleTable R S) (v : P) :
    ∃ L : Room S, Vocal L ∧ Nonempty (Wire r v L) ∧
      ∀ b : Check S, Tendsto (p.err r b v) (net S)
        (𝓝 (L.pairing b.z b.m b.t - b.t * slope r b.z b.m)) := by
  let sample (a : Σ k, p.J v k) := p.beat v a.1 a.2
  let q a := R.zoom r (sample a)
  let U a := (q a).W
  let u := station S
  let pass := (Desk.passage u (bundle U)).blend
  have full : pass.Full := Passage.Full.blend (Desk.full _ _)
  have cl : Clear q := clear_comp (clear_zoom hr (fun a => R.rate a.i) (fun a => R.pos _)) sample
  have cent (a) : TrivialCenter (q a).W := by
    have := triv (sample a)
    change TrivialCenter ((r (sample a)).W.scaled _); infer_instance
  obtain ⟨d⟩ := full.feed cl cent
  refine ⟨d.room, d.vocal, ⟨?_⟩, ?_⟩
  · exact {
      σ := Σ k, p.J v k
      i := fun a => a.1.1
      j := fun a => p.j v a.1 a.2
      p := (Desk.passage u (bundle U)).blend
      full := full
      rel := d.rel
      small := ((rate_small R).comp depth).comp tendsto_comap
    }
  · intro b
    change pass.Read (fun a => (q a).pairing b.z b.m b.t - b.t * slope r b.z b.m)
      (d.room.pairing b.z b.m b.t - b.t * slope r b.z b.m)
    simp only [sub_eq_add_neg]
    exact (d.pairing b.z b.m b.pos.le).add (pass.const _)

private lemma auxiliary [Fintype P] [Nonempty P] (tr : R.Transfers r) :
    ∃ L : Room S, Vocal L ∧ TrivialCenter L.W ∧
      ∀ b : Check S, L.pairing b.z b.m b.t = b.t * slope r b.z b.m := by
  obtain ⟨a, ha⟩ := select hr tr
  let q k := (r (a k)).zoom (medium R (a k).i)
  have cl : Clear q := clear_comp
    (clear_zoom hr _ (fun i => medium_pos R i.i)) a
  have cent (k) : TrivialCenter (q k).W := by
    have := triv (a k)
    change TrivialCenter ((r (a k)).W.scaled _); infer_instance
  let pass := Desk.passage (station S) (fun k => (q k).W)
  have full : pass.Full := Desk.full _ _
  obtain ⟨d⟩ := full.feed cl cent
  refine ⟨d.room, d.vocal, ?_, fun b => ?_⟩
  · change TrivialCenter (Desk.desk (station S) (fun k => (q k).W)); infer_instance
  · rw [← sub_eq_zero]
    have t : Tendsto (fun k => (q k).pairing b.z b.m b.t) (net S)
        (𝓝 (d.room.pairing b.z b.m b.t)) :=
      d.pairing b.z b.m b.pos.le
    exact tendsto_nhds_unique (t.sub_const _) (ha b)

omit hr triv

public theorem core [ResetAPI] : Core where
  solve := by
    intro F _ P _ _ ν R S r hr triv tr
    obtain ⟨p, hp⟩ := pool_exists hr tr
    choose L vocal wire lim using final_room hr triv p
    obtain ⟨aux, hv, ha, h⟩ := auxiliary hr triv tr
    have hc : Soundcheck ν L aux := by
      intro A z m
      refine ⟨slope r z m, fun t ht => ?_⟩
      let b : Check S := ⟨A, z, m, t, ht⟩
      obtain ⟨nn, cost⟩ := hp b (fun v => (L v).pairing z m t - t * slope r z m)
        (fun v => lim v b)
      exact ⟨h b, fun v => sub_nonneg.mp (nn v), cost⟩
    obtain ⟨g⟩ := hc.gala R.wt_pos vocal hv ha
    exact ⟨⟨L, g, fun v => (wire v).some⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
