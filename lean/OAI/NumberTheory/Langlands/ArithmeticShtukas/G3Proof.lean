module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.G3

/-!
G3 reduction to matching missions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

open Micron Supply

variable {P Q : Script}

variable {W : Winder g K s P Q} {G : Bureau g Unit P} {R : Bureau g (Acre g K) Q} {r : Micron}
variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {a : I → Sigils} {m : (P.theme I).Records}

lemma Excursion.Eligible.exists_exposure {e : Excursion g K s I} (he : e.Eligible S U x) :
    ∃ (J : Type) (V : UFrame J) (b : U.Branch V), ∃ k y, e.Exposure S b k x y := by
  obtain ⟨l⟩ := (inferInstance : Nonempty (Lags s.Packet))
  let b := UFrame.Branch.left U (fun _ => l.u)
  refine ⟨_, _, b, fun j => j.2, _, he.exposure (.of_forall fun i => ?_)⟩
  have f : Tendsto (fun j => j.2) (b.over i).f l.u.f := fun _ h => h
  exact l.escapes.reindex ⟨_, f⟩

namespace Winder.Audit

variable [HasDonors g K]

private lemma principal (w : W.Audit S G R r) {p} {n}
    (hp : g.Weave s U p) (hx : g.Variegated s U x) (ha : r.fast U x.shape a)
    (e : Link (.id U) (W.weave (.id U) p) a m n) :
    G.Takes s U x a m ↔ G.Takes s U (g.relagRamp s p x) a n := by
  refine Config.Weave.by_leads S
    (fun x p => ∀ ⦃m n⦄, r.fast U x.shape a →
      Link (.id U) (W.weave (.id U) p) a m n →
      (G.Takes s U x a m ↔ G.Takes s U (g.relagRamp s p x) a n))
    ?_ ?_ hp hx ha e
  · intro x h e e' hh he he' hl m n ha hz
    obtain ⟨_, _, b, _, _, hE⟩ := he.exists_exposure
    exact w.paired hh ha hz (b.id_trans.symm ▸ hE) (hl.exposure hE he') hl.1 (hl.drives ..)
  · intro x h k _ hh hk ih ik m n ha hz
    obtain ⟨l, hl⟩ := lift (w.works hh) a m
    have hl' := w.pre hh.inv (hh.mul hk) hk ?_ (w.flip hh hl) hz
    · rw [← Config.relagRamp_relagRamp]
      exact (ih ha hl).trans (ik ha hl')
    · change g.WindNear s _ (h⁻¹ * (h * k)) k
      rw [inv_mul_cancel_left]
      exact .refl

variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K}

omit [HasDonors g K] [Evaluators K] in
private lemma cancelWind {p : I → s.Packet → TimeGroup K}
    (hn : g.WindNear s b h (p ∘ b.base)) :
    g.WindNear s b ((p⁻¹ ∘ b.base) * h) 1 := by
  filter_upwards [hn] with i hi
  have u := ((tendsto_const_nhds (x := (p i)⁻¹)).mul hi).mul
    (tendsto_const_nhds (x := p i))
  rw [mul_one, inv_mul_cancel] at u
  refine u.congr' ?_
  filter_upwards [b.back i] with j hj
  simp [hj, mul_assoc]

private lemma checks_weave (w : W.Audit S G R r)
    (hw : g.Weave s V h) (ht : g.Twine s b h x y)
    (hx : g.Variegated s U x) (ha : r.fast U x.shape a)
    {n} (hz : Link b (W.weave b h) a m n) :
    G.Takes s U x a m ↔ G.Takes s V y (a ∘ b.base) n := by
  obtain ⟨p, hp, hn, hr⟩ := hw.factor ht
  obtain ⟨l, hl⟩ := lift (w.works hp) a m
  refine (w.principal hp hx ha hl).trans ?_
  have hz' := w.pre hp.inv hw .one (cancelWind hn) (w.flip hp hl) hz
  obtain ⟨e, _, he, _, _⟩ :=
    Excursion.exists_leads (K := K) S .one (hp.relagRamp hx) s.tail (by intros; rfl)
  obtain ⟨_, _, c, _, _, hE⟩ := (he.redo hr).exists_exposure
  exact w.paired .one ha hz' (.of_redo he hr hE) hE rfl (one_mul _).symm

private lemma checks_flight (w : W.Audit S G R r)
    {c} (hf : g.Flight S s b h c) (ht : g.Twine s b h x y)
    (hx : g.Variegated s U x) (hy : (County.long c).Eligible V y)
    (ha : r.fast U x.shape a)
    {n} (hz : Link b (W.flight b h) a m n) (hm : G.Takes s U x a m) :
    R.Checks V (County.long c).district y (a ∘ b.base) n := by
  refine w.lands hf ht hx hy ha hz fun v hv => ?_
  obtain ⟨p, k, hk, hp, hE, hn⟩ := hf.factor ht hy.toVariegated hv
  obtain ⟨l, hl⟩ := lift (w.works hp) a m
  exact ⟨p, k, l, hk, hp, hl, hE, hn, (w.principal hp hx ha hl).mp hm⟩

/-- G3 through all epochs: weave. -/
lemma passage_weave (w : W.Audit S G R r)
    (hw : g.Weave s V h) (ht : g.Twine s b h x y)
    (hx : g.Variegated s U x) {d : Deck U} (hd : d.Under x.shape) :
    (W.weave b h).Passage b d
      (G.patch (g.district s I) x) (G.patch (g.district s J) y) := by
  intro e he hen
  have c := e.epoch.cascade
  filter_upwards [r.around (hd.subset he hen), hw.cascade (c.after b),
    ht.cascade c, hx.cascade_packet c] with i hi hv ht hx
  rw [← w.weave_restage b h (e.epoch.inn i)]
  exact fun _ _ h => (w.checks_weave hv ht hx hi h).mp

/-- G3 through all epochs: flight. -/
lemma passage_flight (w : W.Audit S G R r)
    {c} (hf : g.Flight S s b h c) (ht : g.Twine s b h x y)
    (hx : g.Variegated s U x) (hy : (County.long c).Eligible V y)
    {d : Deck U} (hd : d.Under x.shape) :
    (W.flight b h).Passage b d
      (G.patch (g.district s I) x) (R.patch (County.long c).district y) := by
  intro e he hen
  have d := e.epoch.cascade
  filter_upwards [r.around (hd.subset he hen), hf.cascade d, ht.cascade d,
    hx.cascade_packet d, hf.cascade_eligible d hy] with i hi hf ht hx hy
  rw [← w.flight_restage b h (e.epoch.inn i)]
  exact fun _ _ h => w.checks_flight hf ht hx hy hi h

end Winder.Audit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
