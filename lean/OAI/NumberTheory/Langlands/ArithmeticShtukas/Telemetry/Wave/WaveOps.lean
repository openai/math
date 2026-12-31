module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Sked
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Wave
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
# Flight geometry of a velocity wave

A wave has visits `x` (left, prime `q`) and `y` (right, prime `p`).
The `q`-motion is close to the `p`-motion. On the long plans
we can drop either visit; in the regular county dropping `p`
lets us aggregate further over `p`. Dropping `q` lets us fly
directly from a higher level, even if that level excluded the prime `q`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Wave
variable (w : Wave g s q p I)

def map (f : J → I) : Wave g s q p J := ⟨w.turnL ∘ f, w.turnR ∘ f, w.clear ∘ f⟩

def sked : Sked g s q I := ⟨w.turnL, w.y.motion⟩

def pair := w.x.remote w.y w.v
def one := LongPlan.solo w.x.lag w.y.visit

structure Ready (f : V.Branch U) : Prop where
  ok : w.OK U
  each (j) : w.OK (f.over j)

lemma x_mem : w.x.visit ∈ w.pair.visits := List.mem_cons_self
lemma y_mem : w.y.visit ∈ w.pair.visits := List.mem_cons_of_mem _ List.mem_cons_self

lemma drop_one (i) : (w.pair.acre i).DropsTo (w.one.acre i) where
  ref := rfl
  sub _ h := by
    rcases List.mem_singleton.mp h with rfl
    exact List.mem_cons_of_mem _ List.mem_cons_self

lemma drop_solo (i) : (w.pair.acre i).DropsTo (w.sked.solo.acre i) where
  ref := rfl
  sub _ h := by
    rcases List.mem_singleton.mp h with rfl
    exact List.mem_cons_self

lemma drop_abs (i) : (w.r i).acre.DropsTo (w.pair.acre i) where
  ref := rfl
  sub _ h := List.mem_cons_of_mem _ h

lemma stop_x (i) : w.x.stop i ∈ (w.r i).visits := List.mem_cons_of_mem _ List.mem_cons_self
lemma stop_y (i) : w.y.stop i ∈ (w.r i).visits :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

variable {w} {b : Spark g} {f : V.Branch U}

lemma OK.map (h : w.OK U) (r : V.Reindex U) : (w.map r).OK V where
  left := h.left.map r
  right := h.right.map r
  close := h.close.comp r.tendsto
  ok j := h.ok (r j)

lemma OK.ready {Z : Type} {W : UFrame Z} {k : W.Branch V} (h : w.OK U)
    (r : V.Reindex U) (hr : ∀ z, Tendsto r (k.over z).f U.f) :
    (w.map r).Ready k :=
  ⟨h.map r, fun z => h.map ⟨r, hr z⟩⟩

lemma Fits.map (h : w.Fits b) (f : J → I) : (w.map f).Fits b := fun j => h (f j)

lemma OK.sked (h : w.OK U) : w.sked.OK U where
  land := h.left.primary
  stabilizes := h.right.primary.visit.restores
  near := by simpa using! h.close.inv

lemma OK.pair (h : w.OK U) : w.pair.OK U := h.left.remote_ok
lemma OK.one (h : w.OK U) : w.one.OK U := h.pair.solo w.y_mem

lemma OK.pair_color (h : w.OK U) (hb : b.Short) (a) :
    w.pair.Color U ((w.sked.pal b).col a) :=
  (h.left.toMeets.remote_color w.v (hb.short a)).congr
    (.of_forall fun i => (w.sked.color b a i).symm)

lemma OK.pair_eligible (h : w.OK U) (hb : b.Short) :
    (County.long w.pair).Eligible U (w.sked.pal b) where
  ok := h.pair
  nonempty := b.union_nonempty
  all a _ := h.pair_color hb a

lemma OK.one_eligible (h : w.OK U) (hb : b.Short) :
    (County.long w.one).Eligible U (w.sked.pal b) where
  ok := h.one
  nonempty := b.union_nonempty
  all a _ := (h.pair_color hb a).solo w.y_mem

lemma OK.abs_eligible (h : w.OK U) (hf : w.Fits b) (i : I) (V : UFrame J) :
    (County.absolute (w.r i)).Eligible V ((b.atTurn (w.x.lag i)).both J) where
  ok := h.ok i
  nonempty := b.union_nonempty
  all a _ := ⟨_, hf i a, .of_forall fun _ => rfl⟩

lemma Ready.sked (h : w.Ready f) : w.sked.Ready f :=
  ⟨h.ok.sked, fun j => (h.each j).sked⟩

lemma Ready.fresh_y (h : w.Ready f) : Lags.Fresh f w.y.k :=
  fun j => (h.each j).right.primary.escapes

lemma Ready.soars (h : w.Ready f) (hp : p.p ∉ S) :
    g.Soars S s f w.y :=
  ⟨hp, .of_forall fun j => (h.each j).right.primary, 1, Config.WindNear.refl⟩

lemma Ready.one_flight (h : w.Ready f) (hp : p.p ∉ S) :
    g.Flight S s f w.sked.wind w.one where
  stabilizes := h.ok.sked.stabilizes
  visits _ hv := ⟨w.y, (List.mem_singleton.mp hv).symm, h.soars hp⟩

lemma Ready.pair_flight (h : w.Ready f) (hq : q.p ∉ S) (hp : p.p ∉ S) :
    g.Flight S s f w.sked.wind w.pair where
  stabilizes := h.ok.sked.stabilizes
  visits _ hv := by
    rcases List.mem_cons.mp hv with hv | hv
    · exact ⟨w.x, hv.symm, h.sked.buffets hq⟩
    exact ⟨w.y, (List.mem_singleton.mp hv).symm, h.soars hp⟩

lemma OK.lag (h : w.OK U) : Tendsto (w.x.lag - w.y.lag) U.f (𝓝 0) := by
  have h' : w.x.Compares w.y U 1 := h.close
  simpa using h'.lag

lemma fold_y (w : Wave g s q p I) (b) :
    w.y.visit.foldRamp (w.sked.pal b) = b.bothSpin (w.x.lag - w.y.lag) := by
  refine Ramp.ext rfl ?_
  funext i a
  change g.clock.fold w.y.d.p (w.y.fold i) ((w.sked.pal b).colors i a) =
    (b.atTurn _).colors a
  rw [w.sked.color, b.atTurn_colors]
  exact w.x.helper_launch w.y ..

end Wave
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
