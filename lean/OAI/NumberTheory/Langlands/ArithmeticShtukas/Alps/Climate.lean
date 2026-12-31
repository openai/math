module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand

/-!
# The tempo band at D

A valid tempo is good for the angular conditions if the climate is
good even on its regime year. We use this band for motion within D,
at every cabin (the condition on tempos does not depend on the cabin).
Here also the verification that this suffices for angular channels:

* The incoming tempo is good: the angular sample tends deep already
  after each old year.
* The outgoing tempo is good: its regime years keep the angle fixed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Supply Rush

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

namespace Rise

variable (x : Rise l y I)

/-- Climate conditions at the current station. -/
structure Climate (U : UFrame I) (f : Face) : Prop where
  unary : ∃ j, f.slots = {j}
  good : x.base.Good U f
  spans : x.Spans U

def band (U : UFrame I) (f : Face) : TempoBand U where
  time s := s.Valid ∧ ∀ᶠ i in U.f, x.base.Good (s.regime.lo.inn i) f
  valid h := h.1
  mix h k e := ⟨h.1.hybrid k.1 e,k.2⟩


variable {x} {d : Deck U}

lemma Snow.climate (h : x.Snow f d) : x.Climate U f :=
  ⟨h.unary,h.permit.outer,h.spans⟩

lemma Snow.band (h : x.Snow f d) : (x.band U f).all d :=
  fun a ha => ⟨h.valid.tempo a ha,h.permit.atCard a ha⟩

namespace Climate

variable (h : x.Climate U f)
include h

lemma snow (time : (x.band U f).all d) (v : d.Valid) (ne : d.Nonempty)
    (shape : ∀ a ∈ d, a.shape = f) :
    x.Snow f d :=
  ⟨⟨h.unary,⟨h.good,fun a ha => (time a ha).2⟩, v,ne,shape⟩,h.spans⟩

lemma single {a : Card U} (shape : a.shape = f)
    (time : (x.band U f).time a.tempo) :
    x.Snow f {a} :=
  h.snow (by simpa [TempoBand.all])
    (Deck.valid_singleton a time.1) (by simp) (by simpa)

lemma recore (c : Cabin) : (x.recore c).Climate U f := ⟨h.unary,h.good,h.spans⟩

lemma pre (r : V.Reindex U) : (x.pre r).Climate V f :=
  ⟨h.unary,h.good.reindex r,r.tendsto'.eventually h.spans⟩

end Climate

lemma band_steady {z : Island l y} (h : Islet z f) (c : Cabin) :
    ⊤ ≤ (steady z c I).band U f :=
  fun _ ht => ⟨ht, .of_forall (fun _ => h _)⟩

lemma band_pre (r : V.Reindex U) {s s'}
    (h : (x.band U f).time s) (t : s.Sync r s') :
    ((x.pre r).band V f).time s' := by
  refine ⟨t.right,?_⟩
  filter_upwards [r.tendsto'.eventually h.2] with j hj
  exact hj.reindex (V := s'.regime.lo.inn j) ⟨r,t.traces j⟩

lemma band_roll {s} (h : (x.band U f).time s) (r : U.Branch V) :
    ((x.pre r.base).band V f).time (s.roll r) :=
  band_pre r.reindex h (h.1.sync_roll r)

end Rise

set_option backward.isDefEq.lazyProjDelta false

namespace Channel.Alpine

variable {x : Channel l y U V}
variable (h : x.Alpine f) (c : Cabin)
include h

def stack (x : Channel l y U V) (c : Cabin) : Rise l y J := ⟨x.isle,c⟩

lemma climate : (x.hall c).Climate (stage V) f :=
  have base : (stack x c).Climate V f :=
    ⟨h.unary,h.open'.corner,h.open'.filled.mono h.open'.span⟩
  base.pre (stageStep V).reindex

lemma sampled {s : Tempo U} (hs : s.Valid) :
    ((stack x c).band V f).time (s.roll x.leg) := by
  refine ⟨(hs.sync_roll x.leg).right, ?_⟩
  filter_upwards [(s.roll x.leg).regime.lo.eventually_iff.mp h.open'.filled,
    x.leg.tendsto.eventually (s.regime.lo.eventually_iff.mp h.open'.descends)] with j h₁ h₂
  let w := s.regime.lo.inn (x.leg.base j)
  refine h.open'.weather (x.leg.after w) id h₁ (.inr ?_)
  apply tendsto_def.mpr
  intro A hA
  change ∀ᶠ u in (x.leg.after w).f, (x.isle u).mining ∈ A
  refine x.leg.eventually_after_iff.mpr (h₂.mono ?_)
  exact fun _ hi => hi hA

/-- Rolled tempo on the staged frame. -/
lemma rolled {s : Tempo U} (hs : s.Valid) :
    ((x.hall c).band (stage V) f).time (s.roll x.oldLeg) := by
  rw [oldLeg, staged, ← Tempo.roll_trans]
  exact Rise.band_roll (h.sampled c hs) (stageStep V)

lemma outgoing {K : Type} {W : UFrame K} {s : Tempo W} (hs : s.Valid) :
    (((stack x c).pre (Sigma.fst : (Σ _ : J, K) → J)).band (V.bindConst W) f).time
      (s.right V) := by
  refine ⟨?_,?_⟩
  · exact hs.play _
  have hi := (UFrame.Branch.left V (fun _ => W)).tendsto.eventually h.open'.filled
  filter_upwards [(s.right V).regime.lo.eventually_iff.mp hi] with k hk
  refine h.open'.weather ((s.right V).regime.lo.inn k) Sigma.fst hk (.inl ⟨k.1,?_⟩)
  change ∀ᶠ _ in (s.regime.lo.inn k.2).f, k.1 = k.1
  exact .of_forall (fun _ => rfl)

lemma final_time (ht : Rush.tempo.Valid) :
    ((x.hall c).band (stage V) f).time (finalTempo V) :=
  h.outgoing c ht

lemma snow {T : Theme I} {i : T.Pad U} (p : i.pal = f)
    (v : i.tempo.Valid) :
    (x.hall c).Snow f (x.deck i) :=
  (h.climate c).single (a := ⟨i.tempo.roll x.oldLeg,i.pal,i.name⟩) p (h.rolled c v)

end Channel.Alpine

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
