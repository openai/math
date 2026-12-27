module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Info

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Finite

/-!
## Privacy by local closure

A `Channel` specifies indistinguishable pairs at each probe compatibly
with arrows. It generates a privacy: locally the label must respect the
specified indistinguishabilities. This accounts for working with
presheaves of labels instead of already sheafified ones. It does not
change the cost of making a given label private.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.Probe.Stone

universe u

variable {P : Probe.{u}} (B : P.Stone)

structure Channel where
  rel {U} : B.X U → B.X U → Prop
  fwd {U V} (a : U ⟶ V) ⦃u v⦄ : rel u v → rel (B.fwd a u) (B.fwd a v)
  eq_quiet {U} : P.k.quiet U → ∀ ⦃u v : B.X U⦄, rel u v → u = v

namespace Channel

variable {B} (R : B.Channel) {U V : P.C} {A : Type*}

def respects (x : B.L U A) : Prop :=
  ∀ u v, R.rel u v → x u = x v

theorem respects.pull {R : B.Channel} {x : B.L U A} (hx : R.respects x) (a : V ⟶ U) :
    R.respects (B.pull a x) :=
  fun _ _ h => hx _ _ (R.fwd a h)

theorem respects_quiet (h : P.k.quiet U) (x : B.L U A) : R.respects x :=
  fun _ _ huv => congrArg x (R.eq_quiet h huv)

def localRead (x : B.L U A) : Prop := Loc (fun a => R.respects (B.pull a x))

theorem respects.localRead {R : B.Channel} {x : B.L U A} (hx : R.respects x) :
    R.localRead x :=
  Loc.pure hx.pull

private theorem loc_finset {ι : Type*} (s : Finset ι) (p : ι → ∀ {V}, (V ⟶ U) → Prop)
    (h : ∀ i ∈ s, Loc (fun a => p i a)) :
    Loc (fun a => ∀ i ∈ s, p i a) := by
  classical
  induction s using Finset.induction with
  | empty => exact Loc.pure fun _ i hi => (Finset.notMem_empty i hi).elim
  | insert i s _ ih =>
    apply ((h i (by simp)).and (ih fun j hj => h j (by simp [hj]))).mono
    rintro V a ⟨hi,hs⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    · exact hs j hj

theorem saturated (x : B.L U A)
    (dep : ∀ u v, (∀ g : B.L U Bool, R.localRead g → g u = g v) → x u = x v) :
    R.localRead x := by
  let g : {g : B.L U Bool // R.localRead g} → B.L U Bool := Subtype.val
  obtain ⟨s,hs⟩ := finite_depends g x (fun u v h => dep u v (fun f hf => h ⟨f,hf⟩))
  apply (loc_finset s (fun i _ a => R.respects (B.pull a (g i))) (fun i _ => i.property)).mono
  intro V a ha u v huv
  exact hs _ _ (fun i hi => ha i hi u v huv)

theorem localRead.pull {R : B.Channel} {x : B.L U A} (hx : R.localRead x) (a : V ⟶ U) :
    R.localRead (B.pull a x) :=
  (Loc.res hx a).mono fun b hb => by simpa using hb

def privacy : B.Privacy where
  bit := R.localRead
  saturated x dep := R.saturated x dep
  bit_pull a _ hx := hx.pull a
  bit_quiet h x := (R.respects_quiet h x).localRead
  bit_close x h := by
    suffices hh : Loc (fun a => R.localRead (B.pull a x)) from
      hh.bind fun a ha => Loc.mono ha fun b hb => by simpa using hb
    constructor
    · intro V a ha
      obtain ⟨_, hq, b, _, rfl⟩ := P.k.silent_factors ha
      rw [B.pull_comp]
      exact (R.respects_quiet hq _).localRead.pull b
    · intro V a
      by_contra hn
      obtain ⟨_,b,hl,hb⟩ := h a _ (pos_iff_ne_zero.mpr hn)
      exact hl.not_ge (cost_le b fun c => by simpa using hb.pull c)

theorem read_iff (x : B.L U A) :
    R.privacy.read x ↔ Loc (fun a => R.respects (B.pull a x)) := by
  refine ⟨fun hx => R.saturated x hx, fun h => Privacy.read_iff_bits.mpr ?_⟩
  intro f
  exact h.mono fun _ ha u v huv => congrArg f (ha u v huv)

theorem respects.read {R : B.Channel} {x : B.L U A} (hx : R.respects x) :
    R.privacy.read x :=
  (R.read_iff x).mpr hx.localRead

theorem privacy_le (S : B.Privacy) :
    R.privacy ≤ S ↔ ∀ ⦃U⦄ (x : B.L U Bool), R.respects x → S.read x :=
  ⟨fun h _ _ hx => hx.read.mono h,
    fun h => Privacy.le_iff.mpr fun _ x hx =>
      S.read_local x (((R.read_iff x).mp hx).mono fun _ ha => h _ ha)⟩

theorem price_eq (x : B.L U A) :
    R.privacy.price x = cost (fun a => R.respects (B.pull a x)) := by
  refine le_antisymm (cost_mono fun _ h => h.read) ?_
  refine le_cost fun a ha => ?_
  apply le_trans (cost_le_restrict _ a)
  simp only [pull_comp, ((R.read_iff _).mp ha).cost_zero, add_zero, le_refl]

theorem info_eq (q : B.Privacy) (A : Type*) :
    R.privacy.info q A = q.amount (A := A) (fun _ x => R.respects x) := by
  refine le_antisymm ?_
    (q.amount_le fun _ _ hx => R.privacy.price_le_info q hx.read)
  exact R.privacy.info_le q fun _ x hx =>
    q.price_le_local x (((R.read_iff x).mp hx).mono fun _ ha => q.price_le_amount ha)

end Channel
end BSD.Probe.Stone

end
end OAI.NumberTheory.BirchSwinnertonDyer
