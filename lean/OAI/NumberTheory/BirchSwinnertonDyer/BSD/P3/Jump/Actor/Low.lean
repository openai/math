module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Beat

/-!
# Simultaneous recovery at low coefficients

Given resonant consoles on finitely many actors, recover time using
only projections and shifts at 1; with Taylor also recover scalars.
That is, these families of endomorphisms lie in the closed subring
generated simultaneously by those inputs. Need arbitrarily wide
consoles, with matched width but no other relation.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

open Phase Sun

namespace Actor
variable (A : Actor p X)

lemma cont_turn (p : Nat.Primes) : Continuous (turn p) := AddCircle.continuous_mk' _

lemma rep_turn {x} (hx : x ∈ strip p) : rep p (turn p x) = x :=
  congrArg Subtype.val ((AddCircle.equivIco _ 0).apply_symm_apply ⟨x,by simpa [strip] using hx⟩)

def wheel : Events (Wheel p) (End X) :=
  A.time.push _ (cont_turn p).measurable

lemma wheel_apply {S} (hs : MeasurableSet S) : A.wheel S = A.time (turn p ⁻¹' S) :=
  A.time.push_apply _ _ hs

lemma time_wheel {B} (hb : MeasurableSet B) : A.time B = A.wheel (rep p ⁻¹' B) := by
  rw [A.wheel_apply (measurable_rep p hb)]
  have h {S} (hs : MeasurableSet S) : A.time S = A.time (S ∩ strip p) := by
    rw [strip,A.time.inter hs measurableSet_Ico,A.range,mul_one]
  rw [h hb, h ((cont_turn p).measurable (measurable_rep p hb))]
  congr 1
  ext x
  exact and_congr_left (fun hx => by rw [mem_preimage,mem_preimage,rep_turn hx])

def corona : Corona p X where
  halo S := A.wheel.obj (closure S)
  halo_union S T := by rw [closure_union,A.wheel.obj_union
    isClosed_closure.measurableSet isClosed_closure.measurableSet]
  halo_empty := by simp

def glow : Glow A.corona where
  wheel := A.wheel
  wheel_countable := A.countable.push _ _
  wheel_obj _ hst := A.wheel.obj_mono (hst.trans (interior_subset.trans subset_closure))
    isClosed_closure.measurableSet

lemma halo (S) : A.corona.halo S = A.space (turn p ⁻¹' closure S) := by
  change reach (A.wheel _) = _
  rw [A.wheel_apply isClosed_closure.measurableSet]
  rfl

variable {A} {k : Console (Cp p) (End X) u} {cap : ℝ}

lemma Resonates.lights (h : A.Resonates k cap) (hp : (p : End X) = 0) :
    Lights A.corona k cap where
  stable S := by rw [halo]; exact h.toCentered.space _
  stride {q lo hi d} hq hl hr hd := by
    obtain ⟨l,hl',hlq⟩ := exists_between (max_lt (max_lt hq hl) (lt_sub_iff_add_lt.mp hd))
    obtain ⟨r,hqr,hr'⟩ := exists_between hr
    simp only [max_lt_iff] at hl'
    obtain ⟨⟨hl0,hl⟩,hd⟩ := hl'
    refine ⟨station p l r, mem_interior_iff_mem_nhds.mp (interior_station hl0 ⟨hlq,hqr⟩),?_⟩
    have hc := (closed_station (p := p) (r := r) hl0)
    rw [A.halo,hc.closure_eq]
    intro I J hi hj hw hi' hj' f hf
    obtain ⟨hf,hb⟩ := FM.mem_inf.mp hf
    refine patch_on (p := p) A.range hf (fun g => _ ❯ g ∈ _) (by simp)
      (fun _ _ a b => by rw [map_add]; exact Subobject.add_mem _ a b) ?_
    intro x hx
    have hx := closure_minimal inter_subset_left (hc.preimage (cont_turn p)) hx
    obtain ⟨s,hs,hs'⟩ := hx
    obtain ⟨j,e⟩ := (bearing_eq (wave_pos p 0 x) (hl0.trans_le hs.1)).mp
      ((bearing_wave ..).trans hs'.symm)
    have hjx : wave p j x = s := by simpa [wave] using e
    obtain ⟨U,hU,hstride⟩ := h.near (j := j) (x := x)
      (by rw [hjx]; exact hl.trans_le hs.1)
      (by rw [hjx]; exact hs.2.trans_lt hr')
      (by rw [hjx]; exact lt_sub_iff_add_lt.mpr (hd.trans_le hs.1))
    refine ⟨U,hU,fun B mb hsub _ => ?_⟩
    simpa [residue_zero hp] using hstride B mb hsub 1 hi hj hw hi' hj'
      (FM.mem_inf.mpr ⟨act_mem_reach (A.time B) f,(h.time B).band hb⟩)

section
variable {ι : Type*} {V : ι → C} (players : ∀ i, Actor p (V i))

/-- One row of matched consoles. -/
structure Ensemble (R : Subring (Log V)) (cap : ℝ) (full : Prop)
    (k : Keys p V u) : Prop extends Ray R k where
  resonates (i) : (players i).Resonates (k i) cap
  tay (c : CpInt p) : full → (fun i => (k i).tay c 1) ∈ R

def Concert (R : Subring (Log V)) (cap : ℝ) (full : Prop) :=
  ∀ m : ℝ, ∃ (u : Pitch) (k : Keys p V u),
    m ≤ u.aperture ∧ Ensemble players R cap full k

def times := Events.pi fun i => (players i).time

variable [Finite ι] {players} {R : Subring (Log V)} {full : Prop}
  (hp : ∀ i, (p : End (V i)) = 0)
  (hc : IsClosed (R : Set (Log V)))

include hp hc

lemma Concert.low_time (h : Concert players R cap full)
    (B) : times players B ∈ R := by
  change (fun i => (players i).time B) ∈ R
  by_cases hb : MeasurableSet B
  · simp_rw [time_wheel _ hb]
    have sol : Solar (fun i => (players i).corona) R cap := by
      intro m
      obtain ⟨u,k,hu,h⟩ := h m
      exact ⟨u,k,hu,h.toRay,fun i => (h.resonates i).lights (hp i)⟩
    exact sol.wheel_mem (fun i => (players i).glow) hc _
  simp_rw [Events.not_measurable _ hb]
  exact zero_mem _

lemma Concert.low_note (h : Concert players R cap full) (hf : full)
    (a) : (fun i => (players i).note a) ∈ R := by
  have ht : times players (strip p) = 1 := funext fun i => (players i).range
  rw [← mul_one (fun i => (players i).note a)]
  refine patch_one ht (fun g => _ * g ∈ R) (by simp)
    (fun _ _ a b => by rw [mul_add]; exact add_mem a b) ?_
  intro x _
  obtain ⟨j,hj,-⟩ := Beat.big p x cap 0
  have hw := wave_pos p j x
  obtain ⟨b,hb,-⟩ := Beat.tune hw hw (lt_add_one _)
  obtain ⟨u,k,hu,e⟩ := h b.dst.snd
  obtain ⟨U,hU,hb'⟩ := hb.group hp e.resonates hj (b.fits hu)
  obtain ⟨c,rfl⟩ := (phi j).surjective a
  have sample : (fun i => b.sample (k i) c) ∈ R :=
    e.toRay.rack (mul_mem (e.tay _ hf) (e.shift (b.fits hu))) _
  refine ⟨U,hU,fun B mb hs => ?_⟩
  convert mul_mem sample (h.low_time hp hc B) using 1
  exact funext fun i => ((hb' B mb hs i).sample c).symm

end
end Actor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
