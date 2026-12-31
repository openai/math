module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Codes
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap

/-!
# Strengths and leases for the pricing menu
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Brush

variable {t : Brush T (T.reg · a)} {u : Brush T (T.plus · a)} {o v : Bool} {M : ℝ}
  (run : T.Running)
include run

theorem Warm.fresh (h : t.Warm M) : t.Fresh M := by
  obtain ⟨ι,inst,s,hs,rfl,f⟩ := h
  intro i g
  obtain ⟨φ,onto,add,e⟩ := f i g
  rw [e, ← run.rate_wire i]
  exact Piping.single (B := T.wire i ι) _ hs (combine φ add) onto

theorem Bare.fresh (h : t.Bare o) : t.Fresh 1 := by
  intro i g
  obtain ⟨p,-,f,e⟩ := h.code i
  rw [e, ← run.rate_block i]
  exact f.piping g

theorem Launch.fresh (h : u.Launch o) : u.Fresh 1 := by
  intro i g
  obtain ⟨p,-,f,e⟩ := h.code i
  rw [e, ← run.rate_block i]
  exact f.piping g

theorem Masked.fresh (h : t.Masked o v M) : t.Fresh M := by
  intro i g
  obtain ⟨ι,inst,p,ν,rfl,-,onto,e⟩ := h.code i
  rw [e, ← run.rate_stack i]
  exact (p.full_shade onto).piping g

theorem Probe.fresh (h : u.Probe o v) : u.Fresh 1 := by
  intro i g
  obtain ⟨p,-,e⟩ := h.code i
  let p' : T.Ribbon i (T.reg i a) (T.tile i) := p.pre (AddMonoidHom.fst _ _)
  rw [e g]
  have k := p'.full_shade (ν := AddMonoidHom.id _) Function.surjective_id
  have := k.piping g
  rw [run.rate_block] at this
  exact this

end Brush

namespace Edit

open Analysis.Langlands

variable {t : Brush T (T.reg · a)} {M : ℝ} {u : unitInterval} {f : Age B.C.base.G}

structure Safe (q : Edit T a) : Prop where
  valid : q.Valid
  axis i g : Tone.Chime (T.reg i a) (q.axis i g)
  rel i g : Tone.Chime (T.reg i a) (q.rel i g)
  priv j i g : Tone.Chime (T.plus i a) (q.priv j i g)

theorem safe_axis (h : t.Fresh M) : (single u t 0 0).Safe where
  valid := valid_axis h.strength.limited
  axis i g := (h i g).toChime
  rel _ _ := .zero
  priv j := Empty.elim j

theorem safe_zero : (0 : Edit T a).Safe where
  valid := valid_zero
  axis _ _ := .zero
  rel _ _ := .zero
  priv j := Empty.elim j

theorem safe_rel (hf : 0 ≤ f) (sf : Surface.Short f) (h : t.Fresh M) :
    (single 0 0 f t).Safe where
  valid := valid_rel hf sf h.strength.limited
  axis _ _ := .zero
  rel i g := (h i g).toChime
  priv j := Empty.elim j

theorem Drill.safe {q : Edit T a} (h : q.Drill) (run : T.Running)
    (hp : ∀ j, (q.priv j).Fresh 1) : q.Safe := by
  obtain ⟨M,t⟩ := h.axis
  have ht := t.fresh run
  refine ⟨⟨⟨_,ht.strength.limited⟩,?_,?_,fun j i g => (hp j i g).nonneg,?_,?_,?_⟩,
    fun i g => (ht i g).toChime, ?_,fun j i g => (hp j i g).toChime⟩
  · rw [h.quiet]; exact ⟨_, Brush.limited_zero⟩
  · intro j; rw [h.speed]; simpa only [Real.sqrt_one] using (hp j).strength.limited
  · rintro (_|j)
    · rw [slotAge,h.vacant]
    · exact (h.patch j).nonneg
  · rintro (_|j)
    · rw [slotAge,h.vacant]; exact zero_short
    · exact (h.patch j).short
  · rintro (_|j) (_|k) ne
    · exact (ne rfl).elim
    · rw [slotAge,h.vacant,inf_eq_left]; exact (h.patch k).nonneg
    · rw [slotAge,slotAge,h.vacant,inf_eq_right]; exact (h.patch j).nonneg
    · exact h.apart (mt (congrArg some) ne)
  · rw [h.quiet]; exact fun _ _ => .zero

end Edit
end OAI.NumberTheory.Langlands.BlochKato.SR
