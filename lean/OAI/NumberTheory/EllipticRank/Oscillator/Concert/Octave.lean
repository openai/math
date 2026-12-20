module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Leaf

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open HChannel

theorem rightPen_uniform : hUniform rightPen := by standardize; exact Uniform.snd.comp Uniform.fst

namespace Booking

variable {P R T : Type} [Finite P] [Nonempty P] [Finite R] [Nonempty R]
variable [Finite T] [Nonempty T]

theorem ink_pair {f g : R → T} (h : Uniform f) (j : Uniform g) (z : Indep f g)
    (K L : Channel P) :
    Models (fun x => (ink f K x, ink g L x)) (K.prod L)
      (Nat.card K.Out/(Nat.card T:ℝ) + Nat.card L.Out/(Nat.card T:ℝ)) := by
  refine ⟨_,⟨Factors.refl _,Factors.refl _⟩,(unif P).avg_le (fun x => ?_)⟩
  have i : Indep (fun b => ink f K (x,b)) (fun b => ink g L (x,b)) :=
    z.of (fun _ _ e => congrArg ((K.k x).sample) e)
      (fun _ _ e => congrArg ((L.k x).sample) e)
  change (law fun b => (ink f K (x,b), ink g L (x,b))).tv ((K.k x).prod (L.k x)) ≤ _
  rw [show law _ = _ from i]
  exact (Prob.tv_prod ..).trans (add_le_add (cost h K x) (cost j L x))

end Booking

@[internal] def octave (K L : PipeKey E) : Draw E (out K ×ᵢ out L) :=
  joint (pen leftPen K) (pen rightPen L)

variable {K L : PipeKey E}

theorem octave_named (k : Tuneful K) (l : Tuneful L) : Named (octave K L) := by
  brief [k.name,l.name]

theorem octave_models : Models (octave K L) (prod K L) (fee K + fee L) := by
  have a := leftPen_uniform; have b := rightPen_uniform
  standardize with a b
  exact Booking.ink_pair a b
    (Indep.fst_snd.of (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e)) ..

theorem out_pair (k : Tuneful K) (l : Tuneful L) : songS.Mod (info (out K ×ᵢ out L)) := by
  rw [← show out (prod K L) = (out K ×ᵢ out L) by standardize; rfl]
  exact (k.prod l).gentle

theorem songH {P : Obj.{0}} [p : HFinite P] [n : Nonempty P] [f : HFinite B]
    (m : songS.Mod (info B)) (X : P ⟶ᵢ B) : hH X ≤ Q 922 := by
  have : hH X ≤ info B := by standardize with p n f; exact H_le_log_card _
  trop

namespace Console
variable [Oven V] (c : Console E V)

theorem octave_sample (k : Tuneful K) (l : Tuneful L) :
    (c.sample (octave K L)).Near sampleS (c.leaf (prod K L)) :=
  c.model_near ((octave_named k l).mono normal_wide) (k.prod l) octave_models
    (by trop [k.gentle.fee,l.gentle.fee])

theorem octave_play (k : Tuneful K) (l : Tuneful L) :
    (c.play snip (samples (octave K L))).Near snipS (c.leaf (prod K L)) :=
  (c.sampled ((octave_named k l).mono normal_wide) (songH (out_pair k l) _)).trans
    (by trop [c.octave_sample k l])
