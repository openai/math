module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Delight.WeatherColor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Sawdust
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
open _root_.Filter _root_.Topology

structure Smooth (v : Vesper l y) (i : Sigil) (n : ℕ) : Prop where
  ok : v.Singing i.1.col
  cheap : Cheap (needle i)
  clear (x : v.Placing {i.1.slot}) (al : x.Allows {i} n) (z s) :
    ((x.pose z).songs v.base.sched i.1 (by simp) (needle i) s).Clear

variable [HaveTrajectory] {I : Type} {U : UFrame I} {f : Face} {v : I → Vesper l y} {fits P}

lemma Delight.smooth (h : Delight U f v fits P)
    {b : Badge} (hb : b.col ∈ f) {zoom : I → ℕ}
    (big : BigMicro U (fun i => needle (b,zoom i))) (n : ℕ) :
    ∀ᶠ i in U.f, (v i).Smooth (b,zoom i) n := by
  obtain ⟨B,color⟩ := h.singing hb
  obtain ⟨D,comp,cubes⟩ := Slot.cubes_levels S.okLie n
  obtain ⟨C,-,hC⟩ := l.heights.site_bound B n comp
  filter_upwards [color, cheap big, (Slot.coarse_lift big).eventually (eventually_ge_atTop C),
    (Slot.side_lower big b.chip).eventually cubes] with i col low coarse c
  refine ⟨col.1,low,fun x al z s r => ?_⟩
  let site := (x.pose z).site (v i).base.sched b (by simp)
  have ht := ((x.models_pose z).tier n).mp al.1
  have pair := ht ⟨b.slot,by simp⟩
  have label : site.label ∈ D :=
    c _ (al.2 (b,zoom i) (by simp)) _ pair.label
  exact ⟨l.kinematics.song_sane site (subset_closure col.1.2) ..,
    Traj.Bounded.mono (hC site (pair.bound _) label col.2 ..) coarse⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
