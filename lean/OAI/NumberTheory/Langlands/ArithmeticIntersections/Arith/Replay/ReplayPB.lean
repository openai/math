module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplayGen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplayRoof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Bundle pullback descends
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay

open scoped Ac Topology Swing
open Filter Stalks

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {R : I → Arith}
  {T L W D : Arith} {s : Map T L} {s' : Map W D}


variable {u : ALim U R s} {v : ALim (pool U V) (raws R J) s'}

local notation "Λ" => stream U V

namespace Tape

variable (p : Tape u v)

theorem deg (X) :
    ∀ᶠ σ in Λ, Bundle.deg (p.pb X σ) = Bundle.deg (v.b X) := by
  filter_upwards [passes_lim (v.deg (UISeq.ui X)), p.b_eq.iso_ae X] with σ h ⟨e⟩
  refine tendsto_nhds_unique (u.deg (UISeq.ui (p.b X σ))) <|
    h.congr' (.of_forall fun i => ?_)
  exact ((R i).deg_iso ((R i).obj.iso ((Ac.eval _ i).iso e))).symm

theorem tilt (X) (x) :
    ∀ᶠ σ in Λ, Bundle.tiltSup (p.pb X σ) [] x = Bundle.tiltSup (v.b X) [] x := by
  filter_upwards [passes_lim (tilt_lim v X x), p.b_eq.iso_ae X] with σ h ⟨e⟩
  refine tendsto_nhds_unique (tilt_lim u (p.b X σ) x) <|
    h.congr' (.of_forall fun i => ?_)
  exact Bundle.tiltSup_iso _ _ ((R i).obj.iso ((Ac.eval _ i).iso e)) [] x

private theorem reflection {A B : T.B} (f : Mor A B) (d : Bundle.deg A = Bundle.deg B)
    (k : ((T.genT ⋙ₜ s.gT).map f).IsIso) : f.IsIso := by
  have i : (T.gen.map f).IsIso := s.faithfulG.of_map_isIso k
  have m : (T.obj.map f).Monic := (Bundle.monic_map_iff A B _).mp i.monic
  exact T.isIso_of_deg m (T.rank_iso ((Bundle.iso A).trans (i.iso.trans (Bundle.iso B).symm)))
    (le_of_eq d.symm)

private theorem reflection' {X Y : Fixed Λ T.B} {f : Mor X Y}
    (d : ∀ᶠ σ in Λ, Bundle.deg (X σ) = Bundle.deg (Y σ))
    (k : ((act Λ (T.genT ⋙ₜ s.gT)).map f).IsIso) : f.IsIso := by
  cases f using morElim
  exact isIso_mk.mpr ((d.and (isIso_mk.mp k)).mono fun _ a => reflection _ a.1 a.2)

theorem invert {X Y} (f : Mor X Y) (i : (v.b.map f).IsIso) : (p.pb.map f).IsIso := by
  apply reflection' (s := s)
  · filter_upwards [p.deg X, p.deg Y] with σ a b
    exact a.trans ((W.deg_iso (W.obj.iso i.iso)).trans b.symm)
  · exact p.pb_square.symm.invert (f := f)
      ((W.genT ⋙ₜ p.wideG).map_isIso i)


private theorem unroll_short {X Y Z : Fixed Λ (UISeq u.closed)} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA ((act Λ (read u.closed)).map f) ((act Λ (read u.closed)).map g)) :
    ShortExactA ((act Λ (u.b ⋙ₜ T.objT)).map f) ((act Λ (u.b ⋙ₜ T.objT)).map g) := by
  cases f using morElim; cases g using morElim
  exact short_mk.mpr ((short_mk.mp h).mono fun _ a => pass_short u a)

theorem pb_short {X Y Z} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA ((read v.closed).map f) ((read v.closed).map g)) :
    ShortExactA ((p.pb ⋙ₜ act Λ T.objT).map f) ((p.pb ⋙ₜ act Λ T.objT).map g) := by
  unfold pb
  rw [TFun.seq_assoc, act_seq]
  apply unroll_short (u := u) (f := p.b.map f) (g := p.b.map g)
  rw [read, ← act_seq]
  apply (p.b_eq.symm.post (act Λ (objπ R))).short (f := f) (g := g)
  exact short_mk.mpr (.of_forall fun σ =>
    (ShortExactA.pi_iff ..).mpr fun i => (ShortExactA.pi_iff ..).mp h (atSec σ i))

/-- Bundle functor factoring playback on sequences. -/
structure Play where
  F : TFun W.B (Fixed Λ T.B)
  cell : F ⋙ₜ act Λ (T.genT ⋙ₜ s.gT) ≋ₜ W.genT ⋙ₜ p.wideG
  law : v.b ⋙ₜ F ≋ₜ p.pb


theorem play : Nonempty p.Play := by
  obtain ⟨F,h,k⟩ := (roofs v).factor
    (Stalks.faithful fun _ => T.faithful_gen.seq s.faithfulG) p.pb_square p.invert
  exact ⟨F,h,k⟩

namespace Play

variable {p} (P : p.Play)

theorem short {X Y Z} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA (W.obj.map f) (W.obj.map g)) :
    ShortExactA ((P.F ⋙ₜ act Λ T.objT).map f) ((P.F ⋙ₜ act Λ T.objT).map g) :=
  check_short v
    (fun k => (P.law.symm.post (act Λ T.objT)).short (p.pb_short k)) h

theorem stats (A : W.B) (x) :
    ∀ᶠ σ in Λ, Bundle.deg (P.F A σ) = Bundle.deg A ∧
      Bundle.tiltSup (P.F A σ) [] x = Bundle.tiltSup A [] x := by
  obtain ⟨X,⟨e⟩⟩ := v.cover A
  filter_upwards [P.law.iso_ae X, iso_ae (P.F.iso e), p.deg X, p.tilt X x]
    with σ ⟨i⟩ ⟨j⟩ d t
  let k := T.obj.iso (i.symm.trans j)
  exact ⟨(T.deg_iso k).symm.trans (d.trans (W.deg_iso (W.obj.iso e))),
    (Bundle.tiltSup_iso _ _ k [] x).trans
      (t.trans (Bundle.tiltSup_iso _ _ (W.obj.iso e) [] x).symm)⟩

/-- Repeated input recovers the original limiting bundle as a constant germ. -/
theorem echo_law :
    echo u.closed v.closed ⋙ₜ v.b ⋙ₜ P.F ≋ₜ u.b ⋙ₜ constant Λ T.B := by
  refine (P.law.pre _).trans ?_
  rw [pb, ← TFun.seq_assoc]
  refine (p.echoEq.post _).trans ?_
  rw [constant_act]

end Play
end Tape
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay
