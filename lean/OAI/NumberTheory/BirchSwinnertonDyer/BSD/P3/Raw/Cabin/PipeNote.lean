module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LowerNote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dissolve

/-!
# Phasewise coefficient column on the band
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite _root_.MeasureTheory MeasureTheory
open scoped _root_.Matrix

namespace BSD.P3.Raw.Cabin
open P4 Surf Common.Hodge

variable {C : Context}

abbrev pipeTune (b : Cabin C) (a : Spokes) (p n) (A : Primary) (c : ℝ)
    (x : A.obj.ι → Spume p n) : b.Tune p n a 1 (A.pitch c) :=
  fun t => (b.radio p n).feather A c (b.anchor p n a t) x

lemma pluck_pipeTune (b : Cabin C) (a p n A c x) : Pluck (b.pipeTune a p n A c x) :=
  fun _ r => (b.radio p n).res_feather _ _ _ r _

namespace Covers

variable {b : Cabin C} {D : Sheet C} {a : Spokes}
variable (h : b.Covers D a) (p : Nat.Primes) (n : ℕ)
variable (A : Primary) (c : ℝ)

def pipeNote :
    (A.obj.ι → Spume p n) →+ (cord D a 1 p n ⟶ cord D a (A.pitch c) p n) :=
  let f := b.pluck_pipeTune a p n A c
  let t := fun x => Pluck.tunes (f x) h
  AddMonoidHom.mk' (fun x => Pluck.cordMap (f x) h) fun x y =>
    (t _).unique ((t x).add (t y)) fun _ => map_add _ _ _

lemma tunes_pipeNote (x) :
    h.Tunes (b.pipeTune a p n A c x) (h.pipeNote p n A c x) :=
  Pluck.tunes (b.pluck_pipeTune a p n A c x) h

lemma pipe_ae {x y : A.obj.ι → Spume p n}
    (e : ∀ᵐ θ : Phase p, ∀ i, x i θ = y i θ) :
    h.pipeNote p n A c x = h.pipeNote p n A c y :=
  (h.tunes_pipeNote ..).unique (h.tunes_pipeNote ..) fun _ =>
    (b.radio p n).feather_ae _ _ _ fun _ => e.mono fun _ h => h _

lemma pipe_raise {d : ℝ} (le : c ≤ d) (x) :
    h.pipeNote p n A c x ≫ patch D D a a A c d p n =
      h.pipeNote p n A d (((A.obj.localRep p).phaseTau c d).map (Mist.red p n) *ᵥ x) :=
  ((h.tunes_pipeNote ..).comp (h.raise_tunes _ _ _ le)).unique (h.tunes_pipeNote ..)
    fun _ => (b.radio p n).raise_feather _ _ le _

lemma pipe_capstan (k) (x) :
    h.pipeNote p n A c x ≫ (h.capstan p n (A.pitch c) k).hom =
      h.pipeNote p n A c ((Mist.red p n (Mist.z p ^ k)) • x) :=
  ((h.tunes_pipeNote ..).comp (h.capstan_tunes ..)).unique (h.tunes_pipeNote ..)
    fun _ => by
      rw [winchTune, Sense.brume_lather]
      exact ((b.radio p n).feather_smul ..).symm

private lemma tints_pipe (b : Cabin C) (a) (u : A.obj.ι → Mist p) (t) :
    (b.radio p n).Tints (b.dock a)
      (b.pipeTune a p n A c (Mist.red p n ∘ u) t)
      ((A.printAt (b.dock a) c).putVec none (Brume.ofMist p ∘ u)) := by
  unfold pipeTune
  erw [← (b.radio p n).puff_mist A _ c u]
  exact (b.radio p n).tints_puff _ _ _ _ _

variable {n}
lemma pipe_drip (x) {m} (u : op n ⟶ op m) :
    h.pipeNote p n A c x ≫ drip D a _ p u =
      drip D a 1 p u ≫ h.pipeNote p m A c
        (SimpleFunc.mapRingHom (WInt.reduce (leOfHom u.unop)) ∘ x) := by
  obtain ⟨y,rfl⟩ := (Mist.red_surjective p n).comp_left x
  rw [show SimpleFunc.mapRingHom (WInt.reduce (leOfHom u.unop)) ∘ (Mist.red p n ∘ y) =
    Mist.red p m ∘ y from funext fun _ => Mist.reduce_red ..]
  exact (h.tunes_pipeNote ..).drip_tints u (h.tunes_pipeNote ..)
    (tints_pipe _ _ _ _ _ _ y) (tints_pipe _ _ _ _ _ _ y)

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
