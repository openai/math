module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Song

/-!
# Internal additive actions

A family of additive maps acts on literal list systems for any pair of
scripts such that all source germs map into the target script.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool}
open Stage

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
variable {S S' : Script V} {T : Script W}

/-- Internal additive map. -/
structure Pipe (V W : Type) [AddCommGroup V] [AddCommGroup W] where
  hom : ℕ → V →+ W

namespace Pipe

variable (p : Pipe V W)

def fn (n : ℕ) : V → W := p.hom n

def act : Gm V →+ Gm W :=
  AddMonoidHom.mk' (send U.ultra p.fn) (by
    intro x y
    refine Germ.inductionOn₂ x y ?_
    intro x y
    exact Germ.coe_eq.mpr (.of_forall fun n => map_add (p.hom n) ..))

lemma act_coe (x : ℕ → V) : p.act x = ↑(fun n => p.hom n (x n)) := rfl

def im (S : Script V) : Script W := S.map p.act

def null (S : Script V) : Script V := S ⊓ p.act.ker

lemma sends {x} (hx : x ∈ S) : p.act x ∈ p.im S := ⟨_,hx,rfl⟩

lemma sends_iff : p.im S ≤ T ↔ ∀ x ∈ S, p.act x ∈ T :=
  ⟨fun h _ hx => h (p.sends hx), by rintro h _ ⟨x,hx,rfl⟩; exact h x hx⟩

lemma im_mono (h : S ≤ S') : p.im S ≤ p.im S' :=
  p.sends_iff.mpr fun _ hx => p.sends (h hx)

lemma null_le : p.null S ≤ S := inf_le_left

lemma tuned_im (h : Tuned g S) : Tuned g (p.im S) :=
  ⟨h.tame.image omega_free p.fn,h.small.image p.fn⟩

lemma tuned_null (h : Tuned g S) : Tuned g (p.null S) :=
  ⟨h.tame.inter ((nested_singleton 0).preimage p.fn), h.small.sub p.null_le⟩

lemma cost_exact (h : Tuned g S) :
    cost g S = cost g (p.null S) + cost g (p.im S) :=
  price_exact omega_free h.tame h.small (f := p.fn) (fun _ _ _ _ => map_sub p.act ..)

lemma ok (g : ℕ) : VoiceOK g p.fn :=
  voice_hom (.of_forall fun n => map_add (p.hom n))

def tune (g : ℕ) (h : p.im S ≤ T) : Tune (song g S) (song g T) :=
  enter ((p.ok g).tune.comp (out g S)) fun _ z => by
    obtain ⟨x,hx,hs⟩ := sung z
    exact ⟨alter p.fn x, fun a => h (p.sends (hx a)),
      ((p.ok g).sing x).symm.trans (congrArg _ hs)⟩

lemma tune_sung (h : p.im S ≤ T) {z : song g S i} {x : VecRun i V}
    (hs : sing g x = (out g S).atI z) :
    sing g (alter p.fn x) = (out g T).atI ((p.tune g h).atI z) :=
  ((p.ok g).sing x).symm.trans (congrArg _ hs)

lemma tune_rise (g : ℕ) (e : S ≤ S') (h : p.im S' ≤ T) :
    (p.tune g h).comp (rise g e) =
      (rise g ((p.im_mono e).trans h)).comp (p.tune g le_rfl) := rfl

lemma tune_null (g : ℕ) (h : p.im S ≤ T) :
    (p.tune g h).comp (rise g p.null_le) = 0 := by
  refine Tune.ext fun i z => out_mono i ?_
  obtain ⟨x,hx,hs⟩ := sung z
  change (out g T).atI ((p.tune g h).atI ((rise g p.null_le).atI z)) = (out g T).atI 0
  rw [← p.tune_sung h hs, map_zero, ← map_zero (sing g)]
  exact sound_congr (fun a => (hx a).2)

lemma tune_exact (h : p.im S ≤ T) {z : song g S i}
    (hz : (p.tune g h).atI z = 0) :
    ∃ y, (rise g (p.null_le (S := S))).atI y = z := by
  obtain ⟨x,hx,hs⟩ := sung z
  let b := alter p.fn x
  have hb : Low g b := sing_null.mp (by unfold b; rw [p.tune_sung h hs, hz, map_zero])
  let r : Reach i i := fun n a => Function.invFun (b n) (b n a)
  have hr (n a) : b n (r n a) = b n a := Function.invFun_eq ⟨_,rfl⟩
  have hlow : Low g (follow r x) := hb.post fun n t => x n (Function.invFun (b n) t)
  have hv : Valid (p.null S) (x - follow r x) := by
    intro a
    refine ⟨S.sub_mem (hx a) ((hx.follow r) a), ?_⟩
    change p.act (sound x a - sound (follow r x) a) = 0
    rw [map_sub, sub_eq_zero]
    exact Germ.coe_eq.mpr (.of_forall fun _ => (hr ..).symm)
  obtain ⟨y,hy⟩ := hv.enters g
  refine ⟨y,out_mono i ?_⟩
  change (out g (p.null S)).atI y = _
  rw [← hy,map_sub,sing_null.mpr hlow,sub_zero,hs]

lemma tune_epi (hs : Tuned g S) : (p.tune g (S := S) le_rfl).Epi := by
  intro i z
  obtain ⟨y,hy,hy'⟩ := sung z
  obtain ⟨r,hr⟩ := hs.tame.sections omega_free (f := p.fn) (valid_iff.mp hy)
  rw [sound_range] at hr
  have hv : Valid S (alter r y) := fun a => (hr _ ⟨a,rfl⟩).1
  obtain ⟨w,hw⟩ := hv.enters g
  refine ⟨w, out_mono i ?_⟩
  rw [← p.tune_sung _ hw, ← hy']
  exact sound_congr fun a => (hr _ ⟨a,rfl⟩).2

end Pipe

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
