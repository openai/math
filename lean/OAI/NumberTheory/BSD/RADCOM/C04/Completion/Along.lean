module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Spiral
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Desc

/-!
# Slot objects and a criterion for arrows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

variable [W.FormComplete]

def cone (s : Seed W) (B : Box) (w : ℝ) : (s.stages B w).End :=
  Classical.choice ((s.stages B w).finish (s.stages_degree B w))

def S (s : Seed W) (B) (w) := (s.cone B w).Y
def leg (s : Seed W) (B) (w) := (s.cone B w).leg

@[wt] theorem bundle_S (s : Seed W) (B) (w) : W.Bundle (s.S B w) :=
  (s.cone B w).bundle

theorem d_S (s : Seed W) (B) (w) :
    W.d (s.S B w) = s.slope B * w + s.intercept B :=
  tendsto_nhds_unique (s.cone B w).lim (s.stages_degree B w)

variable {n : ℕ}

theorem leg_iso (l : s.Late B (σ w n)) :
    W.Isogeny (s.pad B w n).V (s.S B w) (s.leg B w n) :=
  (s.cone B w).iso l

@[wt] theorem src_leg (l : s.Late B (σ w n)) : (s.leg B w n).src = (s.pad B w n).V :=
  (leg_iso l).on.src

@[wt] theorem tgt_leg (l : s.Late B (σ w n)) : (s.leg B w n).tgt = s.S B w :=
  (leg_iso l).on.tgt

theorem leg_rise (l : s.Late B (σ w n)) :
    s.leg B w (n+1) ⊚ s.rise B w n = s.leg B w n :=
  (s.cone B w).sq l

theorem leg_local (l : s.Late B (σ w n)) (o : s.Other B p (σ w n)) :
    (W.place p).LocalIso (s.leg B w n) :=
  (s.cone B w).localIso_leg (W.place p) l fun _ le ↦
    rise_local (l.mono (σ_mono w le)) (o.mono (σ_mono w le))

omit [W.FormComplete] in
theorem ready (s : Seed W) (B) (w) : ∀ᶠ n in atTop, s.Late B (σ w n) :=
  (s.stages B w).ready

theorem r_S (s : Seed W) (B) (w) :
    W.r (s.S B w) = s.size B := by
  obtain ⟨n,l⟩ := (s.ready B w).exists
  rw [← (leg_iso l).r_eq,l.pad_reg.left.r_eq,l.rank]

/-- Arrow f is realized along a sequence of late lead arrows
(using the same lead on left and right projections). -/
structure Along (s : Seed W) (B : Box) (u : ℝ) (A : Box) (v : ℝ)
    (lead : ℕ → W.C.Arr) (f : W.C.Arr) : Prop where
  on : f :ₒ s.S B u ⟶ s.S A v
  stages : ∀ᶠ n in atTop, (lead n :ₒ s.U B (σ u n) ⟶ s.U A (σ v n)) ∧
    ∃ k : W.C.Arr, (k :ₒ (s.pad B u n).V ⟶ (s.pad A v n).V) ∧
      (s.pad A v n).l ⊚ k = lead n ⊚ (s.pad B u n).l ∧
      (s.pad A v n).r ⊚ k = lead n ⊚ (s.pad B u n).r ∧
      f ⊚ s.leg B u n = s.leg A v n ⊚ k

namespace Along
attribute [wt_fwd] on

theorem id (s : Seed W) (B) (u) :
    s.Along B u B u (fun n ↦ (s.U B (σ u n)).id) (s.S B u).id := by
  refine ⟨by wt,?_⟩
  filter_upwards [s.ready B u] with n l
  refine ⟨by wt,(s.pad B u n).V.id,by wt,?_,?_,?_⟩ <;> rwₒ [id_comp,comp_id]

theorem zero (s : Seed W) (B) (u) (A) (v) :
    s.Along B u A v (fun n ↦ (s.U B (σ u n)).zero (s.U A (σ v n)))
      ((s.S B u).zero (s.S A v)) := by
  refine ⟨by wt,?_⟩
  filter_upwards [s.ready B u,s.ready A v] with n lu lv
  refine ⟨by wt,(s.pad B u n).V.zero (s.pad A v n).V,by wt,?_,?_,?_⟩ <;>
    rwₒ [Arr.zero_comp,Arr.comp_zero] <;> wt

variable {L M : ℕ → W.C.Arr} {f g : W.C.Arr}

theorem comp (hg : s.Along A v D w M g) (hf : s.Along B u A v L f) :
    s.Along B u D w (fun n ↦ M n ⊚ L n) (g ⊚ f) := by
  refine ⟨by wt,?_⟩
  filter_upwards [hf.stages,hg.stages] with n hf hg
  obtain ⟨_,k,_,l,r,e⟩ := hf
  obtain ⟨_,j,_,l',r',e'⟩ := hg
  refine ⟨by wt,j ⊚ k,by wt,?_,?_,?_⟩
  · rw [← comp_assoc,l',comp_assoc,l,comp_assoc]
  · rw [← comp_assoc,r',comp_assoc,r,comp_assoc]
  · rw [comp_assoc,e,← comp_assoc,e',comp_assoc]

theorem unique (hf : s.Along B u A v L f) (hg : s.Along B u A v M g)
    (eq : L =ᶠ[atTop] M) :
    f = g := by
  obtain ⟨n,lu,lv,⟨_,k,_,l,_,e⟩,⟨_,j,_,l',_,e'⟩,he⟩ :=
    ((s.ready B u).and ((s.ready A v).and (hf.stages.and (hg.stages.and eq)))).exists
  refine isog_cancel (leg_iso lu) (s.bundle_S A v) hf.on hg.on ?_
  have : k = j := lv.pad_reg.left.mono.cancel (by wt) (by wt) (by rw [l,l',he])
  rw [e,e',this]

end Along
end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
