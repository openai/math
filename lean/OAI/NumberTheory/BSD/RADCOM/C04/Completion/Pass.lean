module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Build
public import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate

/-!
# Local transfer to slot arrows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

variable [W.FormComplete]

theorem Along.local_transfer {L : ℕ → W.C.Arr} {f} (h : s.Along B u A v L f)
    (hp : p ∈ s.P) {P : W.C.Arr → Prop}
    (pre : ∀ {g i : W.C.Arr}, (W.place p).LocalIso i → i.tgt = g.src → (P (g ⊚ i) ↔ P g))
    (post : ∀ {g j : W.C.Arr}, (W.place p).LocalIso j → g.tgt = j.src → (P (j ⊚ g) ↔ P g))
    (lead : ∀ᶠ n in atTop, P (L n)) : P f := by
  have ou := (tendsto_σ u).eventually (s.other B hp)
  have ov := (tendsto_σ v).eventually (s.other A hp)
  obtain ⟨n,lu,lv,o,t,⟨on,k,hk,l,r,e⟩,ok⟩ :=
    ((s.ready B u).and ((s.ready A v).and (ou.and (ov.and (h.stages.and lead))))).exists
  rwₒ [← pre (leg_local lu o) _, e, post (leg_local lv t)]
  by_cases ne : p = s.a
  · subst p
    rwₒ [← post (right_local lv) _,r, pre (right_local lu)]
    exact ok
  · rwₒ [← post (left_local lv t ne) _,l, pre (left_local lu o ne)]
    exact ok

theorem rf_other (s : Seed W) (B) (hp : p ∈ s.P) (hq : q ∈ s.P) (ne : p ≠ q) (le : u ≤ v) :
    (W.place p).LocalIso ((s.rf.slot B).rad q u v) := by
  intro d hd
  apply (s.along_rad B q u v).local_transfer hp (P := fun g ↦ ((W.place p).redArr d g).Iso)
  · intro g i iso mid
    rwₒ [Place.redArr_comp,(iso d hd).iso_comp_iff_left]
  · intro g j iso mid
    rwₒ [Place.redArr_comp,(iso d hd).iso_comp_iff_right]
  · filter_upwards [(tendsto_σ u).eventually (s.other B hp)] with n o
    exact o.iso hq ne le_rfl ((σ_le ..).mpr le) d hd

theorem rf_lower (s : Seed W) (B : Box) (hp : p ∈ s.P) (le : u ≤ v) :
    (W.place p).Vanishes (B.lowDepth p (v-u)) ((s.rf.slot B).rad p u v) := by
  have hd := B.lowDepth_nonneg p (v-u)
  apply (s.along_rad ..).local_transfer hp (P := (W.place p).Vanishes _)
  · intro g i iso mid
    exact ⟨fun z ↦ z.of_epi mid (iso _ hd).epi,fun z ↦ z.pre mid⟩
  · intro g j iso mid
    exact ⟨fun z ↦ z.of_mono mid (iso _ hd).mono,fun z ↦ z.post mid⟩
  · filter_upwards [(tendsto_σ u).eventually (s.lower B hp (sub_nonneg.mpr le))] with n z
    rwa [show σ u n + (v-u) = σ v n by unfold σ; ring] at z

@[simp] theorem σ_zero (u) : σ u 0 = u := by simp [σ]
@[simp] theorem τ_zero (u) : τ u 0 = u := by simp [τ]

theorem eval_zero (l : s.Late B (σ u 0)) :
    s.rf.eval B u = s.leg B u 0 ⊚ s.ask B u 0 :=
  (s.feed_eval B u).unique (feed_ask l) (EventuallyEq.refl _ _)

omit [W.FormComplete] in
theorem left_zero (l : s.Late B (σ u 0)) :
    (s.pad B u 0).l ⊚ s.ask B u 0 = s.π B u := by
  rwₒ [(ask_spec l).left, σ_zero, s.h.tape.rad_self s.ha, comp_id]

theorem evalKer (lu : s.Late B u) : s.rf.evalKer B u = s.K B u := by
  have l : s.Late B (σ u 0) := by simpa
  have := ask_spec l
  rwₒ [Table.evalKer, eval_zero l, W.η.arr_compT, (leg_iso l).generic.mono.ker_comp,
    ← l.pad_reg.left.generic.mono.ker_comp, ← W.η.arr_compT,left_zero l,
    ker_eta_π lu.toGood]

theorem red_ker (lu : s.Late B u) (ou : s.Other B p u) {d} (hd : 0 ≤ d) :
    ((W.place p).redArr d (s.rf.eval B u)).ker = (W.place p).spec d (s.T.obj u) (s.K B u) := by
  have l : s.Late B (σ u 0) := by simpa
  have o : s.Other B p (σ u 0) := by simpa
  have iso : (W.place p).LocalIso (s.pad B u 0).l := by
    apply l.pad_reg.local_left
    rw [σ_zero,τ_zero,s.rad_self B s.ha]
    exact .of_iso _ (by wt)
  have := ask_spec l
  rwₒ [eval_zero l, Place.redArr_comp, (leg_local l o d hd).mono.ker_comp,
    ← (iso d hd).mono.ker_comp, ← Place.redArr_comp,left_zero l,ker_red_π lu.toGood hd]

theorem rf_crossing (s : Seed W) (hp : p ∈ s.P) {d : ℝ} (hd : 0 ≤ d)
    (align : Box.Aligned p d B A) :
    ∀ᶠ w in atTop, ((W.place p).redArr d (s.rf.eval B w)).ker ≤
      ((W.place p).redArr d (s.rf.eval A w)).ker := by
  filter_upwards [s.late B,s.other B hp,s.late A,s.other A hp,s.h.crossing hp hd align]
    with w l o l' o' h
  rw [red_ker l o hd,red_ker l' o' hd]
  exact h

theorem rf_full (s : Seed W) (B) : Tendsto (s.rf.defect B) atTop (𝓝 0) := by
  rw [← sub_self (s.intercept B)]
  apply (tendsto_const_nhds.sub (s.tendsto_offset B)).congr'
  filter_upwards [s.late B] with u l
  change s.intercept B - s.offset B u = W.d (s.S B u) + W.deg (s.T.obj u) (s.rf.evalKer B u)
  rw [offset,s.d_S,evalKer l,U,l.reg.d_post,(s.h.tape.neutral u).eq]
  ring

theorem rf_period_late (s : Seed W) (hp : p ∈ s.P) {ι : Type} [Finite ι]
    {Y : ι → Box} {h : ℝ} (part : Box.Period p h Y) :
    ∀ᶠ w in atTop, (W.place p).LocalEpi (s.rf.joint Y w) := by
  apply eventually_localEpi_period s.laws.valid s.h hp _ part
  intro B
  filter_upwards [s.late B,s.other B hp] with w l o
  exact ⟨s.bundle_S B w,s.r_S B w,red_ker l o zero_le_one⟩

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
