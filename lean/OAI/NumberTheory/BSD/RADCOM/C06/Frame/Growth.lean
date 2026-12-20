module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Slope

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology
variable {T : Tower} {C : Sheet} {F G : Frame T C} {Ω : Set Pos}
  {X : HMat ℕ → C.Cut} {u : HMat ℕ} {U V : C.Cut} {f : C.Arr}

variable {c : Set ℕ} {v w : HMat ℕ} {p q : Finset Pos} {n : ℕ} {t : ℝ}


/-- Repeating a probe n times. The individual copies used can vary arbitrarily,
as long as they are test-equivalent to the model probe. -/
inductive Repetition (T : Tower) (C : Sheet) [C.Linear KB] [C.Length]
    (Ω : Set Pos) (u : HMat ℕ) : ℕ → Finset Pos → HMat ℕ → Prop where
  | zero : Repetition T C Ω u 0 ∅ 0
  | cons {m : ℕ} {q' p' : Finset Pos} {z y}
      (tail : Repetition T C Ω u m q' z)
      (hp : (↑p' : Set Pos) ⊆ Ω) (hok : Ok p' y)
      (hd : Disjoint p' q')
      (he : ∀ H : Frame T C, H.Ready Ω → H.r y = H.r u) :
      Repetition T C Ω u (m+1) (p' ∪ q') (y+z)

section

variable [C.Linear KB] [C.Length]

lemma Repetition.sub (h : Repetition T C Ω u n p v) : (↑p : Set Pos) ⊆ Ω := by
  induction h with
  | zero => simp
  | cons _ hp _ _ _ ih => exact union_sub hp ih

lemma Repetition.ok (h : Repetition T C Ω u n p v) : Ok p v := by
  induction h with
  | zero => exact .zero
  | cons _ _ hok hd _ ih => exact hok.add ih hd

lemma Repetition.good (h : Repetition T C Ω u n p v) : Good Ω v := h.ok.good h.sub

lemma Repetition.mono (h : Repetition T C Ω u n p v) {Ω'} (hΩ : Ω ⊆ Ω') :
    Repetition T C Ω' u n p v := by
  induction h with
  | zero => exact .zero
  | cons _ hp hok hd he ih =>
    exact .cons ih (hp.trans hΩ) hok hd (fun H hH => he H (hH.mono hΩ))

lemma exists_repetition (hu : Good (cloud c) u) (n : ℕ) :
    ∃ p v, Repetition T C (cloud c) u n p v := by
  induction n with
  | zero => exact ⟨_, _, .zero⟩
  | succ n ih =>
    obtain ⟨q,v,h⟩ := ih
    obtain ⟨p,hp,hu⟩ := hu
    obtain ⟨g,hg,hd⟩ := fresh_shift hp q
    exact ⟨_, _, .cons h hg.image_sub (hu.shift hg) hd
      (fun _ hH => hH.r_shift hp hg hu)⟩

def Slow (F : Frame T C) (Ω : Set Pos) (u : HMat ℕ) (t : ℝ) : Prop :=
  ∃ K : ℝ, ∀ ⦃n p v⦄, Repetition T C Ω u n p v → F.r v ≤ t^n * K

lemma Slow.of_le (h : G.Slow Ω u t) (hle : ∀ w, Good Ω w → F.r w ≤ G.r w) :
    F.Slow Ω u t :=
  h.imp fun _ hh _ _ _ hr => (hle _ hr.good).trans (hh hr)

end

/-! ### Propagation of bounds -/

section

variable [C.Linear KB] [C.Length] {P : Frame T C → Prop}

omit [C.Linear KB] in
lemma Fresh.zero {a} (h : F.Fresh Ω p u G a) : G.r 0 = a * F.r u := by
  simpa using h (q := ∅) (by simp) (by simp) Ok.zero

private lemma upper_bound (ht : 0 ≤ t)
    (hbound : ∀ F : Frame T C, F.Ready Ω → P F → F.r u ≤ t * F.r 0)
    (hfresh : ∀ F : Frame T C, F.Ready Ω → P F →
      ∀ ⦃p : Finset Pos⦄, (↑p : Set Pos) ⊆ Ω → ∀ ⦃y⦄, Ok p y →
      ∃ (G : Frame T C) (a : ℝ), G.Ready Ω ∧ 0 < a ∧ F.Fresh Ω p y G a ∧ P G)
    (hf : F.Ready Ω) (h : P F) : F.Slow Ω u t := by
  refine ⟨F.r 0, ?_⟩
  intro m p' v' hr
  induction hr generalizing F with
  | zero => simp
  | @cons k _ _ z _ tail hp hok hd he ih =>
    obtain ⟨G,a,hg,ha,hfr,h'⟩ := hfresh F hf h hp hok
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_iff_right₀ ha).mp ?_
    rw [← hfr tail.sub hd tail.ok]
    refine (ih hg h').trans ?_
    rw [hfr.zero, he F hf, mul_left_comm a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbound F hf h) ha.le) (pow_nonneg ht _)

end

variable [T.Laws] [Pen.Laws] [C.Ab] [C.Linear KB] [C.Tensor]
  [C.Length] [C.Complete] [Laws T C]

namespace Ready

variable (hf : F.Ready (cloud c)) (hu : Good (cloud c) u)
include hf hu

lemma slow_of_high_bot (ht : 0 ≤ t) (h : F.high (cloud c) u t = ⊥) :
    F.Slow (cloud c) u t := by
  refine upper_bound (P := fun H => H.high (cloud c) u t = ⊥)
    ht (fun _ hh => hh.high_bot_le hu) ?_ hf h
  intro H hh he _ hp _ hok
  obtain ⟨G,a,hg,ha,hfr,hdet⟩ := Laws.fresh_mono hh hp hok
  refine ⟨_,_,hg,ha,hfr,hdet _ (hg.high_lifts hu t).le ?_⟩
  intro f hfg
  have hm := hfg.map_high hg hh hu t
  rw [he, Arr.map_le_iff_le_comap (by rw [hfg.on.src]; exact (hg.high_lifts hu t).le),
    Arr.comap_bot] at hm
  exact hm

lemma slow_of_low_full (ht : 0 ≤ t) (h : F.low (cloud c) u t = F.full 0) :
    F.Slow (cloud c) u t := by
  refine upper_bound (P := fun H => H.low (cloud c) u t = H.full 0)
    ht (fun _ hh => hh.low_full_le hu) ?_ hf h
  intro H hh he _ hp _ hok
  obtain ⟨G,a,hg,ha,hfr,hgen⟩ := Laws.fresh_epi hh hp hok
  refine ⟨_,_,hg,ha,hfr,hgen _ (hg.low_lifts hu t).le ?_⟩
  intro f hfg
  have hm := hfg.map_low hh hg hu t
  rwa [he, Arr.map_full hfg.on.src] at hm

lemma high_full_bound (ht : 0 ≤ t) (h : F.high (cloud c) u t = F.full 0)
    (hr : Repetition T C (cloud c) u n p v) :
    t^n * F.r 0 ≤ F.r v := by
  induction hr generalizing F with
  | zero => simp
  | cons tail hp hok hd he ih =>
    obtain ⟨G,a,hg,ha,hfr,hgen⟩ := Laws.fresh_epi hf hp hok
    have h' : G.high (cloud c) u t = G.full 0 := by
      refine hgen _ (hg.high_lifts hu t).le ?_
      intro f hfg
      have hm := hfg.map_high hf hg hu t
      rwa [h, Arr.map_full hfg.on.src] at hm
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_iff_right₀ ha).mp ?_
    rw [← hfr tail.sub hd tail.ok]
    refine le_trans ?_ (ih hg h')
    rw [hfr.zero, he F hf, mul_left_comm a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf.high_full_le hu h) ha.le) (pow_nonneg ht _)

lemma high_bound (ht : 0 ≤ t) (hr : Repetition T C (cloud c) u n p v) :
    t^n * len (F.high (cloud c) u t) ≤ F.r v := by
  obtain ⟨Z,hz,h0⟩ := hf.high_lifts hu t
  have hg := hz.sub hf
  have he := hz.incl.ent.high_eq_full_of_im hg hf hu (Ob.mono_incl ..)
    ((hz.im_incl .zero).trans h0)
  have h := hg.high_full_bound hu ht he hr
  rw [hz.r_sub .zero, hz.r_sub hr.good, h0] at h
  exact h.trans (len_mono (hz.le hr.good))

lemma high_bot_iff (ht : 0 ≤ t) :
    F.high (cloud c) u t = ⊥ ↔ F.Slow (cloud c) u t := by
  refine ⟨hf.slow_of_high_bot hu ht, ?_⟩
  rintro ⟨K,hK⟩
  refine tendsto_nhds_unique_of_eventuallyEq (hf.high_right hu) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  have hpos := ht.trans_lt hs
  have hl : Tendsto (fun n : ℕ => (t/s)^n * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht hpos.le)
      ((div_lt_one hpos).mpr hs)).mul_const K
  apply Cut.len_eq_zero.mp
  refine le_antisymm (ge_of_tendsto' hl fun m => ?_) (Cut.len_nonneg _)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (pow_pos hpos _)]
  obtain ⟨_,_,hr⟩ := exists_repetition (T := T) (C := C) hu m
  exact (hf.high_bound hu hpos.le hr).trans (hK hr)

end Ready

/-! ### Exactness -/

namespace Ent

variable (h : F.Ent (cloud c) G f) (hf : F.Ready (cloud c)) (hg : G.Ready (cloud c))
  (hu : Good (cloud c) u)
include h hf hg hu

lemma high_vanish (he : f.Epi) (ht : 0 ≤ t) (hle : F.high (cloud c) u t ≤ f.ker) :
    G.high (cloud c) u t = ⊥ := by
  obtain ⟨Z,hz,h0⟩ := hf.high_lifts hu t
  have hq := hz.quot hf
  have hs := hq.slow_of_high_bot hu ht
    (hz.proj.ent.high_eq_bot_of_ker hf hq hu (Ob.epi_proj ..) ((hz.ker_proj .zero).trans h0))
  exact (hg.high_bot_iff hu ht).mpr (hs.of_le (fun _ => h.r_le_quot hf hg he hz
    (h0.trans_le hle)))

lemma map_high_epi (he : f.Epi) (s : ℝ) :
    f.map (F.high (cloud c) u s) = G.high (cloud c) u s := by
  rcases lt_or_ge s 0 with hs|hs
  · rw [hf.high_of_neg hu hs, hg.high_of_neg hu hs, Arr.map_full h.on.src, he.im, h.on.tgt]
  apply (h.map_high hf hg hu s).antisymm
  obtain ⟨Z,hz,h0⟩ := h.map_lifts hf hg (hf.high_lifts hu s)
  have hq := hz.quot hg
  have hm := hz.proj.ent.map_high hg hq hu s
  have mid := h.on.tgt.trans hz.proj.ent.on.src.symm
  have hv : (G.quot Z).high (cloud c) u s = ⊥ := by
    refine (hz.proj.ent.comp h).high_vanish hf hq hu ((Ob.epi_proj ..).comp he mid) hs ?_
    rw [Arr.ker_comp mid, hz.ker_proj .zero, h0]
    exact (Arr.map_le_iff_le_comap (by rw [h.on.src]; exact (hf.high_lifts hu s).le)).mp le_rfl
  rwa [hv, Arr.map_le_iff_le_comap (by
    rw [hz.proj.ent.on.src]; exact (hg.high_lifts hu s).le),
    Arr.comap_bot, hz.ker_proj .zero, h0] at hm

end Ent

namespace Flat

variable (hx : F.Flat (cloud c) X) (hf : F.Ready (cloud c)) (hu : Good (cloud c) u)
include hx hf hu

lemma len_high_quot (s) :
    len ((F.quot X).high (cloud c) u s) = OAI.NumberTheory.HeckeWeil.AR.gap (F.high (cloud c) u s) (X 0) := by
  rw [← hx.proj.ent.map_high_epi hf (hx.quot hf) hu (Ob.epi_proj ..)]
  exact Ob.len_map_proj (hx.le .zero) (hf.high_lifts hu s).le

lemma len_high_sub_le (s) :
    len ((F.sub X).high (cloud c) u s) ≤ len (F.high (cloud c) u s ⊓ X 0) := by
  have hm : (F.incl X 0).Mono := Ob.mono_incl ..
  have hg := hx.sub hf
  rw [← hm.len_map (by rw [hx.incl.ent.on.src]; exact (hg.high_lifts hu s).le)]
  exact len_mono (le_inf (hx.incl.ent.map_high hg hf hu s)
    ((Arr.map_le_im ..).trans_eq (hx.im_incl .zero)))

lemma slope_add :
    (F.sub X).slope (cloud c) u + (F.quot X).slope (cloud c) u = F.slope (cloud c) u := by
  have hg := hx.sub hf
  have hq := hx.quot hf
  apply SLaw.TailLE.eq
  · rw [SLaw.tailLE_iff_Ioi]
    intro s
    rw [SLaw.μ_add, measureReal_add_apply, hg.slope_tail hu, hq.slope_tail hu,
      hf.slope_tail hu, hx.len_high_quot hf hu, gap_eq]
    linarith only [hx.len_high_sub_le hf hu s]
  · rw [SLaw.mass_add, hg.slope_mass hu, hq.slope_mass hu, hf.slope_mass hu,
      hx.r_sub .zero, hx.r_quot .zero, add_sub_cancel]
  · rw [SLaw.moment_add, hg.slope_moment hu, hq.slope_moment hu, hf.slope_moment hu,
      hx.r_sub hu, hx.r_quot hu, add_sub_cancel]

lemma len_high_sub (s) :
    len ((F.sub X).high (cloud c) u s) = len (F.high (cloud c) u s ⊓ X 0) := by
  have h := hf.slope_tail hu s
  rw [← hx.slope_add hf hu, SLaw.μ_add, measureReal_add_apply, (hx.sub hf).slope_tail hu,
    (hx.quot hf).slope_tail hu, hx.len_high_quot hf hu, gap_eq] at h
  linarith only [h]

end Flat

namespace Ready

variable (hf : F.Ready (cloud c)) (hu : Good (cloud c) u)
include hf hu

lemma disjoint (s : ℝ) : Disjoint (F.high (cloud c) u s) (F.low (cloud c) u s) := by
  rcases lt_or_ge s 0 with hs|hs
  · simp [hf.low_of_neg hu hs]
  obtain ⟨Z,hz,h0⟩ := hf.low_lifts hu s
  have hg := hz.sub hf
  have hv := (hg.high_bot_iff hu hs).mpr (hg.slow_of_low_full hu hs
    (hz.incl.ent.low_eq_full_of_im hg hf hu (Ob.mono_incl ..) ((hz.im_incl .zero).trans h0)))
  rw [← h0, disjoint_iff, ← Cut.len_eq_zero, ← hz.len_high_sub hf hu, hv]
  simp

private lemma len_sup (s : ℝ) :
    len (F.high (cloud c) u s ⊔ F.low (cloud c) u s) =
      len (F.high (cloud c) u s) + len (F.low (cloud c) u s) := by
  rw [← len_val, (hf.disjoint hu s).eq_bot]
  simp

lemma slope_eq_low : F.slope (cloud c) u = F.lowSlope (cloud c) u := by
  apply SLaw.TailLE.eq
  · rw [SLaw.tailLE_iff_Ioi]
    intro s
    rw [hf.slope_tail hu, hf.lowSlope_tail hu, le_sub_iff_add_le, ← hf.len_sup hu]
    exact len_mono (sup_le (hf.high_lifts hu s).le (hf.low_lifts hu s).le)
  · rw [hf.slope_mass hu, hf.lowSlope_mass hu]
  · rw [hf.slope_moment hu, hf.lowSlope_moment hu]

lemma high_sup_low (s : ℝ) : F.high (cloud c) u s ⊔ F.low (cloud c) u s = F.full 0 := by
  by_contra h
  have hlt := strictMono_len (lt_of_le_of_ne
    (sup_le (hf.high_lifts hu s).le (hf.low_lifts hu s).le) h)
  rw [hf.len_sup hu, ← hf.slope_tail hu, hf.slope_eq_low hu,
    hf.lowSlope_tail hu, sub_add_cancel] at hlt
  exact lt_irrefl _ hlt

end Ready


/-- Canonical splitter. -/
def splitter (F : Frame T C) (Ω : Set Pos) (u : HMat ℕ) (s : ℝ) : C.Arr :=
  (F.obj 0).project (F.high Ω u s) (F.low Ω u s)

namespace Ready

variable (hf : F.Ready (cloud c)) (hu : Good (cloud c) u)
include hf hu

lemma projector (s) :
    (F.splitter (cloud c) u s).ProjOn (F.obj 0) (F.high (cloud c) u s) :=
  Ob.projOn_project (hf.disjoint hu s) (hf.high_sup_low hu s)

lemma ker_splitter (s) : (F.splitter (cloud c) u s).ker = F.low (cloud c) u s :=
  Ob.ker_project (hf.disjoint hu s) (hf.high_sup_low hu s)

lemma ent_splitter (s) : F.Ent (cloud c) F (F.splitter (cloud c) u s) :=
  (hf.high_lifts hu s).project (hf.low_lifts hu s) hf
    (hf.disjoint hu s) (hf.high_sup_low hu s)

end Ready

lemma Ent.splitter_comm (h : F.Ent (cloud c) G f)
    (hf : F.Ready (cloud c)) (hg : G.Ready (cloud c)) (hu : Good (cloud c) u) (s) :
    f ⊚ F.splitter (cloud c) u s = G.splitter (cloud c) u s ⊚ f := by
  rw [(hf.projector hu s).intertwine_iff (hg.projector hu s).toProj h.on,
    (hf.projector hu s).im, (hg.projector hu s).im, hf.ker_splitter hu, hg.ker_splitter hu]
  exact ⟨h.map_high hf hg hu s, h.map_low hf hg hu s⟩

lemma Ready.splitter_comp (hf : F.Ready (cloud c)) (hu : Good (cloud c) u) (s t) :
    F.splitter (cloud c) u s ⊚ F.splitter (cloud c) u t =
      F.splitter (cloud c) u (max s t) := by
  rcases le_total s t with h|h
  · rw [max_eq_right h]
    exact (hf.projector hu s).absorb (hf.projector hu t) (hf.high_anti hu h)
  · rw [max_eq_left h, (hf.ent_splitter hu s).splitter_comm hf hf hu t]
    exact (hf.projector hu t).absorb (hf.projector hu s) (hf.high_anti hu h)

end OAI.NumberTheory.BSD.RADCOM.SF.Frame
