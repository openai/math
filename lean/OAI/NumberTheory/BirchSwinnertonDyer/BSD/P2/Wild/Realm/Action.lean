module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Flux

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

namespace Ray

open Flux (embed)

variable {s t : Ray A}

/-- The stride at time 1 (positive part if necessary). -/
def step (s : Ray A) : Stride A :=
  (Flux.nonneg_present (posPart_nonneg s.focus)).choose

lemma embed_step (s : Ray A) : embed s.step = s.focus⁺ :=
  (Flux.nonneg_present (posPart_nonneg _)).choose_spec.symm

lemma embed_step_of_nonneg (hs : 0 ≤ s) : embed s.step = s.focus :=
  (embed_step s).trans (posPart_eq_self.mpr (le_def.mp hs))

lemma step_charge (hs : 0 ≤ s) : s.step.charge = cost s := by
  rw [← Flux.charge_embed, embed_step_of_nonneg hs, cost_def]

lemma step_mono : Monotone (step (A := A)) := by
  intro s t h
  rw [← Flux.embed_le, embed_step, embed_step]
  exact sup_le_sup (le_def.mp h) le_rfl

lemma step_le_iff (ht : 0 ≤ t) : s.step ≤ t.step ↔ s ≤ t := by
  rw [← Flux.embed_le, embed_step, embed_step_of_nonneg ht, posPart_def, sup_le_iff,
    and_iff_left (show 0 ≤ t.focus from le_def.mp ht), le_def]

@[simp] lemma step_zero : (0 : Ray A).step = 0 :=
  Flux.embed_inj (by simp [embed_step])

lemma step_add (hs : 0 ≤ s) (ht : 0 ≤ t) : (s+t).step = s.step + t.step := by
  apply Flux.embed_inj
  rw [embed_step_of_nonneg (add_nonneg hs ht), focus_add, map_add,
    embed_step_of_nonneg hs, embed_step_of_nonneg ht]

lemma step_sup (s t : Ray A) : (s ⊔ t).step = s.step ⊔ t.step := by
  apply Flux.embed_inj
  simp only [Flux.embed_sup, embed_step, focus_sup, posPart_def]
  rw [sup_sup_sup_comm s.focus 0, sup_idem]

lemma step_inf (s t : Ray A) : (s ⊓ t).step = s.step ⊓ t.step := by
  apply Flux.embed_inj
  simp only [Flux.embed_inf, embed_step, focus_inf, posPart_def]
  rw [sup_inf_right]

lemma gap_step (s t : Ray A) :
    gap s.step.sub t.step.sub ≤ dist s t :=
  (Flux.gle_embed _ _).le.trans (by
    rw [embed_step, embed_step, ← isometry_focus.dist_eq s t]
    simpa using lipschitzWith_posPart.dist_le_mul s.focus t.focus)

/-- Construct a positive ray from a cost-linear monotone family. -/
lemma realize (f : ℝ → Stride A) (c : ℝ)
    (hm : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → f x ≤ f y)
    (hc : ∀ x, 0 ≤ x → (f x).charge = x * c)
    (hn : ∀ (n : ℕ) ⦃x⦄, 0 ≤ x → f (n • x) = n • f x) :
    ∃ s : Ray A, 0 ≤ s ∧ cost s = c ∧ ∀ x : ℝ, 0 ≤ x → (x • s).step = f x := by
  have pc := (f 1).charge_nonneg
  rw [hc _ zero_le_one, one_mul] at pc
  have hl : LipschitzWith ⟨c,pc⟩ (fun t => embed (f t⁺)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change _ ≤ c * _
    wlog h : y ≤ x generalizing x y
    · rw [dist_comm, dist_comm x]
      exact this _ _ (le_of_not_ge h)
    have he : y⁺ ≤ x⁺ := sup_le_sup h le_rfl
    have he' := Flux.embed_le.mpr (hm (posPart_nonneg _) he)
    rw [dist_eq_norm, Flux.norm_nonneg_eq (sub_nonneg.mpr he'), map_sub,
      Flux.charge_embed, Flux.charge_embed, hc _ (posPart_nonneg _),
      hc _ (posPart_nonneg _), ← sub_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ pc
    rw [← abs_of_nonneg (sub_nonneg.mpr he), ← Real.dist_eq]
    simpa using lipschitzWith_posPart.dist_le_mul x y
  obtain ⟨s,hs⟩ := of_half (fun t => embed (f t)) hl.continuous
    (fun n _ hx => by rw [hn n hx, map_nsmul])
  have p : 0 ≤ s := by
    rw [le_def, focus_zero, focus, hs _ zero_le_one]
    exact Flux.embed_nonneg _
  refine ⟨s, p, ?_, fun _ hx => Flux.embed_inj ?_⟩
  · rw [cost_def, focus, hs _ zero_le_one, Flux.charge_embed, hc _ zero_le_one, one_mul]
  · rw [embed_step_of_nonneg (smul_nonneg hx p), focus_smul, hs _ hx]

end Ray

section Action

variable [Bundle X] {a b c : Realm X}

def Closed (a : Realm X) := ∀ s, act s a = a ⊓ act s ⊤

lemma closed_orig {p : Subobject X} (hp : Saturated p) : Closed (orig p) := act_sat hp

lemma closed_top : Closed (⊤ : Realm X) := fun _ => (top_inf_eq _).symm

lemma Closed.inf (ha : Closed a) (hb : Closed b) : Closed (a ⊓ b) := by
  intro s
  rw [act_inf, ha, hb, inf_inf_inf_comm, inf_idem]

lemma Closed.inf_act (ha : Closed a) (s : Stride A) (b : Realm X) :
    a ⊓ act s b = act s (a ⊓ b) := by
  rw [act_inf, ha, inf_assoc, inf_eq_right.mpr (act_mono s le_top)]

lemma Closed.inf_act_of_le (ha : Closed a) (s : Stride A) (h : a ≤ b) :
    a ⊓ act s b = act s a := by rw [ha.inf_act, inf_eq_left.mpr h]

lemma gle_stride (s t : Stride A) (a : Realm X) :
    GLE (act s a) (act t a) (wt a * gap s.sub t.sub) := by
  constructor
  · rw [← inf_act, wt_act, wt_act]
  · rw [gap, ← inf_act, valn_act, valn_act, gap, ← Stride.sub_inf,
      Stride.charge, Stride.charge]
    exact le_of_eq (by ring)

lemma wt_band (h : a ≤ b) (s : Stride A) : wt (a ⊔ act s b) = wt b :=
  le_antisymm (wt_mono (sup_le h (act_le ..)))
    ((wt_act s b).symm.trans_le (wt_mono le_sup_right))

lemma Closed.valn_band (ha : Closed a) (h : a ≤ b) (s : Stride A) :
    valn (a ⊔ act s b) = valn b - (wt b - wt a) * s.charge := by
  have e := valn_modular a (act s b)
  rw [ha.inf_act_of_le s h, valn_act, valn_act] at e
  linarith

lemma Closed.band_sup (ha : Closed a) (h : a ≤ b) (s t : Stride A) :
    (a ⊔ act s b) ⊓ (a ⊔ act t b) = a ⊔ act (s ⊔ t) b := by
  symm
  have h₁ : a ⊔ act (s ⊔ t) b ≤ (a ⊔ act s b) ⊓ (a ⊔ act t b) := by
    rw [sup_act]
    exact le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)
  apply eq_of_valn h₁ (le_antisymm (wt_mono h₁) _) _
  · rw [wt_band h]
    exact (wt_mono inf_le_left).trans_eq (wt_band h _)
  · have e := valn_modular (a ⊔ act s b) (a ⊔ act t b)
    rw [sup_sup_sup_comm, sup_idem, ← Realm.inf_act, ha.valn_band h,
      ha.valn_band h, ha.valn_band h] at e
    rw [ha.valn_band h]
    apply le_of_eq
    linarith only [e, congrArg ((wt b - wt a) * ·) (Stride.charge_modular s t)]

lemma Closed.act_le_band (ha : Closed a) (h : a ≤ b) (p : wt a < wt b) (s t : Stride A) :
    act s b ≤ a ⊔ act t b ↔ t ≤ s := by
  refine ⟨fun k => ?_, fun le => (act_anti b le).trans le_sup_right⟩
  have e : a ⊔ act (s ⊔ t) b = a ⊔ act s b := by
    rw [← ha.band_sup h, inf_eq_left.mpr (sup_le le_sup_left k)]
  have ee := congrArg valn e
  rw [ha.valn_band h, ha.valn_band h, sub_right_inj] at ee
  have eq := Stride.eq_of_charge le_sup_left
    (mul_left_cancel₀ (sub_pos.mpr p).ne' ee).le
  exact sup_eq_left.mp eq.symm

variable {s t : Ray A}

/-- Shift by a ray (negative parts ignored). -/
def slide (s : Ray A) (a : Realm X) := act s.step a

lemma slide_mono (s : Ray A) : Monotone (slide (X := X) s) := act_mono _

lemma slide_anti (a : Realm X) (h : s ≤ t) : slide t a ≤ slide s a :=
  act_anti a (Ray.step_mono h)

lemma slide_le (s : Ray A) (a : Realm X) : slide s a ≤ a := act_le ..

lemma slide_zero (a : Realm X) : slide 0 a = a := by rw [slide, Ray.step_zero, act_zero]

lemma slide_sup (s : Ray A) (a b : Realm X) :
    slide s (a ⊔ b) = slide s a ⊔ slide s b := act_sup ..

lemma slide_inf (s : Ray A) (a b : Realm X) :
    slide s (a ⊓ b) = slide s a ⊓ slide s b := act_inf ..

lemma add_slide (hs : 0 ≤ s) (ht : 0 ≤ t) (a : Realm X) :
    slide (s+t) a = slide s (slide t a) := by
  rw [slide, add_comm, Ray.step_add ht hs, add_act]
  rfl

lemma sup_slide (s t : Ray A) (a : Realm X) :
    slide (s ⊔ t) a = slide s a ⊓ slide t a := by rw [slide, Ray.step_sup, sup_act]; rfl

lemma inf_slide (s t : Ray A) (a : Realm X) :
    slide (s ⊓ t) a = slide s a ⊔ slide t a := by rw [slide, Ray.step_inf, inf_act]; rfl

@[simp] lemma slide_le_slide (s : Ray A) : slide s a ≤ slide s b ↔ a ≤ b := act_le_act _

@[simp] lemma wt_slide (s : Ray A) (a : Realm X) : wt (slide s a) = wt a := wt_act ..

lemma valn_slide (hs : 0 ≤ s) (a : Realm X) :
    valn (slide s a) = valn a - wt a * cost s := by
  rw [slide, valn_act, Ray.step_charge hs]

lemma gle_slide (s : Ray A) {r : ℝ} : GLE (slide s a) (slide s b) r ↔ GLE a b r := gle_act _

lemma GLE.slide {r : ℝ} (h : GLE a b r) (s : Ray A) :
    GLE (slide s a) (slide s b) r := (gle_slide s).mpr h

lemma gle_slide_dist (s t : Ray A) (a : Realm X) :
    GLE (slide s a) (slide t a) (wt a * dist s t) :=
  (gle_stride ..).weaken (mul_le_mul_of_nonneg_left (Ray.gap_step ..) (wt_nonneg a))

lemma Closed.inf_slide (ha : Closed a) (s : Ray A) (b : Realm X) :
    a ⊓ slide s b = slide s (a ⊓ b) := ha.inf_act ..

lemma Closed.inf_slide_of_le (ha : Closed a) (s : Ray A) (h : a ≤ b) :
    a ⊓ slide s b = slide s a := ha.inf_act_of_le _ h

lemma Closed.slide_le_band (ha : Closed a) (h : a ≤ b) (p : wt a < wt b) (hs : 0 ≤ s) :
    slide s b ≤ a ⊔ slide t b ↔ t ≤ s :=
  (ha.act_le_band h p ..).trans (Ray.step_le_iff hs)

omit [Bundle X] in
lemma le_of_gap_lim {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (h : ∀ᶠ i in l, GLE a b (r i)) : a ≤ b := by
  refine le_of_gle fun ε he => ?_
  obtain ⟨_,h₁,h₂⟩ := (h.and (hr.eventually (ge_mem_nhds he))).exists
  exact h₁.weaken h₂

variable {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Ray A}

lemma slide_le_of_lim (hf : Tendsto f l (𝓝 s))
    (h : ∀ᶠ i in l, slide (f i) a ≤ b) :
    slide s a ≤ b := by
  apply le_of_gap_lim (r := fun i => wt a * dist s (f i)) (l := l)
  · simpa using ((tendsto_const_nhds (x := s)).dist hf).const_mul (wt a)
  · exact h.mono fun _ hi => (gle_slide_dist ..).mono le_rfl hi

lemma le_band_of_lim (hf : Tendsto f l (𝓝 s))
    (h : ∀ᶠ i in l, a ≤ b ⊔ slide (f i) c) :
    a ≤ b ⊔ slide s c := by
  apply le_of_gap_lim (r := fun i => wt c * dist (f i) s) (l := l)
  · simpa using (hf.dist (tendsto_const_nhds (x := s))).const_mul (wt c)
  · exact h.mono fun _ hi => ((gle_slide_dist ..).sup_left b).mono hi le_rfl

variable {g : ι → Stride A} {u : Stride A}

lemma gle_act_dist (s t : Stride A) (a : Realm X) :
    GLE (act s a) (act t a) (wt a * dist (Flux.embed s) (Flux.embed t)) :=
  (gle_stride ..).weaken
    (mul_le_mul_of_nonneg_left (Flux.gle_embed s t).le (wt_nonneg a))

lemma act_le_of_lim (hf : Tendsto (fun i => Flux.embed (g i)) l (𝓝 (Flux.embed u)))
    (h : ∀ᶠ i in l, act (g i) a ≤ b) :
    act u a ≤ b := by
  apply le_of_gap_lim (r := fun i => wt a * dist (Flux.embed u) (Flux.embed (g i))) (l := l)
  · simpa using ((tendsto_const_nhds (x := Flux.embed u)).dist hf).const_mul (wt a)
  · exact h.mono fun _ hi => (gle_act_dist ..).mono le_rfl hi

lemma le_sup_act_of_lim (hf : Tendsto (fun i => Flux.embed (g i)) l (𝓝 (Flux.embed u)))
    (h : ∀ᶠ i in l, a ≤ b ⊔ act (g i) c) :
    a ≤ b ⊔ act u c := by
  apply le_of_gap_lim (r := fun i => wt c * dist (Flux.embed (g i)) (Flux.embed u)) (l := l)
  · simpa using (hf.dist (tendsto_const_nhds (x := Flux.embed u))).const_mul (wt c)
  · exact h.mono fun _ hi => ((gle_act_dist ..).sup_left b).mono hi le_rfl

end Action

end Realm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
