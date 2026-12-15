module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadModel
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadRaise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

theorem Ctx.price_slide [Costs] {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Γ₀ Γ₁ Γm : Ctx L D} (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide t (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price ≤ (1 - t) • Γ₀.price + t • Γ₁.price := by
  simp only [price, e₀, e₁, ← Asymptotic.mk_const_mul, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono (by
    filter_upwards [h, Γ₀.sep, Γ₁.sep, Γm.sep] with i hi h₀ h₁ hm
    exact Costs.cost_slide _ hi ht h₀ h₁ hm)

private theorem mix_eq (t : ℝ) (x : Asymptotic u) :
    (1 - t) • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]

theorem Ctx.price_shift_mix [Costs] (Γ : Ctx L D)
    {t : ℝ} (h : c = (1-t) • a + t • b) :
    (Γ.shift (fun _ => c)).price =
      (1-t) • (Γ.shift (fun _ => a)).price + t • (Γ.shift (fun _ => b)).price := by
  simp only [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price), mix_eq]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

structure Blend (t : ℝ) (R₀ R₁ Rm : Read L A) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [ne : ∀ i, Nonempty (Y i)]
  B : ∀ i, Env (Y i)
  r₀ : Rig L X B
  r₁ : Rig L X B
  rm : Rig L X B
  h₀ : R₀.Models r₀
  h₁ : R₁.Models r₁
  hm : Rm.Models rm
  slide : ∀ᶠ i in u, Body.Slide t (r₀.b i) (r₁.b i) (rm.b i)
  fee : rm.fee = (1 - t) • r₀.fee + t • r₁.fee

attribute [instance] Blend.fin Blend.ne

def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Nonempty (Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)

variable [Costs] {x : ∀ i, D i → X i}

theorem Blend.eval (h : Blend t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  simp only [h.hm hx, h.h₀ hx, h.h₁ hx, smul_sub, sub_add_sub_comm, mix_eq, h.fee]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  refine Ctx.price_slide ht (by funext; simp) (by funext; simp) ?_
  exact h.slide.mono fun _ hi => (Body.Slide.refl _).add (hi.comap _)

theorem Interp.eval (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨S₀,S₁,Sm,⟨k⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  refine (hm hx).trans ?_
  have hk := (k.eval ht hx).trans (add_le_add
    (smul_le_smul_of_nonneg_left (h₀ hx) (sub_nonneg.mpr ht.2))
    (smul_le_smul_of_nonneg_left (h₁ hx) ht.1))
  rw [smul_add, smul_add, add_add_add_comm, mix_eq] at hk
  exact (add_le_add hk le_rfl).trans (by rw [add_assoc, ← map_add, add_halves])

theorem Blend.interp (h : Blend t R₀ R₁ Rm) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  have k : 0 ≤ Asymptotic.const u ε := Asymptotic.const_nonneg.mpr hε.le
  exact ⟨_,_,_,⟨h⟩,(ub_refl _).weaken k,(ub_refl _).weaken k,(ub_refl _).weaken k⟩

theorem blend_refl (t : ℝ) (R : Read L A) :
    Nonempty (Blend t R R R) := by
  cases R
  exact ⟨⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _,
    .of_forall fun _ => .refl _, (mix_eq ..).symm⟩⟩

theorem Blend.sup (h : Blend t R₀ R₁ Rm) (k : Blend t S₀ S₁ Sm) :
    Nonempty (Blend t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm)) := by
  refine ⟨⟨_, _, _, _, _, h.h₀.sup k.h₀, h.h₁.sup k.h₁, h.hm.sup k.hm, ?_, ?_⟩⟩
  · filter_upwards [h.slide, k.slide] with i hi ki
    exact (hi.comap _).add (ki.comap _)
  · rw [Rig.join_fee, Rig.join_fee, Rig.join_fee, smul_add, smul_add, h.fee, k.fee]
    exact add_add_add_comm ..

theorem Interp.cost (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost :=
  h.eval ht (Ctx.assigns_base ..)

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm := by
  intro ε hε
  obtain ⟨_,_,_,k,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, k, k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

theorem Interp.le_sup (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm ≤ R₀ ⊔ R₁ := by
  apply le_of_eval
  intro D _ _ Γ x hx he
  have h₀ := (Ctx.eval_mono hx le_sup_left).trans he.le
  have h₁ := (Ctx.eval_mono hx le_sup_right).trans he.le
  exact (h.eval ht hx).trans (add_nonpos
    (smul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h₀)
    (smul_nonpos_of_nonneg_of_nonpos ht.1 h₁))

theorem interp_refl (t : ℝ) (R : Read L A) : Interp t R R R :=
  (blend_refl t R).some.interp

theorem Interp.sup (h : Interp t R₀ R₁ Rm) (k : Interp t S₀ S₁ Sm) :
    Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) := by
  intro ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,⟨bk⟩,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bh.sup bk, h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t (⊥ : Read L A)
  | @insert j d hj ih =>
    simp only [Finset.sup_insert]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem Interp.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Interp t R₀ R₁ Rm)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    Interp t (R₀.comap f : Read L B) (R₁.comap f) (Rm.comap f) := by
  intro ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h ε hε
  refine ⟨_,_,_, ?_, h₀.comap hf, h₁.comap hf, hm.comap hf⟩
  exact ⟨⟨_, _, _, _, _, bh.h₀.comap hf, bh.h₁.comap hf, bh.hm.comap hf,
    bh.slide.mono (fun _ hi => hi.comap _), bh.fee⟩⟩

omit [Costs] in
theorem interp_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  obtain ⟨_,_,_,k,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,bk,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bk, k₀.trans h₀, k₁.trans h₁, hm.trans km⟩

section
variable {R S : Read L A} {b c bm : ∀ i, Body (L.lab i) (X i)}

theorem interp_of_slide
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, Body.Slide t (b i) (c i) (bm i)) :
    Interp t R S Rm := by
  exact Blend.interp ⟨_, _, _, _, _, models_basic.mpr h, models_basic.mpr k,
    models_basic.mpr hm, he.mono (fun _ hi => hi.comap _), by simp⟩

end

theorem interp_tap (f : ∀ i, X i → Y i) (h : c = (1 - t) • a + t • b) :
    Interp t (tap a f : Read L A) (tap b f) (tap c f) := by
  subst c
  exact interp_of_slide (realizes_tap ..) (realizes_tap ..) (realizes_tap ..)
    (.of_forall fun _ => Body.slide_tap ..)

theorem interp_ticket_shift (p : ProbeRequest L X) (h : c = (1 - t) • a + t • b) :
    Interp t (mk A (p.shift (fun _ => a))) (mk A (p.shift (fun _ => b)))
      (mk A (p.shift (fun _ => c))) := by
  refine Blend.interp ⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _, ?_, ?_⟩
  · subst c
    exact .of_forall fun i => ((Body.Slide.refl (p.P.b i)).shift a b).comap _
  · simp only [Rig.ticket_fee, ProbeRequest.shift, Raw.seed_shift]
    exact Ctx.price_shift_mix _ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
