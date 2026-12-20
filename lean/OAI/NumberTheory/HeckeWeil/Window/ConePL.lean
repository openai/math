module

public import OAI.NumberTheory.HeckeWeil.Window.Folding
public import OAI.NumberTheory.HeckeWeil.Window.Cone
public import OAI.NumberTheory.HeckeWeil.Window.DirectionLemmas

/-!
# PL calculus on the folded momentum cone
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor Prism

namespace ConePL

variable {f g : Heat}

lemma congr (hf : ConePL f) (h : ∀ x ∈ cone cell, g x = f x) : ConePL g := by
  obtain ⟨_, i, j⟩ := hf
  exact ⟨_, i, fun x hx => (h x hx).trans (j x hx)⟩

lemma const (t : ℝ) : ConePL (fun _ => t) :=
  ⟨_, pl_const _, fun _ _ => rfl⟩

lemma zero : ConePL 0 := const 0

lemma fst : ConePL Prod.fst := ⟨_, pl_coord 1, fun _ _ => rfl⟩

lemma snd : ConePL Prod.snd := ⟨_, pl_coord 0, fun _ _ => rfl⟩

lemma add (hf : ConePL f) (hg : ConePL g) : ConePL (f + g) := by
  obtain ⟨_, a, b⟩ := hf; obtain ⟨_, c, d⟩ := hg
  exact ⟨_, a.add c, fun x hx => congrArg₂ _ (b x hx) (d x hx)⟩

lemma smul (hf : ConePL f) (t : ℝ) : ConePL (t • f) := by
  obtain ⟨_, a, b⟩ := hf
  exact ⟨_, a.smul t, fun x hx => congrArg (t • ·) (b x hx)⟩

lemma neg (hf : ConePL f) : ConePL (-f) := by simpa using hf.smul (-1)

lemma sub (hf : ConePL f) (hg : ConePL g) : ConePL (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma sup (hf : ConePL f) (hg : ConePL g) : ConePL (f ⊔ g) := by
  obtain ⟨_, a, b⟩ := hf; obtain ⟨_, c, d⟩ := hg
  exact ⟨_, a.sup c, fun x hx => congrArg₂ max (b x hx) (d x hx)⟩

lemma inf (hf : ConePL f) (hg : ConePL g) : ConePL (f ⊓ g) := by
  obtain ⟨_, a, b⟩ := hf; obtain ⟨_, c, d⟩ := hg
  exact ⟨_, a.inf c, fun x hx => congrArg₂ min (b x hx) (d x hx)⟩

lemma abs (hf : ConePL f) : ConePL (fun x => |f x|) := hf.sup hf.neg

lemma distance (x : ℝ × ℝ) : ConePL (fun z => dist z x) :=
  ((fst.sub (const x.1)).abs.sup (snd.sub (const x.2)).abs)

lemma affine (a b c : ℝ) : ConePL (fun z => a * z.1 + b * z.2 + c) :=
  ((fst.smul a).add (snd.smul b)).add (const c)

lemma comp {g : ℝ → ℝ} (hf : ConePL f) (hg : IsPL g) : ConePL (fun z => g (f z)) := by
  obtain ⟨_, a, b⟩ := hf
  exact ⟨_, pl_comp hg a, fun x hx => congrArg _ (b x hx)⟩

lemma comp₂ {h : Heat} (hf : ConePL f) (hg : ConePL g)
    (hh : ConePL h) (hm : ∀ x ∈ cone cell, (f x, g x) ∈ cone cell) :
    ConePL (fun x => h (f x, g x)) := by
  obtain ⟨_, a, b⟩ := hf
  obtain ⟨_, c, d⟩ := hg
  obtain ⟨_, e, p⟩ := hh
  refine ⟨_, pl_plane e c a, fun x hx => (p _ (hm x hx)).trans ?_⟩
  rw [b x hx, d x hx]

lemma scale (hf : ConePL f) {c : ℝ} (hc : 0 ≤ c) : ConePL (fun x => f (c • x)) :=
  comp₂ (fst.smul c) (snd.smul c) hf (fun _ => smul_mem_cone hc)

lemma lipschitz (hf : ConePL f) : ∃ L, LipschitzOnWith L f (cone cell) := by
  let i : ℝ × ℝ →L[ℝ] Plane :=
    LinearMap.toContinuousLinearMap {
      toFun := fun x => !₂[x.2, x.1]
      map_add' := by intros; ext j; fin_cases j <;> rfl
      map_smul' := by intros; ext j; fin_cases j <;> rfl
    }
  obtain ⟨_, a, b⟩ := hf
  obtain ⟨_, h⟩ := a.exists_lipschitz
  exact ⟨_, fun x hx y hy => by rw [b x hx, b y hy]; exact h.comp i.lipschitzWith x y⟩

lemma continuousOn (hf : ConePL f) : ContinuousOn f (cone cell) :=
  hf.lipschitz.choose_spec.continuousOn

lemma sup' {ι : Type*} {s : Finset ι} (hne : s.Nonempty) {F : ι → Heat}
    (h : ∀ i ∈ s, ConePL (F i)) : ConePL (s.sup' hne F) :=
  Finset.sup'_induction _ _ (fun _ h _ => h.sup) h

lemma inf' {ι : Type*} {s : Finset ι} (hne : s.Nonempty) {F : ι → Heat}
    (h : ∀ i ∈ s, ConePL (F i)) : ConePL (s.inf' hne F) :=
  Finset.inf'_induction _ _ (fun _ h _ => h.inf) h

lemma induction {P : Heat → Prop} (hf : ConePL f)
    (ha : ∀ a b c, P (fun z => a * z.1 + b * z.2 + c))
    (hs : ∀ f g, P f → P g → P (f ⊔ g))
    (hi : ∀ f g, P f → P g → P (f ⊓ g))
    (hc : ∀ f g, P f → (∀ x ∈ cone cell, g x = f x) → P g) : P f := by
  obtain ⟨f', hf', h⟩ := hf
  refine hc (fun z => f' !₂[z.2, z.1]) f ?_ h
  clear h
  induction hf' with
  | pair p =>
    convert ha (p.site 1) (p.site 0) p.b using 1
    funext x
    simp [Pair.apply_def, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  | sup _ _ i j => exact hs _ _ i j
  | inf _ _ i j => exact hi _ _ i j

/-! ## Profile operations preserving PL energy -/

lemma e_zero : ConePL (energy 0) :=
  zero.congr (fun _ _ => by simp [energy])

lemma e_const (c : ℝ) : ConePL (energy (fun _ => c)) :=
  (fst.smul c).congr (fun _ _ => mul_comm ..)

lemma e_sup (hf : ConePL (energy f)) (hg : ConePL (energy g)) :
    ConePL (energy (f ⊔ g)) :=
  (hf.sup hg).congr (fun _ hz => energy_sup f g hz)

lemma e_inf (hf : ConePL (energy f)) (hg : ConePL (energy g)) :
    ConePL (energy (f ⊓ g)) :=
  (hf.inf hg).congr (fun _ hz => energy_inf f g hz)

lemma e_smul (hf : ConePL (energy f)) (c : ℝ) : ConePL (energy (c • f)) := by
  rw [energy_smul]; exact hf.smul _

lemma e_add (hf : ConePL (energy f)) (hg : ConePL (energy g)) :
    ConePL (energy (f + g)) :=
  (hf.add hg).congr (fun _ _ => mul_add ..)

lemma e_sub (hf : ConePL (energy f)) (hg : ConePL (energy g)) :
    ConePL (energy (f - g)) :=
  (hf.sub hg).congr (fun _ _ => mul_sub ..)

lemma e_move (hf : ConePL (energy f)) (a : ℝ) : ConePL (energy (move a f)) := by
  refine ((hf.scale (Real.exp_pos a).le).smul (Real.exp a)⁻¹).congr (fun x hx => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← energy_move (Real.exp_pos a) _ hx, Real.log_exp,
    inv_mul_cancel_left₀ (Real.exp_pos a).ne']

lemma below (hf : ConePL (energy f)) (a : ℝ) : ConePL (energy (below a f)) :=
  hf.e_inf (e_const _)

lemma above (hf : ConePL (energy f)) (a : ℝ) : ConePL (energy (above a f)) :=
  (hf.e_sub (e_const a)).e_sup e_zero

lemma lose (hf : ConePL (energy f)) {k} (hk : 0 ≤ k) : ConePL (energy (lose k f)) :=
  ((hf.sub (const k)).sup zero).congr (fun _ hz => energy_lose hk f hz)

lemma heat (hf : ConePL f) (h0 : f 0 = 0) : ConePL (energy (heat f)) :=
  hf.congr (fun _ hz => energy_heat h0 hz)

lemma continuous_temp (hf : ConePL (energy f)) : ContinuousOn f region := by
  rw [← heat_energy f]
  exact (Real.continuous_exp.comp continuous_fst).continuousOn.mul
    (hf.continuousOn.comp continuous_radialPt.continuousOn (fun _ => radialPt_mem))

end ConePL
end OAI.NumberTheory.HeckeWeil.Win.Phys
