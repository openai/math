module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ticket

/-! List exposures and the quadratic currency rule. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var Matrix

variable {M : ModeAlg} {w : Tree}

namespace Currency

/-- Cost function in the designated currency. -/
def Legal (a : Ticket M w → ℝ) : Prop := a ∈ Currency M w

variable {a b : Ticket M w → ℝ}

theorem Legal.add (h : Legal a) (k : Legal b) : Legal (a+b) := Submodule.add_mem _ h k

theorem Legal.sub (h : Legal a) (k : Legal b) : Legal (a-b) := Submodule.sub_mem _ h k

theorem mk {a : Ticket M w → ℝ} (g : M.Sq w.channel →ₗ[ℝ] ℝ)
    (h : ∀ t, a t = g t.point) : Legal a :=
  ⟨g, funext fun t => (h t).symm⟩

theorem Legal.exists (ha : Legal a) :
    ∃ g : M.Sq w.channel →ₗ[ℝ] ℝ, ∀ t, a t = g t.point := by
  obtain ⟨g,rfl⟩ := ha
  exact ⟨g,fun _ => rfl⟩

theorem Legal.sum (ha : Legal a) (p xs) :
    a ⟨p,xs⟩ = (xs.map (fun x => a (.hit p x))).sum := by
  obtain ⟨g, h⟩ := ha.exists
  simp [h, Ticket.point, Ticket.hit, map_list_sum, Function.comp_def]

theorem Legal.append (ha : Legal a) (p xs ys) :
    a ⟨p,xs ++ ys⟩ = a ⟨p,xs⟩ + a ⟨p,ys⟩ := by rw [ha.sum,ha.sum p xs,ha.sum p ys]; simp


def dyad (M : ModeAlg) (ι : Type) :
    LinearMap.BilinMap ℝ (M.Probe ι) (M.Sq ι) :=
  LinearMap.mk₂ ℝ M.dyad
    (by intros; apply Matrix.ext; intro i j; simp [ModeAlg.dyad, add_mul])
    (by intros; apply Matrix.ext; intro i j; simp [ModeAlg.dyad])
    (by intros; apply Matrix.ext; intro i j; simp [ModeAlg.dyad, mul_add])
    (by intros; apply Matrix.ext; intro i j; simp [ModeAlg.dyad])

def quad {ι} (g : M.Sq ι →ₗ[ℝ] ℝ) : QuadraticForm ℝ (M.Probe ι) :=
  LinearMap.BilinMap.toQuadraticMap ((dyad M ι).compr₂ g)

theorem Legal.quadratic (ha : Legal a) :
    ∃ Q : QuadraticForm ℝ (M.Probe w.channel), ∀ p x,
      a (.hit p x) = Q (Phase.probe p x) := by
  obtain ⟨g,h⟩ := ha.exists
  refine ⟨quad g, fun p x => ?_⟩
  change _ = g (M.square _)
  simpa [Ticket.hit,Ticket.point] using h (.hit p x)

theorem Legal.at_phase (ha : Legal a) (p) :
    ∃ Q : QuadraticForm ℝ (w.channel → ℝ), ∀ x, a (.hit p x) = Q x := by
  obtain ⟨Q,h⟩ := ha.quadratic
  let k : (w.channel → ℝ) →ₗ[ℝ] M.Probe w.channel :=
    { toFun := Phase.probe p
      map_add' x y := funext fun _ => add_smul ..
      map_smul' r x := funext fun _ => mul_smul .. }
  exact ⟨Q.comp k,h p⟩


theorem Legal.smul_hit (ha : Legal a) (p) (r : ℝ) (x) :
    a (.hit p (r • x)) = r ^ 2 * a (.hit p x) := by
  obtain ⟨Q,h⟩ := ha.at_phase p
  rw [h,h,Q.map_smul,smul_eq_mul,sq]

theorem Legal.smul_list (ha : Legal a) (p) (r : ℝ) (xs) :
    a ⟨p,xs.map (r • ·)⟩ = r ^ 2 * a ⟨p,xs⟩ := by
  rw [ha.sum,ha.sum p xs]
  induction xs <;> simp_all [ha.smul_hit,mul_add]

theorem Legal.blend (ha : Legal a) (p xs ys) {r} (hr : 0 ≤ r) :
    a (.blend p xs ys r) = a ⟨p,xs⟩ + r * a ⟨p,ys⟩ := by
  rw [Ticket.blend,ha.append,ha.smul_list,Real.sq_sqrt hr]

/-- A probe on one axis does not see phase. -/
theorem Legal.axis (ha : Legal a) (p q) [DecidableEq w.channel] (i) :
    a (.hit p (Pi.single i 1)) = a (.hit q (Pi.single i 1)) := by
  obtain ⟨g,h⟩ := ha.exists
  rw [h,h]
  simp [Ticket.point,Ticket.hit]
  congr 1
  apply Matrix.ext
  intro j k
  simp [ModeAlg.square,ModeAlg.dyad,Phase.probe,Pi.single_apply]
  split_ifs <;> subst_vars <;> simp

/-- Nonnegative quadratic forms ignore translations by null vectors. -/
theorem null_shift {V : Type} [AddCommGroup V] [Module ℝ V]
    {Q : QuadraticForm ℝ V} (h : ∀ v, 0 ≤ Q v) (x) {y} (hy : Q y = 0) :
    Q (x+y) = Q x := by
  have add (z) : Q (x+z) = Q x + Q z + Q.polarBilin x z := QuadraticMap.map_add Q _ _
  have all (t : ℝ) : 0 ≤ Q x + t * Q.polarBilin x y := by
    have hz := h (x+t • y)
    rwa [add,Q.map_smul,hy,smul_zero,add_zero,map_smul,smul_eq_mul] at hz
  have h0 : Q.polarBilin x y = 0 := by
    by_contra hn
    specialize all ((-Q x - 1) / Q.polarBilin x y)
    rw [div_mul_cancel₀ _ hn] at all
    linarith
  rw [add,hy,h0,add_zero,add_zero]

variable (ha : Legal a) (N : ∀ t, 0 ≤ a t)
include ha N

theorem Legal.add_null (p) (x) {y} (hy : a (.hit p y) = 0) :
    a (.hit p (x+y)) = a (.hit p x) := by
  obtain ⟨Q,h⟩ := ha.at_phase p
  rw [h,h]
  exact null_shift (fun z => h z ▸ N _) _ ((h _).symm.trans hy)


theorem Legal.null_span {p} {xs : List (w.channel → ℝ)}
    (h : a ⟨p,xs⟩ = 0) {x} (hx : x ∈ Submodule.span ℝ {x | x ∈ xs}) :
    a (.hit p x) = 0 := by
  have each : ∀ z ∈ xs, a (.hit p z) = 0 := by
    clear x hx
    induction xs with
    | nil => simp
    | cons z zs ih =>
      rw [show z :: zs = [z] ++ zs from rfl, ha.append] at h
      obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (N _) (N _)).mp h
      exact fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ h₁) (ih h₂ u)
  induction hx using Submodule.span_induction with
  | mem x hx => exact each x hx
  | zero => simpa using ha.smul_hit p 0 0
  | add x y _ _ hx hy => rw [ha.add_null N p _ hy,hx]
  | smul r x _ h => rw [ha.smul_hit,h,mul_zero]

theorem Legal.slide {p xs ys zs}
    (h : Slide xs ys zs) (hy : a ⟨p,ys⟩ = 0) :
    a ⟨p,zs⟩ = a ⟨p,xs⟩ := by
  rw [ha.sum,ha.sum p xs]
  unfold Slide at h
  induction h with
  | nil => rfl
  | @cons x z _ _ hx _ ih =>
    have e : a (.hit p z) = a (.hit p x) :=
      add_sub_cancel x z ▸ ha.add_null N p _ (ha.null_span N hy hx)
    simp [ih,e]

theorem Legal.dies {p xs} (hx : Rich xs) (hz : a ⟨p,xs⟩ = 0) (t) :
    a t = 0 := by
  classical
  rcases t with ⟨q,ys⟩
  have hit (x) : a (.hit q x) = 0 := by
    have atom (i) : a (.hit q (Pi.single i 1)) = 0 := by
      rw [ha.axis q p]
      apply ha.null_span N hz
      rw [hx]
      trivial
    rw [show x = ∑ i, x i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply,Pi.single_apply]]
    generalize (Finset.univ : Finset w.channel) = s
    induction s using Finset.induction with
    | empty => simpa using ha.smul_hit q 0 0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ha.add_null N _ _ ih, ha.smul_hit, atom,mul_zero]
  rw [ha.sum]
  induction ys <;> simp_all

end Currency

theorem rich_iff {ι : Type} {xs : List (ι → ℝ)} :
    Rich xs ↔ ∀ x, x ∈ Submodule.span ℝ {x | x ∈ xs} :=
  Submodule.eq_top_iff'

theorem exists_rich (ι : Type) [Fintype ι] : ∃ xs : List (ι → ℝ), Rich xs := by
  classical
  refine ⟨Finset.univ.toList.map (Pi.basisFun ℝ ι), ?_⟩
  unfold Rich
  apply top_unique
  rw [← (Pi.basisFun ℝ ι).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; simp)

theorem Rich.left {ι : Type} {xs : List (ι → ℝ)} (h : Rich xs) (ys) :
    Rich (xs ++ ys) := top_unique (by
      rw [← h]
      exact Submodule.span_mono fun _ h => List.mem_append_left _ h)

theorem Rich.right {ι : Type} {xs : List (ι → ℝ)} (h : Rich xs) (ys) :
    Rich (ys ++ xs) := top_unique (by
      rw [← h]
      exact Submodule.span_mono fun _ h => List.mem_append_right _ h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
