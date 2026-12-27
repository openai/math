module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLog

/-!
# Ambient expressions for smooth-logarithmic forms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

namespace InkForm
open BSDSpec.RegImage.Space BSD.Plate
open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] (M : Scene X)
variable {m n : ℕ}

def slot (k : Kind) (u : X → ℂ) : M.Form :=
  match k with
  | .plain => M.df u
  | .bar => M.bar (M.df u)
  | .log => M.dLog u

def wedge (w : Term X n) : M.Form :=
  (List.ofFn fun i => slot M (w.kind i) (w.u i)).prod

def form (w : Term X n) : M.Form :=
  w.coeff • wedge M w

def sum (ws : List (Term X n)) : M.Form :=
  (ws.map (form M)).sum

def count (w : Term X n) : ℤ :=
  (Finset.univ.filter (fun i => w.kind i ≠ .bar)).card

def Fits (A : Set X) (x : X) (k : Kind) (u : X → ℂ) : Prop :=
  M.HolAt (Salon ℂ) u x ∧
    (k = .log → ∀ᶠ y in 𝓝 x, y ∈ A → u y ≠ 0)

def Good (A : Set X) (x : X) (w : Term X n) : Prop :=
  M.SmoothAt (Room ℂ) w.coeff x ∧
    ∀ i, Fits M A x (w.kind i) (w.u i)

inductive Generated (A : Set X) (x : X) : M.Form → Prop
  | zero : Generated A x 0
  | add {a b} : Generated A x a → Generated A x b → Generated A x (a+b)
  | single {n : ℕ} {w : Term X n} (h : Good M A x w) : Generated A x (form M w)

def cons (k : Kind) (u : X → ℂ) (w : Term X n) : Term X (n+1) where
  coeff := w.coeff
  u := Fin.cons u w.u
  kind := Fin.cons k w.kind

lemma form_cons (k : Kind) (u : X → ℂ) (w : Term X n) :
    form M (cons k u w) = slot M k u * form M w := by
  simp [form,wedge,cons,List.ofFn_succ]

variable {M} {A : Set X} {x : X} {k : Kind} {u : X → ℂ}
variable {a : M.Form} {w : Term X n}

lemma Fits.eventually (h : Fits M A x k u) : ∀ᶠ y in 𝓝 x, Fits M A y k u := by
  refine h.1.eventually.and ?_
  by_cases e : k = .log
  · exact (eventually_eventually_nhds.mpr (h.2 e)).mono (fun _ f _ => f)
  · exact .of_forall (fun _ he => (e he).elim)

lemma Good.eventually (h : Good M A x w) : ∀ᶠ y in 𝓝 x, Good M A y w :=
  h.1.eventually.and (eventually_all.mpr (fun i => (h.2 i).eventually))

lemma Good.cons (h : Good M A x w) (f : Fits M A x k u) :
    Good M A x (cons k u w) := by
  refine ⟨h.1, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => simpa [InkForm.cons] using f
  | succ j => simpa [InkForm.cons] using h.2 j

lemma Generated.left (g : Generated M A x a) (f : Fits M A x k u) :
    Generated M A x (slot M k u * a) := by
  induction g with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ g g' => rw [mul_add]; exact .add g g'
  | single h => rw [← form_cons]; exact .single (h.cons f)

private lemma generated_coeff (h : M.SmoothAt (Room ℂ) u x) :
    Generated M A x (u • (1 : M.Form)) := by
  let w : Term X 0 := ⟨u,Fin.elim0,Fin.elim0⟩
  have g : Good M A x w := ⟨h,fun i => Fin.elim0 i⟩
  simpa [form,wedge,w] using Generated.single g

open Blade in
private lemma Generated.word {ι : Type} [LinearOrder ι] {v : ι → X → ℂ}
    (g : Generated M A x a) (k) (h : ∀ i, Fits M A x k (v i)) (s : Finset ι) :
    Generated M A x (pword (fun i => slot M k (v i)) s * a) := by
  unfold pword
  generalize s.sort (· ≤ ·) = l
  induction l with
  | nil => simpa
  | cons i _ ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc]
    exact ih.left (h i)

open Blade in
lemma generated_smooth (h : M.Good a x) (A : Set X) :
    ∃ b, Generated M A x b ∧ M.Agree x a b := by
  obtain ⟨v,hv,r⟩ := Scene.exists_frame_df
    (show M.cdim x = Fintype.card (Fin (M.cdim x)) from by simp)
  obtain ⟨c,hc,eq⟩ := r.good_iff.mp h
  refine ⟨_, ?_, eq⟩
  apply Finset.sum_induction _ (Generated M A x) (fun _ _ => Generated.add) Generated.zero
  intro s _
  have pb : ∀ i, Fits M A x .bar (v i) := fun i => ⟨hv i,by simp⟩
  have pp : ∀ i, Fits M A x .plain (v i) := fun i => ⟨hv i,by simp⟩
  rw [map_pword]
  simpa [slot] using
    ((generated_coeff (hc s)).word _ pb s.2).word _ pp s.1

/-! ## Purity -/

def drop (w : Term X (n+1)) : Term X n where
  coeff := w.coeff
  u i := w.u i.succ
  kind i := w.kind i.succ

lemma Fits.both (h : Fits M A x k u) :
    let d : ℤ := if k ≠ .bar then 1 else 0
    (M.J x).Both d (1-d) (slot M k u x) := by
  have b := h.1.both_df
  cases k with
  | plain => exact b
  | bar => exact (M.J x).bar_both b
  | log =>
    simp only [slot, Stage.dLog_apply]
    exact b.smul _

lemma Good.wedge_both (h : Good M A x w) :
    (M.J x).Both (count w) (n-count w) (wedge M w x) := by
  induction n with
  | zero => simpa [count,wedge] using (M.J x).bi.both_one
  | succ n ih =>
    have b := ih (show Good M A x (drop w) from ⟨h.1,fun i => h.2 i.succ⟩)
    have c : count w = (if w.kind 0 ≠ .bar then 1 else 0) + count (drop w) := by
      simp only [count, ← Finset.sum_boole, Fin.sum_univ_succ]
      rfl
    have e : wedge M w = slot M (w.kind 0) (w.u 0) * wedge M (drop w) := by
      unfold wedge; rw [List.ofFn_succ,List.prod_cons]; rfl
    rw [e,c]
    exact ((h.2 0).both.mul b).congr rfl (by omega)


lemma Good.both (h : Good M A x w) :
    (M.J x).Both (count w) (n-count w) (form M w x) :=
  h.wedge_both.smul (w.coeff x)

lemma Good.project (h : Good M A x w) (p : ℤ) (m : ℕ) :
    M.Agree x (M.part m (M.leftTint.tail p (form M w)))
      (if m=n ∧ p ≤ count w then form M w else 0) := by
  filter_upwards [h.eventually] with y g
  have b := g.both
  rw [Stage.part_apply,Scene.left_tail_apply,Tint.tail_deg _ b.left]
  by_cases e : p ≤ count w
  · rw [_root_.ite_eq_left e]
    have d := b.degree.part m
    rw [add_sub_cancel] at d
    exact d.trans (by by_cases h' : m=n <;> simp [e,h'])
  · simp [e]

lemma Generated.expand (g : Generated M A x a) (p : ℤ) (n : ℕ) :
    ∃ ws : List (Term X n), (∀ w ∈ ws, Good M A x w ∧ p ≤ count w) ∧
      M.Agree x (M.part n (M.leftTint.tail p a)) (sum M ws) := by
  induction g with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    simp [sum]
    exact .of_forall (fun _ => rfl)
  | add _ _ ha hb =>
    obtain ⟨as,ga,ea⟩ := ha
    obtain ⟨bs,gb,eb⟩ := hb
    refine ⟨as++bs,fun w h => (List.mem_append.mp h).elim (ga w) (gb w), ?_⟩
    rw [map_add,map_add]
    simpa [sum] using ea.add eb
  | @single m w h =>
    have k := h.project p n
    split at k
    · rename_i h'
      obtain ⟨rfl,e⟩ := h'
      exact ⟨[w],by simpa using And.intro h e, by simpa [sum] using k⟩
    · exact ⟨[],by simp,k⟩

/-! ## Cube integrand as determinant -/

variable {g : (Fin n → ℝ) → X} {t : Fin n → ℝ}

private def cov (g : (Fin n → ℝ) → X) (t : Fin n → ℝ) (k : Kind) (u : X → ℂ) :
    Cov (Fin n → ℝ) :=
  let d := (fderiv ℝ (u ∘ g) t).toLinearMap
  match k with
  | .plain => d
  | .bar => Blade.barCov d
  | .log => (u (g t))⁻¹ • d

private lemma pull_slot (hg : (Room _).SmoothAt M g t) (h : Fits M A (g t) k u) :
    (Room _).pull M g (slot M k u) t = Blade.of (cov g t k u) := by
  have hu := h.1.smooth
  have e : (Room _).df (fun x => u (g x)) t = Blade.of (cov g t .plain u) := by
    rw [(hg.trans hu).df_apply,Stage.dv_room]; rfl
  cases k with
  | plain => exact (hg.pull_df hu).trans e
  | bar =>
    rw [slot,Stage.pull_bar,Stage.bar_apply,hg.pull_df hu,e]
    exact Blade.bar_of _
  | log =>
    rw [slot,hg.pull_dLog hu,Stage.dLog_apply,e]
    exact (map_smul Blade.of _ (cov g t .plain u)).symm


lemma integrand (hg : (Room _).SmoothAt M g t) (h : Good M A (g t) w) :
    Blade.eval (List.ofFn (Pi.basisFun ℝ (Fin n)))
      ((Room _).pull M g (form M w) t) = w.integrand g t := by
  let r := Room (Fin n → ℝ)
  let e : M.Form →ₐ[ℂ] Blade (Fin n → ℝ) :=
    (Pi.evalAlgHom ℂ _ t).comp (r.pull M g)
  have hm : e (wedge M w) = Blade.wedge n (fun i => cov g t (w.kind i) (w.u i)) := by
    rw [wedge,map_list_prod,List.map_ofFn,Blade.wedge_apply]
    exact congrArg (fun f => (List.ofFn f).prod) (funext fun i => pull_slot hg (h.2 i))
  rw [form,Stage.pull_smul_fn]
  change Blade.eval _ (w.coeff (g t) • e _) = _
  rw [hm,map_smul,Blade.eval_wedge,smul_eq_mul,Term.integrand]
  congr 2
  ext i j
  simp only [Matrix.of_apply,cov,Pi.basisFun_apply]
  cases w.kind i <;> simp [div_eq_inv_mul]

lemma integrand_sum (hg : (Room _).SmoothAt M g t) {ws : List (Term X n)}
    (h : ∀ w ∈ ws, Good M A (g t) w) :
    Blade.eval (List.ofFn (Pi.basisFun ℝ (Fin n)))
      ((Room _).pull M g (sum M ws) t) = (ws.map (fun w => w.integrand g t)).sum := by
  induction ws with
  | nil => simp [sum]
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at h
    rw [show sum M (w :: ws) = form M w + sum M ws by simp [sum]]
    rw [map_add,Pi.add_apply,map_add,integrand hg h.1,ih h.2]
    simp

end InkForm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
