module

public import OAI.AlgebraicGeometry.Langlands.DegreeRegular
public import OAI.AlgebraicGeometry.Langlands.WeierstrassDomain
public import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness

/-!
# Unit disk cut out by functions, and its degree
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {ι : Type} [Finite ι]

lemma disk_hom_ext {f g : TateAlg ι K →ₐ[K] A} (e : ∀ i, f (X i) = g (X i)) : f = g :=
  tate_ext (fun _ => by simp) e

lemma disk_x_le (x : Berk (TateAlg ι A)) (i) : x (X i) ≤ 1 :=
  (powerBounded_X i).le x

lemma disk_le (x : TateAlg ι K →ₐ[K] K) (i) : ‖x (X i)‖ ≤ 1 :=
  disk_x_le (Berk.pt x) i

lemma disk_hom (x : ι → A) (h : ∀ (z : A →ₐ[K] K) i, ‖z (x i)‖ ≤ 1) :
    ∃ f : TateAlg ι K →ₐ[K] A, ∀ i, f (X i) = x i :=
  ⟨TateAlg.eval K x (fun i => (isTest K A).power (pt_bound (fun z => h z i))), fun _ => eval_X ..⟩

lemma disk_pt (x : ι → K) (h : ∀ i, ‖x i‖ ≤ 1) :
    ∃ f : TateAlg ι K →ₐ[K] K, ∀ i, f (X i) = x i :=
  ⟨TateAlg.eval K x (fun i => .of_norm_le_one (h i)), fun _ => eval_X ..⟩

variable (K)

def pool (f : ι → A) : AffinoidAlg K := (isRegion_cut K f).alg

def poolIn (f : ι → A) : A →ₐ[K] pool K f := (isRegion_cut K f).res

lemma pool_dom (f : ι → A) : IsDom (cut f) (poolIn K f) :=
  (isRegion_cut K f).isDom

lemma pool_le (f : ι → A) (z : pool K f →ₐ[K] K) (i) : ‖z (poolIn K f (f i))‖ ≤ 1 :=
  (pool_dom K f).mem (Berk.pt z) i

def pulse (f : ι → A) : TateAlg ι K →ₐ[K] pool K f :=
  (disk_hom _ (pool_le K f)).choose

@[simp] lemma pulse_X (f : ι → A) (i) : pulse K f (X i) = poolIn K f (f i) :=
  (disk_hom _ (pool_le K f)).choose_spec i

def Stroke (f : ι → A) (d : ℕ) : Prop := Degree (pulse K f) d

variable {K} {d : ℕ}

lemma Stroke.degree {f : ι → A} (h : Stroke K f d) : Degree (pulse K f) d := h

lemma pool_lift {f : ι → A} (g : A →ₐ[K] B)
    (h : ∀ (z : B →ₐ[K] K) i, ‖z (g (f i))‖ ≤ 1) :
    ∃ l : pool K f →ₐ[K] B, ∀ a, l (poolIn K f a) = g a := by
  obtain ⟨l,e⟩ := (pool_dom K f).exists_lift g (fun y i => pt_bound (fun z => h z i) y)
  exact ⟨_, DFunLike.congr_fun e⟩

lemma pool_pt {f : ι → A} (x : A →ₐ[K] K) (h : ∀ i, ‖x (f i)‖ ≤ 1) :
    ∃ y : pool K f →ₐ[K] K, ∀ a, y (poolIn K f a) = x a :=
  pool_lift x (fun z i => by
    rw [show z = AlgHom.id K K from Subsingleton.elim ..]; exact h i)

lemma Stroke.solve {f : ι → A} (h : Stroke K f d) (hd : 0 < d)
    (w : ι → K) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∃ x : A →ₐ[K] K, ∀ i, x (f i) = w i := by
  obtain ⟨y,e⟩ := disk_pt w hw
  obtain ⟨z,rfl⟩ := h.degree.exists_pt hd y
  exact ⟨z.comp (poolIn K f), fun i => by simpa using e i⟩

lemma Stroke.pos {f : ι → A} (h : Stroke K f d)
    (x : A →ₐ[K] K) (hx : ∀ i, ‖x (f i)‖ ≤ 1) : 0 < d := by
  obtain ⟨y,-⟩ := pool_pt x hx
  have := y.domain_nontrivial
  exact h.degree.pos

lemma pool_map {f : ι → A} {g : ι → B} (φ : A →ₐ[K] B)
    (e : ∀ i, φ (f i) = g i) :
    ∃ j : pool K f →ₐ[K] pool K g,
      (∀ a, j (poolIn K f a) = poolIn K g (φ a)) ∧
      IsPushout φ (poolIn K f) (poolIn K g) j ∧
      j.comp (pulse K f) = pulse K g := by
  have : g = φ ∘ f := (funext e).symm
  subst g
  obtain ⟨j,h⟩ := pool_lift ((poolIn K (φ ∘ f)).comp φ)
    (f := f) (fun z i => pool_le _ (φ ∘ f) z i)
  refine ⟨j,h,(IsPushout.of_dom (pool_dom K f) (pool_dom K (φ ∘ f))
    (DFunLike.ext _ _ h)).symm,disk_hom_ext (fun i => ?_)⟩
  simp [h]

lemma Stroke.map {f : ι → A} {g : ι → B} (h : Stroke K f d) {n} {φ : A →ₐ[K] B}
    (hp : Degree φ n) (e : ∀ i, φ (f i) = g i) : Stroke K g (d * n) := by
  obtain ⟨j,-,po,w⟩ := pool_map φ e
  unfold Stroke
  rw [← w]
  exact h.degree.trans (hp.base_change po)

lemma pool_ext {f : ι → A} {g j : pool K f →ₐ[K] B}
    (e : ∀ a, g (poolIn K f a) = j (poolIn K f a)) : g = j :=
  (pool_dom K f).ext (DFunLike.ext _ _ e)

lemma Stroke.shrink {f g : ι → A} (h : Stroke K f d)
    {c : K} (hc : ‖c‖ ≤ 1) (hc0 : c ≠ 0) (e : ∀ i, f i = c • g i) :
    Stroke K g d := by
  obtain ⟨t,et⟩ := disk_hom (K := K) (fun i : ι => c • (X i : TateAlg ι K)) (fun z i => by
    rw [map_smul, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (disk_le z i))
  obtain ⟨j,ej⟩ := pool_lift (poolIn K g) (f := f) (fun z i => by
    rw [e, map_smul, map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (pool_le K g z i))
  refine h.degree.base_change (g := t) (i := j) ?_
  apply pushout_of_lifts (disk_hom_ext (fun i => by simp [et,ej,e]))
  intro T _ _ _ _ _ u v w
  have ev (i) : u (poolIn K f (g i)) = v (X i) := by
    apply smul_right_injective _ hc0
    simpa only [AlgHom.comp_apply, pulse_X, et, e, map_smul] using DFunLike.congr_fun w (X i)
  obtain ⟨l,el⟩ := pool_lift (u.comp (poolIn K f)) (f := g) (fun z i => by
    rw [AlgHom.comp_apply, ev]
    exact disk_le (z.comp v) i)
  refine ⟨l, ⟨pool_ext (fun a => by simp [ej,el]), disk_hom_ext (fun i => by simp [el,ev])⟩, ?_⟩
  rintro l' ⟨hl',-⟩
  apply pool_ext
  intro a
  rw [el, ← ej, ← hl']
  rfl

lemma Degree.stroke {f : ι → A} {t : TateAlg ι K →ₐ[K] A} (h : Degree t d)
    (e : ∀ i, t (X i) = f i) : Stroke K f d := by
  have eq : cut f = Set.univ := Set.eq_univ_of_forall (fun x i => by
    rw [← e]
    exact disk_x_le (Berk.map t x) i)
  have bij := pool_dom K f
  rw [eq] at bij
  have ee : pulse K f = (poolIn K f).comp t := disk_hom_ext (by simp [e])
  unfold Stroke
  rw [ee]
  exact h.post bij.bijective

lemma Stroke.le_sum {f : ι → A} (h : Stroke K f d) (a : Parameters A (Nat.card ι))
    {ι' : Type} [Fintype ι'] {g : ι' → ι → B} {n : ι' → ℕ}
    (k : ∀ i, Stroke K (g i) (n i))
    (φ : ι' → (A →ₐ[K] B)) (e : ∀ i j, φ i (f j) = g i j)
    (cover : ∀ x : A →ₐ[K] K, (∀ j, ‖x (f j)‖ ≤ 1) → ∃ (i : ι') (y : B →ₐ[K] K), y.comp (φ i) = x) :
    d ≤ ∑ i, n i := by
  have := isNoetherianRing K (pool K f)
  have := (a.dom (pool_dom K f)).reduced
  choose j ej _ w using fun i => pool_map (φ i) (e i)
  refine h.degree.le_sum_of_cover (fun i => (k i).degree) j w (fun x => ?_)
  obtain ⟨i,y,ey⟩ := cover (x.comp (poolIn K f)) (pool_le K f x)
  have ey' (a) : y (φ i a) = x (poolIn K f a) := DFunLike.congr_fun ey a
  obtain ⟨z,ez⟩ := pool_pt (f := g i) y (fun p => by
    rw [← e, ey']
    exact pool_le K f x _)
  exact ⟨i,z,pool_ext (fun a => by simp [ej, ez,ey'])⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
