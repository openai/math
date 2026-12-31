module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Defs

/-!
# Cap API lemmas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

variable {R S : Type} [CommRing R] [CommRing S]

namespace Projects

open Matrix

variable {Q Q' : Mat R} {v : Vec → R}

lemma mul_eq (h : Projects Q v) (h' : Projects Q' v) : Q * Q' = Q' := by
  rcases h with ⟨r,h,rfl⟩
  rcases h' with ⟨s,_,rfl⟩
  rw [vecMulVec_mul_vecMulVec, dotProduct_comm r, h, one_smul]

lemma trace_eq (h : Projects Q v) : Matrix.trace Q = 1 := by
  rcases h with ⟨r,h,rfl⟩
  rw [trace_vecMulVec,h]

lemma mulVec (h : Projects Q v) : Q *ᵥ v = v := by
  rcases h with ⟨r,h,rfl⟩
  rw [vecMulVec_mulVec,dotProduct_comm r,h,MulOpposite.op_one,one_smul]

lemma sandwich (h : Projects Q v) (A) : Q * A * Q = Matrix.trace (Q * A) • Q := by
  rcases h with ⟨r,h,rfl⟩
  rw [vecMulVec_mul, trace_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    dotProduct_comm _ v]

lemma iff (h : Projects Q v) : Projects Q' v ↔ Q * Q' = Q' ∧ Q' * Q = Q := by
  refine ⟨fun h' => ⟨h.mul_eq h', h'.mul_eq h⟩, ?_⟩
  rintro ⟨ha,hb⟩
  have ht : Matrix.trace Q' = 1 := by
    rw [← ha, trace_mul_comm, hb, h.trace_eq]
  rw [← ha] at ht ⊢
  rcases h with ⟨r,_,rfl⟩
  rw [vecMulVec_mul] at ht ⊢
  rw [trace_vecMulVec] at ht
  exact ⟨_,ht,rfl⟩

lemma of_smul {w : Vec → R} {c : R} (h : Projects Q (c • w)) : Projects Q w := by
  rcases h with ⟨r,h,rfl⟩
  rw [smul_dotProduct] at h
  exact ⟨c • r, by rw [dotProduct_smul,h], by rw [smul_vecMulVec,vecMulVec_smul]⟩

lemma map (h : Projects Q v) (f : R →+* S) : Projects (Q.map f) (f ∘ v) := by
  rcases h with ⟨r,h,rfl⟩
  exact ⟨f ∘ r, by rw [← RingHom.map_dotProduct,h,map_one],
    Matrix.ext (fun i j => map_mul f (v i) (r j))⟩

lemma cross (h : Projects Q v) (i j k) : v i * Q j k = v j * Q i k := by
  rcases h with ⟨r,h,rfl⟩
  exact mul_left_comm _ _ (r k)

end Projects

section

variable [Quartic]

lemma dot_coords (x : P) : ∃ r, coords x ⬝ᵥ r = 1 := by
  have hn : ∃ i, coords x i ≠ 0 := Function.ne_iff.mp (coords_ne x)
  obtain ⟨i,hi⟩ := hn
  use Pi.single i (coords x i)⁻¹
  rw [dotProduct_single,mul_inv_cancel₀ hi]

lemma exists_ref (x : P) : ∃ Q, IsRef x Q := by
  obtain ⟨r,h⟩ := dot_coords x
  exact ⟨_,r,h,rfl⟩

namespace IsRef

variable {x y : P} {Q : Mat K0}

lemma projects (h : IsRef x Q) : Projects Q (coords x) := h

lemma valid (h : IsRef x Q) : Valid Q := fun _ hp => hp _ _ h

lemma of_red (h : IsRef x Q) (e : red x = red y) : IsRef y Q := by
  obtain ⟨c,hc⟩ := proj_iff.mpr e.symm
  have h' := h.projects
  rw [← hc] at h'
  exact h'.of_smul

open Matrix in
lemma red_eq (h : IsRef x Q) (h' : IsRef y Q) : red x = red y := by
  rcases h with ⟨r,h,rfl⟩
  apply proj_iff.mp
  refine ⟨r ⬝ᵥ coords y, ?_⟩
  have hh := h'.projects.mulVec
  rw [vecMulVec_mulVec] at hh
  rwa [op_smul_eq_smul] at hh

end IsRef

end

variable [Algebra K0 R] [Algebra K0 S]

lemma map_eval (f : R →ₐ[K0] S) (Q : Mat R) (p) : f (eval Q p) = eval (Q.map f) p :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval _ f) _

lemma Valid.map [Quartic] {Q : Mat R} (h : Valid Q) (f : R →ₐ[K0] S) : Valid (Q.map f) := by
  intro p hp
  rw [← map_eval, h p hp, map_zero]

variable {ι : Type}

lemma map_subst (f : R →ₐ[K0] S) (Q : ι → Mat R) (p) :
    f (subst Q p) = subst (fun i => (Q i).map f) p :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval _ f) _

lemma map_op (f : R →ₐ[K0] S) (Q : ι → Mat R) (p) :
    (op p Q).map f = op p (fun i => (Q i).map f) :=
  Matrix.ext (fun i j => map_subst f Q (p i j))

namespace Built

variable {Q : Set R} {d : ℕ} {x : R}

lemma zero : Built Q d 0 := by simpa using Built.const (s := Q) d 0
lemma one : Built Q d 1 := by simpa using Built.const (s := Q) d 1

lemma mono (h : Built Q d x) {e : ℕ} (he : d ≤ e) : Built Q e x := by
  obtain ⟨k,rfl⟩ := exists_add_of_le he
  simpa using h.mul (one (d := k))

lemma smul (c : K0) (h : Built Q d x) : Built Q d (c • x) := by
  simpa [Algebra.smul_def] using (Built.const 0 c).mul h

lemma sum {κ : Type*} {s : Finset κ} {g : κ → R} (hg : ∀ i ∈ s, Built Q d (g i)) :
    Built Q d (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hg

lemma map (h : Built Q d x) (f : R →ₐ[K0] S) {t : Set S} (hf : Set.MapsTo f Q t) :
    Built t d (f x) := by
  induction h with
  | const => rw [AlgHom.commutes]; exact Built.const ..
  | var h => exact Built.var (hf h)
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul hb

lemma subset (h : Built Q d x) {t} (ht : Q ⊆ t) : Built t d x :=
  h.map (AlgHom.id K0 R) (fun _ hx => ht hx)

lemma comp (h : Built Q d x) {t e} (ht : ∀ y ∈ Q, Built t e y) : Built t (d*e) x := by
  induction h with
  | const => exact Built.const ..
  | var ha => simpa using ht _ ha
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => rw [add_mul]; exact ha.mul hb

end Built

variable [Quartic] [Package]

lemma map_plus (f : R →ₐ[K0] S) (Q Q') : (plus Q Q').map f = plus (Q.map f) (Q'.map f) := by
  simp only [plus, map_op]
  congr 1
  funext b
  cases b <;> rfl

lemma map_times (f : R →ₐ[K0] S) (n Q) : (times n Q).map f = times n (Q.map f) :=
  map_op ..

lemma map_indicator (f : R →ₐ[K0] S) (n y Q) :
    f (indicator n y Q) = indicator n y (Q.map f) :=
  map_subst ..

lemma tor_iff (Q : Mat R) (x : P) :
    Caps Q (tor R (red x)) ↔ Projects Q (algebraMap K0 R ∘ coords x) := by
  obtain ⟨p,h⟩ := exists_ref x
  rw [caps_iff (h.caps R), (h.projects.map (algebraMap K0 R)).iff]

lemma tor_iff_ref (Q : Mat K0) (x : P) :
    Caps Q (tor K0 (red x)) ↔ IsRef x Q := by rw [tor_iff]; rfl

@[simp] lemma map_tor (f : R →ₐ[K0] S) (t : DeckMod) : map f (tor R t) = tor S t := by
  obtain ⟨x,rfl⟩ := red_surjective t
  obtain ⟨p,h⟩ := exists_ref x
  apply ((h.caps R).map f).unique
  rw [Matrix.map_map, show ⇑f ∘ ⇑(algebraMap K0 R) = algebraMap K0 S from funext (f.commutes)]
  exact h.caps S

@[simp] lemma map_id (x : Line R) : map (AlgHom.id K0 R) x = x := by
  obtain ⟨p,h⟩ := exists_caps x
  exact (h.map _).unique h

lemma map_comp {T : Type} [CommRing T] [Algebra K0 T] (g : S →ₐ[K0] T)
    (f : R →ₐ[K0] S) (x : Line R) : map (g.comp f) x = map g (map f x) := by
  obtain ⟨p,h⟩ := exists_caps x
  exact (h.map _).unique ((h.map _).map _)

lemma caps_reflect {κ : Type*} {A : κ → Type} [∀ i, CommRing (A i)] [∀ i, Algebra K0 (A i)]
    (f : ∀ i, R →ₐ[K0] A i) (hf : ∀ a b, (∀ i, f i a = f i b) → a = b)
    {Q : Mat R} {x} (h : ∀ i, Caps (Q.map (f i)) (map (f i) x)) :
    Caps Q x := by
  obtain ⟨p,hp⟩ := exists_caps x
  have he (a b : Mat R) (hab : ∀ i, a.map (f i) = b.map (f i)) : a = b :=
    Matrix.ext (fun j k => hf _ _ (fun i => congrFun (congrFun (hab i) j) k))
  have h' i := (caps_iff (hp.map (f i)) _).mp (h i)
  refine (caps_iff hp _).mpr ⟨he _ _ (fun i => ?_), he _ _ (fun i => ?_)⟩
  · rw [Matrix.map_mul]; exact (h' i).1
  · rw [Matrix.map_mul]; exact (h' i).2

lemma tor_injective (R : Type) [CommRing R] [Algebra K0 R] [Nontrivial R] :
    Function.Injective (tor R) := by
  intro x y h
  obtain ⟨x,rfl⟩ := red_surjective x
  obtain ⟨y,rfl⟩ := red_surjective y
  obtain ⟨p,hp⟩ := exists_ref x
  apply hp.red_eq
  rw [← tor_iff_ref]
  apply caps_reflect (fun _ : Unit => Algebra.ofId K0 R)
    (fun _ _ he => (algebraMap K0 R).injective (he ()))
  intro i
  rw [map_tor, ← h]
  exact hp.caps R

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
