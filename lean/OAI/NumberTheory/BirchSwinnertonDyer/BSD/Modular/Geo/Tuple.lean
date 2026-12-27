module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Forms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Approx

/-!
# Adelic tuple algebra

`E U` is the complex function algebra of the modular curve at a level
`U`, defined as covariant functions of adelic tags with values in the
meromorphic modular function field. We permit multiple components.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto
open GF
open scoped MatrixGroups

variable {U V T : Level}

private def tuple (U : Level) : Subalgebra ℂ (G → F) where
  carrier := {f | (∀ r g, f (ratG r * g) = F.slash r⁻¹ (f g)) ∧
                   (∀ g, ∀ h ∈ U.sub, f (g * h) = f g)}
  add_mem' hf hg :=
    ⟨fun r t => by simp [hf.1, hg.1], fun t k hk => by simp [hf.2 _ k hk, hg.2 _ k hk]⟩
  mul_mem' hf hg :=
    ⟨fun r t => by simp [hf.1, hg.1], fun t k hk => by simp [hf.2 _ k hk, hg.2 _ k hk]⟩
  algebraMap_mem' c := ⟨fun _ _ => (AlgEquiv.commutes _ _).symm, fun _ _ _ => rfl⟩

/-- The tuple algebra. -/
def E (U : Level) : Type := tuple U

namespace E

@[no_expose] instance : CommRing (E U) := inferInstanceAs (CommRing (tuple U))
@[no_expose] instance : Algebra ℂ (E U) := inferInstanceAs (Algebra ℂ (tuple U))

def eval (t : G) : E U →ₐ[ℂ] F := (Pi.evalAlgHom _ _ t).comp (tuple U).val

def mk (U : Level) (f : G → F)
    (hr : ∀ r g, f (ratG r * g) = F.slash r⁻¹ (f g))
    (hu : ∀ g, ∀ h ∈ U.sub, f (g * h) = f g) : E U :=
  (⟨f, hr, hu⟩ : tuple U)

@[simp] lemma eval_mk (t) (f) (hr hu) : eval t (mk U f hr hu) = f t := by rfl

lemma eval_rat (f : E U) (r : GQ) (t : G) :
    eval (ratG r * t) f = F.slash r⁻¹ (eval t f) := (f : tuple U).prop.1 ..

lemma eval_fixed (f : E U) (t : G) {u : G} (hu : u ∈ U.sub) :
    eval (t * u) f = eval t f := (f : tuple U).prop.2 _ _ hu

lemma eval_same (f : E U) {t s : G} (h : t⁻¹ * s ∈ U.sub) :
    eval t f = eval s f := by simpa using (eval_fixed f t h).symm

lemma eval_int (f : E U) (γ : SL(2,ℤ)) (k : Khat) :
    eval (includeG (Khat.int γ * k)) f = F.slash ((GQ.int γ)⁻¹) (eval (includeG k) f) := by
  rw [map_mul, ← rat_int, eval_rat]

lemma eval_slash (f : E U) (γ : SL(2,ℤ)) (k : Khat) :
    F.slash (GQ.int γ) (eval (includeG k) f) =
      eval (includeG ((Khat.int γ)⁻¹ * k)) f := by
  rw [← map_inv, eval_int, map_inv, inv_inv]

lemma eval_same_int (f : E U) {k l : Khat} (h : k⁻¹ * l ∈ U.compact) :
    eval (includeG k) f = eval (includeG l) f := by
  apply eval_same
  rw [← map_inv, ← map_mul]
  exact h

lemma eval_same_red {N : ℕ} [NeZero N] (hu : Level.principal N ≤ U)
    (f : E U) {k l : Khat} (h : Khat.reduce N k = Khat.reduce N l) :
    eval (includeG k) f = eval (includeG l) f := by
  apply eval_same_int f
  apply Level.compact_mono hu
  simp [Level.mem_principal, h]

lemma red_int (N : ℕ) [NeZero N] (γ : SL(2,ℤ)) :
    Khat.reduce N (Khat.int γ) = GF.red N γ := by
  ext i j
  simp

lemma eval_level {N : ℕ} [NeZero N] (hu : Level.principal N ≤ U)
    (f : E U) (k : Khat) : (eval (includeG k) f).Level N := by
  intro γ h
  rw [eval_slash]
  apply eval_same_red hu
  simp [red_int, (GF.mem_gamma γ).mp h]

lemma ext' {f g : E U} (h : ∀ t, eval t f = eval t g) : f = g :=
  show (f : tuple U) = g from Subtype.ext (funext h)

@[ext] lemma ext {f g : E U} (h : ∀ k, eval (includeG k) f = eval (includeG k) g) : f = g := by
  apply ext'
  intro t
  obtain ⟨r,k,rfl⟩ := t.exists_rat_integral
  rw [eval_rat, eval_rat, h]

instance : Nontrivial (E U) := (eval 1).toRingHom.domain_nontrivial
instance : CharZero (E U) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective

instance : IsReduced (E U) where
  eq_zero f h := by
    apply ext'
    intro t
    rw [map_zero]
    exact (h.map (eval t)).eq_zero

/-- Componentwise reciprocal (including 0). -/
def recip (f : E U) : E U :=
  mk U (fun t => (eval t f)⁻¹)
    (by simp [eval_rat]) (fun t _ hu => by rw [eval_fixed _ _ hu])

@[simp] lemma eval_recip (t : G) (f : E U) : eval t (recip f) = (eval t f)⁻¹ := by rfl

lemma isUnit_iff {f : E U} : IsUnit f ↔ ∀ k, eval (includeG k) f ≠ 0 := by
  refine ⟨fun hf k => (hf.map (eval _)).ne_zero, fun h => ?_⟩
  exact isUnit_iff_exists_inv.mpr ⟨recip f, ext fun k => by simp [h]⟩

@[expose] def Coherent (U : Level) (f : Khat → F) : Prop :=
  (∀ γ k, f (Khat.int γ * k) = F.slash ((GQ.int γ)⁻¹) (f k)) ∧
  (∀ k, ∀ u ∈ U.compact, f (k * u) = f k)

lemma exists_extend {f : Khat → F} (hf : Coherent U f) :
    ∃ x : E U, ∀ k, eval (includeG k) x = f k := by
  let F' := G.extend Level.det_top fun r k => F.slash r⁻¹ (f k)
  have h (r k) : F' (ratG r * includeG k) = F.slash r⁻¹ (f k) := by
    apply G.extend_top_apply
    intro r k γ
    rw [mul_inv_rev, F.slash_mul, hf.1]
  refine ⟨mk U F' ?_ ?_, ?_⟩
  · intro r g
    obtain ⟨s,k,rfl⟩ := g.exists_rat_integral
    rw [← mul_assoc, ← map_mul, h, h, mul_inv_rev, F.slash_mul]
  · intro g u hu
    obtain ⟨s,k,rfl⟩ := g.exists_rat_integral
    obtain ⟨l,rfl⟩ := U.le_range hu
    rw [mul_assoc, ← map_mul, h, h, hf.2 k l hu]
  · intro k
    rw [eval_mk]
    simpa [F.slash_one] using h 1 k

def extend (U : Level) (f : Khat → F) (h : Coherent U f) : E U :=
  (exists_extend h).choose

@[simp] lemma eval_extend (f : Khat → F) (h : Coherent U f) (k : Khat) :
    eval (includeG k) (extend U f h) = f k := (exists_extend h).choose_spec k

open CongruenceSubgroup in
def j (U : Level) : E U :=
  extend U (fun _ => F.j) ⟨fun γ _ => by
    rw [← map_inv, F.level_j γ⁻¹ (by rw [Gamma_one_top]; trivial)], fun _ _ _ => rfl⟩

@[simp] lemma eval_j (k : Khat) : eval (includeG k) (j U) = F.j := eval_extend ..

end E

/-- Compatibility for shifting right by `g`: sends level `U` tuples to
level `V` tuples. -/
@[expose] def Shift (U V : Level) (g : G) : Prop :=
  ∀ h ∈ V.sub, g⁻¹ * h * g ∈ U.sub

namespace Shift

variable {g h : G}

lemma one (h : V ≤ U) : Shift U V 1 := by simpa [Shift, SetLike.le_def] using Level.sub_mono h

lemma normal (hg : g ∈ Subgroup.normalizer U.sub) : Shift U U g := by
  intro k hk
  simpa using (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer _).inv_mem hg) k).mp hk

lemma comp (hg : Shift V T g) (hh : Shift U V h) : Shift U T (g*h) := by
  intro k hk
  simpa [mul_assoc] using hh _ (hg k hk)

end Shift

namespace E

private def move (g : G) (hg : Shift U V g) (f : E U) : E V :=
  mk V (fun t => eval (t*g) f)
    (fun _ _ => by rw [mul_assoc, eval_rat])
    (fun t h hh => by simpa [mul_assoc] using eval_fixed f (t*g) (hg h hh))

private lemma eval_move (g) (hg : Shift U V g) (f : E U) (t) :
    eval t (move g hg f) = eval (t*g) f := rfl

def shift (g : G) (hg : Shift U V g) : E U →ₐ[ℂ] E V where
  toFun := move g hg
  map_zero' := ext' (by simp [eval_move])
  map_one' := ext' (by simp [eval_move])
  map_add' _ _ := ext' (by simp [eval_move])
  map_mul' _ _ := ext' (by simp [eval_move])
  commutes' _ := ext' (by simp [eval_move])

@[simp] lemma eval_shift (g) (hg : Shift U V g) (f : E U) (t) :
    eval t (shift g hg f) = eval (t*g) f := by rfl

lemma shift_injective (g : G) (hg : Shift U V g) : Function.Injective (shift g hg) := by
  intro f f' h
  apply ext'
  intro t
  simpa using congrArg (eval (t*g⁻¹)) h

def pull (h : U ≤ V) : E V →ₐ[ℂ] E U := shift 1 (.one h)

@[simp] lemma eval_pull (h : U ≤ V) (f : E V) (t) :
    eval t (pull h f) = eval t f := by simp [pull]

lemma pull_injective (h : U ≤ V) : Function.Injective (pull h) := shift_injective ..

@[simp] lemma pull_trans (h : U ≤ V) (k : V ≤ T) (f : E T) :
    pull h (pull k f) = pull (h.trans k) f := ext' (by simp)

@[simp] lemma pull_refl (f : E U) : pull le_rfl f = f := ext' (by simp)

@[simp] lemma pull_j (h : U ≤ V) : pull h (j V) = j U := ext (by simp)

def deck (g : G) (hg : g ∈ Subgroup.normalizer U.sub) : E U ≃ₐ[ℂ] E U :=
  AlgEquiv.ofAlgHom
    (shift g (.normal hg))
    (shift g⁻¹ (.normal ((Subgroup.normalizer _).inv_mem hg)))
    (AlgHom.ext fun _ => ext' (by simp))
    (AlgHom.ext fun _ => ext' (by simp))

@[simp] lemma eval_deck (g : G) (hg : g ∈ Subgroup.normalizer U.sub)
    (f : E U) (t) : eval t (deck g hg f) = eval (t*g) f := by rfl

lemma eval_deck_int (k : Khat) (h : includeG k ∈ Subgroup.normalizer U.sub)
    (f : E U) (t : Khat) :
    eval (includeG t) (deck (includeG k) h f) = eval (includeG (t*k)) f := by rw [eval_deck,map_mul]

lemma deck_one : deck (U := U) 1 (by simp) = 1 := AlgEquiv.ext fun _ => ext' (by simp)

lemma deck_mul {g h : G} (hg : g ∈ Subgroup.normalizer U.sub) (hh : h ∈ Subgroup.normalizer U.sub) :
    deck (g*h) ((Subgroup.normalizer _).mul_mem hg hh) = deck g hg * deck h hh :=
  AlgEquiv.ext fun _ => ext' (by simp [mul_assoc])

lemma deck_inv {g : G} (hg : g ∈ Subgroup.normalizer U.sub) :
    deck g⁻¹ ((Subgroup.normalizer _).inv_mem hg) = (deck g hg)⁻¹ := by rfl

lemma deck_same {g h : G} (hg : g ∈ Subgroup.normalizer U.sub) (hh : h ∈ Subgroup.normalizer U.sub)
    (e : g⁻¹ * h ∈ U.sub) : deck g hg = deck h hh :=
  AlgEquiv.ext fun _ => ext' (fun _ => by rw [eval_deck, eval_deck]; exact eval_same _ (by simpa [mul_assoc]))

lemma pull_deck (h : U ≤ V) (g : G) (hu hv) (f : E V) :
    pull h (deck g hv f) = deck g hu (pull h f) := ext' (by simp)

lemma deck_pull_fixed (h : U ≤ V) {g : G} (hv : g ∈ V.sub) (hu) (f : E V) :
    deck g hu (pull h f) = pull h f :=
  ext' (fun _ => by rw [eval_deck, eval_pull, eval_pull]; exact eval_fixed _ _ hv)

@[simp] lemma deck_j (k : Khat) (h) : deck (includeG k) h (j U) = j U :=
  ext fun _ => by rw [eval_deck_int, eval_j, eval_j]

lemma pull_exists {h : U ≤ V} (f : E U)
    (hf : ∀ t, ∀ v ∈ V.sub, eval (t*v) f = eval t f) :
    ∃ g : E V, pull h g = f :=
  ⟨mk V (fun t => eval t f) (eval_rat f) hf, ext' (by simp)⟩

lemma pull_of_fixed (h : U ≤ V) (hn : V.sub ≤ Subgroup.normalizer U.sub)
    (f : E U) (hf : ∀ v, ∀ hv : v ∈ V.sub, deck v (hn hv) f = f) :
    ∃ g : E V, pull h g = f :=
  pull_exists f fun t v hv => by simpa using congrArg (eval t) (hf v hv)

end E
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
