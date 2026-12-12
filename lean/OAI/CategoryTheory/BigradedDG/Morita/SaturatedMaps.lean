import OAI.CategoryTheory.BigradedDG.Morita.Cohomology
import OAI.CategoryTheory.BigradedDG.Subquotient

/-!
A chain map saturated under a family of actions has a cone that becomes acyclic after applying words
in those actions.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S V W X : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
  [Module ℂ V] [Module ℂ W] [Module ℂ X]

def wordAction (a : S → V →ₗ[ℂ] V) : List S → V →ₗ[ℂ] V
| [] => .id
| s :: w => (a s).comp (wordAction a w)

lemma wordAction_append (a : S → V →ₗ[ℂ] V) (w v : List S) (x) :
    wordAction a (w ++ v) x = wordAction a w (wordAction a v x) := by
  induction w with
  | nil => rfl
  | cons s w ih => exact congrArg (a s) ih

structure Saturated (a : S → V →ₗ[ℂ] V) (b : S → W →ₗ[ℂ] W) (f : V → W) : Prop where
  step (s : S) (x) : f (a s x) = b s (f x)
  ker (x) : f x = 0 → ∃ w, wordAction a w x = 0
  sur (y) : ∃ w x, wordAction b w y = f x

variable {a : S → V →ₗ[ℂ] V} {b : S → W →ₗ[ℂ] W} {c : S → X →ₗ[ℂ] X}
  {f : V → W} {g : W → X}

lemma mapWordAction (h : ∀ s x, f (a s x) = b s (f x)) (w) (x) :
    f (wordAction a w x) = wordAction b w (f x) := by
  induction w with
  | nil => rfl
  | cons s w ih => exact (h _ _).trans (congrArg (b s) ih)

lemma Saturated.word (h : Saturated a b f) (w) (x) : f (wordAction a w x) = wordAction b w (f x) :=
  mapWordAction h.step w x

lemma Saturated.comp (gok : Saturated b c g) (fok : Saturated a b f) :
    Saturated a c (fun x => g (f x)) where
  step _ _ := by rw [fok.step,gok.step]
  ker x eq := by
    obtain ⟨w, ew⟩ := gok.ker _ eq
    obtain ⟨v, ev⟩ := fok.ker (wordAction a w x) (by rw [fok.word, ew])
    exact ⟨v ++ w, (wordAction_append ..).trans ev⟩
  sur z := by
    obtain ⟨w, y, e⟩ := gok.sur z
    obtain ⟨v, x, d⟩ := fok.sur y
    exact ⟨v ++ w, x, by rw [wordAction_append, e, ← gok.word, d]⟩

lemma Saturated.ofBij (h : Function.Bijective f) (e : f 0 = 0)
    (st : ∀ s x, f (a s x) = b s (f x)) : Saturated a b f where
  step := st
  ker _ eq := ⟨[], h.injective (eq.trans e.symm)⟩
  sur y := by obtain ⟨x,rfl⟩ := h.surjective y; exact ⟨[], x, rfl⟩

def EventuallyIn (a : S → V →ₗ[ℂ] V) (M : V → Prop) (x : V) : Prop :=
  ∀ w, ∃ v, M (wordAction a v (wordAction a w x))

lemma EventuallyIn.out {M : V → Prop} {x : V} (h : EventuallyIn a M x) :
    ∃ w, M (wordAction a w x) := h []

lemma eventuallyIn_zero {M : V → Prop} (z : M 0) : EventuallyIn a M 0 :=
  fun _ => ⟨[], by simpa using z⟩

lemma EventuallyIn.add {M : V → Prop} {x y : V} (hx : EventuallyIn a M x) (hy : EventuallyIn a M y)
    (step : ∀ w x, M x → M (wordAction a w x))
    (add : ∀ x y, M x → M y → M (x + y)) : EventuallyIn a M (x + y) := by
  intro w
  obtain ⟨v, h⟩ := hx w
  obtain ⟨u, j⟩ := hy (v ++ w)
  refine ⟨u ++ v, ?_⟩
  rw [map_add, map_add, wordAction_append, wordAction_append, ← wordAction_append _ v w y]
  exact add _ _ (step u _ h) j

lemma EventuallyIn.add0 {x y : V} (hx : EventuallyIn a (· = 0) x) (hy : EventuallyIn a (· = 0) y) :
    EventuallyIn a (· = 0) (x + y) :=
  hx.add hy (by rintro _ _ rfl; exact map_zero _) (by rintro _ _ rfl rfl; exact zero_add _)

lemma EventuallyIn.addRange {f : V →ₗ[ℂ] W} (st : ∀ s x, f (a s x) = b s (f x))
    {x y : W} (hx : EventuallyIn b (fun z => ∃ t, z = f t) x) (hy : EventuallyIn b (fun z => ∃ t,
          z = f t) y) :
    EventuallyIn b (fun z => ∃ t, z = f t) (x + y) :=
  hx.add hy
    (by rintro w _ ⟨t, rfl⟩; exact ⟨_, (mapWordAction st w t).symm⟩)
    (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (map_add f x y).symm⟩)

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Type} {X Y : Cochain}

abbrev ChainActions (S : Type) (X : Cochain) := S → CohomologyOperator X

abbrev ChainActions.c (p : ChainActions S X) := fun s => (p s).onC

abbrev ChainActions.h (p : ChainActions S X) := fun s => (p s).onCohomology

/-- Elementwise torsion in cohomology, at cycle level. -/
def AcyclicAfterAction (a : S → X →ₗ[ℂ] X) : Prop :=
  ∀ ⦃x⦄, X.d x = 0 → ∃ w y, X.d y = wordAction a w x

lemma ChainActions.word (p : ChainActions S X) (w) (x) (h : X.d x = 0) :
    wordAction p.h w (X.cl x h) =
      X.cl (wordAction p.c w x)
        (by rw [mapWordAction (fun s z => ((p s).commute z).symm), h, map_zero]) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change (p s).onCohomology (wordAction p.h w _) = _
    rw [ih, (p s).apply_class]; rfl

lemma acyclicAfterAction_iff (p : ChainActions S X) :
    AcyclicAfterAction p.c ↔ ∀ x, ∃ w, wordAction p.h w x = 0 := by
  constructor
  · intro h x
    obtain ⟨x, hx, rfl⟩ := X.surj x
    obtain ⟨w, y, hy⟩ := h hx
    exact ⟨w, (p.word w x hx).trans ((X.cl_eq0 _).mpr ⟨y, hy⟩)⟩

  · intro h x hx
    obtain ⟨w, hw⟩ := h (X.cl x hx)
    rw [p.word] at hw
    exact ⟨w, (X.cl_eq0 _).mp hw⟩

abbrev Cone (f : Hom X Y) := Cochain.bundle f.cone

def coneAction (f : Hom X Y) (p : ChainActions S X) (q : ChainActions S Y) (s : S) :
    Cone f →ₗ[ℂ] Cone f :=
  (p.c s).prodMap (q.c s)

lemma coneAction_word (f : Hom X Y) (p : ChainActions S X) (q : ChainActions S Y) (w x y) :
    wordAction (coneAction f p q) w (x, y) = (wordAction p.c w x, wordAction q.c w y) := by
  induction w with
  | nil => rfl
  | cons s w ih => exact congrArg (coneAction f p q s) ih

lemma coneAction_step (f : Hom X Y) (p : ChainActions S X) (q : ChainActions S Y)
    (h : ∀ s x, f (p.c s x) = q.c s (f x))
    (s z) : (Cone f).d (coneAction f p q s z) = coneAction f p q s ((Cone f).d z) := by
  rcases z with ⟨x, y⟩
  change (-X.d (p.c s x), f (p.c s x) + Y.d (q.c s y)) =
    (p.c s (-X.d x), q.c s (f x + Y.d y))
  rw [map_neg, map_add, h]
  exact Prod.ext (congrArg Neg.neg ((p s).commute x).symm)
    (congrArg (_ + ·) ((q s).commute y).symm)

lemma saturated_of_acyclicAfterActionCone (f : Hom X Y) (p : ChainActions S X)
    (q : ChainActions S Y)
    (h : ∀ s x, f (p.c s x) = q.c s (f x))
    (ha : AcyclicAfterAction (coneAction f p q)) : Saturated p.h q.h (mapH f) where
  step s x := by
    obtain ⟨x, hx, rfl⟩ := X.surj x
    rw [show p.h s = (p s).onCohomology from rfl, show q.h s = (q s).onCohomology from rfl,
        (p s).apply_class, mapH_cl, mapH_cl, (q s).apply_class]
    exact Y.cl_congr (h s x)
  ker x e := by
    obtain ⟨x, hx, rfl⟩ := X.surj x
    rw [mapH_cl] at e
    obtain ⟨y, hy⟩ := (Y.cl_eq0 _).mp e
    have dz : (Cone f).d (x, -y) = 0 :=
      Prod.ext (show -X.d x = 0 by rw [hx, neg_zero])
        (show f x + Y.d (-y) = 0 by rw [map_neg, hy, add_neg_cancel])
    obtain ⟨w, ⟨u, v⟩, eq⟩ := ha dz
    rw [coneAction_word] at eq
    refine ⟨w, (p.word _ _ _).trans ((X.cl_eq0 _).mpr ⟨-u, ?_⟩)⟩
    rw [map_neg]
    exact congrArg Prod.fst eq
  sur y := by
    obtain ⟨y, hy, rfl⟩ := Y.surj y
    have dz : (Cone f).d (0, y) = 0 :=
      Prod.ext (show -X.d 0 = 0 by simp) (show f 0 + Y.d y = 0 by simp [hy])

    obtain ⟨w, ⟨u, v⟩, eq⟩ := ha dz
    rw [coneAction_word, map_zero] at eq
    have du : X.d u = 0 := neg_eq_zero.mp (congrArg Prod.fst eq)
    have dv : f u + Y.d v = wordAction q.c w y := congrArg Prod.snd eq
    refine ⟨w, X.cl u du, ?_⟩
    rw [q.word, mapH_cl]
    exact (Y.cl_eq ..).mpr ⟨v, by rw [← dv, add_sub_cancel_left]⟩

lemma acyclicAfterActionCone_of_saturated (f : Hom X Y) (p : ChainActions S X)
    (q : ChainActions S Y)
    (h : ∀ s x, f (p.c s x) = q.c s (f x))
    (sat : Saturated p.h q.h (mapH f)) : AcyclicAfterAction (coneAction f p q) := by
  rintro ⟨x, y⟩ dz
  have hx : X.d x = 0 := neg_eq_zero.mp (congrArg Prod.fst dz)
  have hy : f x + Y.d y = 0 := congrArg Prod.snd dz
  have hx0 : mapH f (X.cl x hx) = 0 := by
    rw [mapH_cl]
    exact (Y.cl_eq0 _).mpr ⟨-y, by rw [map_neg, ← eq_neg_of_add_eq_zero_left hy]⟩
  obtain ⟨w, ew⟩ := sat.ker _ hx0
  rw [p.word] at ew
  obtain ⟨u, hu⟩ := (X.cl_eq0 _).mp ew
  have dy : Y.d (wordAction q.c w y + f u) = 0 := by
    rw [map_add, mapWordAction (fun s z => ((q s).commute z).symm), ← show f (X.d u) =
        Y.d (f u) from f.comm u, hu,
        mapWordAction h, ← map_add, add_comm (Y.d y), hy, map_zero]

  obtain ⟨v, a, ev⟩ := sat.sur (Y.cl _ dy)
  obtain ⟨a, da, rfl⟩ := X.surj a
  rw [q.word, mapH_cl] at ev
  obtain ⟨b, db⟩ := (Y.cl_eq ..).mp ev
  refine ⟨v ++ w, (a - wordAction p.c v u, b), ?_⟩
  rw [coneAction_word, wordAction_append, wordAction_append]
  change (-X.d (a - wordAction p.c v u), f (a - wordAction p.c v u) + Y.d b) = _
  rw [map_sub, da, mapWordAction (fun s z => ((p s).commute z).symm), hu, zero_sub, neg_neg,
      f.map_sub, db, mapWordAction h, map_add]
  congr 1
  abel

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

section

variable {S : Type} {X : Cochain} {A : ℕ → Cochain} (B : LayerFiltration A X)
    (a : S → X →ₗ[ℂ] X) (b : ∀ n, S → A n →ₗ[ℂ] A n)
    (act : ∀ n s x, a s (B.put n x) = B.put n (b n s x))

include act

lemma wordAction_short {n x} (t : B.Below n x) (w) : B.Below n (wordAction a w x) := by
  induction n generalizing x with
  | zero => unfold LayerFiltration.Below at *; rw [t,map_zero]
  | succ n ih =>
    obtain ⟨r, y, rfl, e⟩ := t
    rw [map_add, ← mapWordAction (fun s y => (act n s y).symm)]
    exact ⟨_, _, rfl, ih e⟩

lemma acyclicAfterAction_total
    (step : ∀ s x, X.d (a s x) = a s (X.d x))
    (e : ∀ x, B.Finite x) (v : ∀ n, AcyclicAfterAction (b n)) : AcyclicAfterAction a := by
  intro z hz
  obtain ⟨n, w⟩ := e z
  induction n generalizing z with
  | zero => unfold LayerFiltration.Below at w; subst z; exact ⟨[],0,map_zero _⟩
  | succ n ih =>
    obtain ⟨x, y, rfl, w⟩ := w
    have top := B.top_closed n x y w hz
    obtain ⟨r, t, ht⟩ := v n top
    let u := (-1 : ℂ)^n • t
    obtain ⟨q, hq, eq⟩ := B.delta n u

    have d : (-1 : ℂ)^n • (A n).d u = wordAction (b n) r y := by
      unfold u; rw [map_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, ht]
    rw [d] at eq
    let rest := wordAction a r (x+B.put n y) - X.d (B.put n u)
    have small : B.Below n rest := by
      dsimp only [rest]
      rw [map_add, ← mapWordAction (fun s y => (act n s y).symm), eq, add_sub_add_right_eq_sub]
      exact B.sub (wordAction_short B a b act w r) hq
    have dz : X.d rest = 0 := by
      unfold rest; rw [map_sub, mapWordAction step, hz, map_zero, X.dd, sub_zero]
    obtain ⟨l, g, hg⟩ := ih dz small
    rw [show rest = _ - _ from rfl, map_sub] at hg
    refine ⟨l ++ r, g+wordAction a l (B.put n u), ?_⟩
    rw [map_add, mapWordAction step, hg, sub_add_cancel, wordAction_append]

end

open DoubleComplex
variable (D E : DoubleComplex)

private abbrev LayerPair (n : ℕ) : Type := (D.lv n).V × (E.lv n).V

private abbrev TotalPair : Type := D.tot.V × E.tot.V

private def includeLayer (n) : Saturation.LayerPair D E n →ₗ[ℂ] Saturation.TotalPair D E :=
  ((-1 : ℂ)^n • (D.inc n)).prodMap (E.inc n)

private lemma project_includeLayer (n x) :
    (((-1 : ℂ)^n • D.get n).prodMap (E.get n)) (includeLayer D E n x) = x := by
  change ((-1 : ℂ)^n • D.get n ((-1 : ℂ)^n • D.inc n x.1), E.get n (E.inc n x.2)) = x
  rw [map_smul, get_same, get_same, smul_smul, ← mul_pow]; simp

private lemma project_other (n m x) (h : n ≠ m) :
    (((-1 : ℂ)^n • D.get n).prodMap (E.get n)) (includeLayer D E m x) = 0 := by
  change ((-1 : ℂ)^n • D.get n ((-1 : ℂ)^m • D.inc m x.1), E.get n (E.inc m x.2)) = 0
  rw [map_smul, get_else, get_else, smul_zero, smul_zero]
  · rfl
  all_goals exact h

variable {D E} (f : DoubleComplex.Arrow D E)

private lemma bottom (x) :
    f.onTot.cone.d (includeLayer D E 0 x) = includeLayer D E 0 ((f.f 0).cone.d x) := by
  simp only [includeLayer, LinearMap.prodMap_apply, pow_zero, one_smul, CochainMap.cone_d_apply]
  simp only [d_base, Arrow.onTot_inc, map_neg, map_add]

private lemma step (n) (x : Saturation.LayerPair D E (n+1)) :
    f.onTot.cone.d (includeLayer D E (n+1) x) =
      includeLayer D E n (D.bd n x.1, E.bd n x.2) +
      includeLayer D E (n+1) ((-1 : ℂ)^(n+1) • (f.f _).cone.d x) := by
  rw [map_smul]
  simp only [includeLayer, LinearMap.prodMap_apply, LinearMap.smul_apply, CochainMap.cone_d_apply]
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_smul, d_succ, CochainMap.map_smul, Arrow.onTot_inc, map_neg, map_add]
  simp only [smul_add, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_add, neg_neg, Cochain.d]
  refine ⟨True.intro, ?_⟩; abel

private def filtered :
    LayerFiltration (fun n => Cochain.bundle (f.f n).cone) (Cochain.bundle f.onTot.cone) where
  put := includeLayer D E
  out n := ((-1 : ℂ)^n • D.get n).prodMap (E.get n)
  take := project_includeLayer D E
  drop n m h x := project_other D E m n x h.ne.symm
  base := bottom f
  succ n x := ⟨_, Saturation.step f n x⟩

private lemma finite_left (x : D.tot) : (Saturation.filtered f).Finite (x, 0) := by
  induction x using D.induction with
  | _zero => exact ⟨_,(Saturation.filtered f).zero_below 0⟩
  | _add x y hx hy =>
    have e : ((x+y, 0) : Saturation.TotalPair D E) = (x, 0) + (y, 0) :=
      Prod.ext rfl (add_zero _).symm
    exact e ▸ LayerFiltration.Finite.add _ hx hy
  | _inc n x =>
    have s : (Saturation.filtered f).put n ((-1 : ℂ)^n • x, 0) = (D.inc n x, 0) := by
      change ((-1 : ℂ)^n • D.inc n ((-1 : ℂ)^n • x), E.inc n 0) = _
      simp [smul_smul, ← mul_pow]
    rw [← s]
    exact ⟨_, (Saturation.filtered f).put_below ..⟩

private lemma finite_right (x : E.tot) : (Saturation.filtered f).Finite (0, x) := by
  induction x using E.induction with
  | _zero => exact ⟨_,(Saturation.filtered f).zero_below 0⟩
  | _add x y hx hy =>
    have e : ((0, x+y) : Saturation.TotalPair D E) = (0, x) + (0, y) :=
      Prod.ext (add_zero _).symm rfl
    exact e ▸ LayerFiltration.Finite.add _ hx hy
  | _inc n x =>
    have s : (Saturation.filtered f).put n (0, x) = (0, E.inc n x) := by
      change ((-1 : ℂ)^n • D.inc n 0, E.inc n x) = (0, E.inc n x)
      simp
    rw [← s]
    exact ⟨_, (Saturation.filtered f).put_below ..⟩

structure FilteredAction (S : Type) (D : DoubleComplex) where
  total : ChainActions S D.tot
  layer : ∀ n, ChainActions S (D.lv n)
  commutes_inclusion : ∀ n s x, total.c s (D.inc n x) = D.inc n ((layer n).c s x)

variable {S : Type}

lemma saturated_filtered
    (p : FilteredAction S D) (q : FilteredAction S E)
    (st : ∀ n s x, f.f n ((p.layer n).c s x) = (q.layer n).c s (f.f n x))
    (sat : ∀ n, Saturated (p.layer n).h (q.layer n).h (mapH (f.f n))) :
    Saturated p.total.h q.total.h (mapH f.onTot) := by
  have eq : ∀ s x, f.onTot (p.total.c s x) = q.total.c s (f.onTot x) := by
    intro s x
    induction x using D.induction with
    | _zero => simp
    | _add => simp [*]
    | _inc => rw [p.commutes_inclusion,f.onTot_inc,f.onTot_inc,q.commutes_inclusion,st]
  apply saturated_of_acyclicAfterActionCone f.onTot p.total q.total eq
  refine acyclicAfterAction_total (Saturation.filtered f) _ (fun n => coneAction (f.f n) (p.layer n)
      (q.layer n)) ?_
    (coneAction_step f.onTot p.total q.total eq) ?_
    (fun n => acyclicAfterActionCone_of_saturated _ _ _ (st n) (sat n))
  · rintro n s ⟨x, y⟩
    change (p.total.c s ((-1 : ℂ)^n • D.inc n x), q.total.c s (E.inc n y)) =
      ((-1 : ℂ)^n • D.inc n ((p.layer n).c s x), E.inc n ((q.layer n).c s y))
    rw [map_smul, p.commutes_inclusion, q.commutes_inclusion]

  · intro x
    have e : x = ((x.1, 0) : Saturation.TotalPair D E) + (0, x.2) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    exact e ▸ LayerFiltration.Finite.add _ (Saturation.finite_left f x.1)
      (Saturation.finite_right f x.2)

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

private lemma trim
    {S : Type} {X : Cochain} {A : ℕ → Cochain} (B : LayerFiltration A X)
    (a : S → X →ₗ[ℂ] X) (b : ∀ n, S → A n →ₗ[ℂ] A n)
    (act : ∀ n s x, a s (B.put n x) = B.put n (b n s x))
    (step : ∀ s x, X.d (a s x) = a s (X.d x))
    (e : ∀ x, B.Finite x) (v : ∀ n, n ≠ 0 → AcyclicAfterAction (b n))
    (z c) (hz : X.d z = B.put 0 c) :
    ∃ w d g, wordAction a w z = B.put 0 d + X.d g := by
  obtain ⟨n, h⟩ := e z
  induction n generalizing z c with
  | zero =>
    unfold LayerFiltration.Below at h; subst z
    exact ⟨[], 0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, rfl, h⟩ := h
    by_cases hn : n = 0
    · subst n
      unfold LayerFiltration.Below at h; subst x
      exact ⟨[], y, 0, by simp [wordAction]⟩
    have top : (A n).d y = 0 := by
      obtain ⟨q, hq, eq⟩ := B.delta n y
      have j := congrArg (B.out n) hz

      rw [B.drop 0 n (Nat.pos_of_ne_zero hn), map_add X.d, eq, map_add, map_add, B.take,
        B.high le_rfl (B.d_below h), B.high le_rfl hq, zero_add, zero_add, smul_eq_zero] at j
      exact j.resolve_left (pow_ne_zero n (by simp))
    obtain ⟨r, t, ht⟩ := v n hn top
    let u := (-1 : ℂ)^n • t
    obtain ⟨q, hq, eq⟩ := B.delta n u
    have d : (-1 : ℂ)^n • (A n).d u = wordAction (b n) r y := by
      unfold u; rw [map_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, ht]
    rw [d] at eq
    let rest := wordAction a r (x+B.put n y) - X.d (B.put n u)
    have small : B.Below n rest := by
      dsimp only [rest]
      rw [map_add, ← mapWordAction (fun s y => (act n s y).symm), eq, add_sub_add_right_eq_sub]
      exact B.sub (wordAction_short B a b act h r) hq
    have dz : X.d rest = B.put 0 (wordAction (b 0) r c) := by
      unfold rest
      rw [map_sub, mapWordAction step, hz, X.dd, sub_zero, mapWordAction
          (fun s y => (act 0 s y).symm)]
    obtain ⟨l, d, g, hg⟩ := ih _ _ dz small
    rw [show rest = _ - _ from rfl, map_sub] at hg
    refine ⟨l ++ r, d, g+wordAction a l (B.put n u), ?_⟩
    rw [map_add X.d, mapWordAction step, ← add_assoc, ← hg, sub_add_cancel, wordAction_append]

lemma FilteredAction.saturatedBase {S : Type} {D : DoubleComplex}
    (p : FilteredAction S D)
    (v : ∀ n x, ∃ w, wordAction (p.layer (n+1)).h w x = 0) :
    Saturated (p.layer 0).h p.total.h (mapH D.base) := by
  have step : ∀ s x, D.tot.d (p.total.c s x) = p.total.c s (D.tot.d x) :=
    fun s x => ((p.total s).commute x).symm
  have aux (z c) (hz : D.tot.d z = D.inc 0 c) :
      ∃ w d, ((D.lv 0).d d = wordAction (p.layer 0).c w c) ∧
      ∃ g, wordAction p.total.c w z = D.inc 0 d + D.tot.d g := by
    have h (n) (hn : n ≠ 0) : AcyclicAfterAction (p.layer n).c := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => exact (acyclicAfterAction_iff _).mpr (v n)
    obtain ⟨w, d, g, e⟩ :=
      trim D.filtration p.total.c _ p.commutes_inclusion step D.filtrationFinite h z c hz
    refine ⟨w, d, ?_, g, e⟩
    have j := congrArg D.tot.d e
    change _ = D.tot.d (D.inc 0 d + _) at j
    rw [map_add, D.d_base, Cochain.dd, add_zero, mapWordAction step, hz,
        ← mapWordAction (fun s y => (p.commutes_inclusion 0 s y).symm)] at j
    simpa only [D.get_same] using congrArg (D.get 0) j.symm
  constructor

  · intro s x
    obtain ⟨x, _, rfl⟩ := (D.lv 0).surj x
    dsimp only [ChainActions.h]
    rw [CohomologyOperator.apply_class, mapH_cl, mapH_cl, CohomologyOperator.apply_class]
    exact D.tot.cl_congr (p.commutes_inclusion 0 s x).symm
  · intro x e
    obtain ⟨x, _, rfl⟩ := (D.lv 0).surj x
    obtain ⟨z, dz⟩ := (D.tot.cl_eq0 _).mp (by rwa [mapH_cl] at e)
    obtain ⟨w, d, eq, _⟩ := aux z x dz
    exact ⟨w, ((p.layer 0).word ..).trans ((Cochain.cl_eq0 ..).mpr ⟨d, eq⟩)⟩
  · intro x
    obtain ⟨x, dx, rfl⟩ := D.tot.surj x
    obtain ⟨w, d, dd, g, e⟩ := aux x 0 (by rw [dx, map_zero])
    rw [map_zero] at dd
    refine ⟨w, (D.lv 0).cl d dd, ?_⟩
    rw [p.total.word, mapH_cl]
    apply (D.tot.cl_eq ..).mpr
    exact ⟨g, by rw [e, D.base_apply, add_sub_cancel_left]⟩

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation
