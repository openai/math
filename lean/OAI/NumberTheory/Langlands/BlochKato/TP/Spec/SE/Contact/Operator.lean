module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World.Cloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.Finance

/-!
# Operator insertion

Eval at based lifts in a central first scene. Each atom is then a sum of
available central signals times coefficients on the right; the atoms commute,
so we can add all of them. The formal vanishings pass into the resulting sky
by expanding before quotient.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact

open Tap AddMonoidAlgebra World

variable {ι A Row Atom : Type}

section

variable {M R S T : Type} [AddMonoid M] [Ring R] [Ring S] [Ring T]

private lemma agree_word (φ : R →+* T) (ψ : S →+* T)
    {g : Atom → R} {g' : Atom → S} (hg : ∀ a, φ (g a) = ψ (g' a)) (w) :
    φ (FreeMonoid.lift g w) = ψ (FreeMonoid.lift g' w) := by
  have e : φ.toMonoidHom.comp (FreeMonoid.lift g) = ψ.toMonoidHom.comp (FreeMonoid.lift g') := by
    ext a
    simpa using hg a
  exact DFunLike.congr_fun e w

private lemma agree (φ : R →+* T) (ψ : S →+* T)
    {m : Multiplicative M →* R} {m' : Multiplicative M →* S}
    {c : ∀ x a, Commute (m x) a} {c' : ∀ x a, Commute (m' x) a}
    {g : Atom → R} {g' : Atom → S}
    (hm : ∀ x, φ (m x) = ψ (m' x)) (hg : ∀ a, φ (g a) = ψ (g' a)) (p) :
    φ (Poly.eval m c g p) = ψ (Poly.eval m' c' g' p) := by
  rw [← sum_coeff_single p]
  simp only [Finsupp.sum, map_sum, Poly.eval_single, map_mul, map_intCast, hm, agree_word φ ψ hg]

end

variable [Fintype ι]

private lemma map_mon {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : Option ι → R) (x) : φ (mon t x) = mon (φ ∘ t) x := by simp [mon]

private lemma map_subst {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : Option ι → R) (g : Atom → R) (p) :
    φ (sub t g p) = sub (φ ∘ t) (φ ∘ g) p :=
  agree (c' := fun _ _ => mul_comm ..) φ (.id S) (map_mon φ t) (fun _ => rfl) p

variable [Ring A] [Algebra ℚ A] {W V : World ι A Row}

private lemma mon_tap (t : Option ι → W.raw) (h : ℝ)
    (tap : ∀ i, ((t i).val, .mark 0, h) ∈ W.scene)
    {m : Exp ι} (nz : m ≠ 0) :
    ((mon t (.ofAdd m)).val, .mark 0, (∑ i, (m i : ℝ)) * h) ∈ W.scene := by
  let w (s : Finset (Option ι)) := ∏ i ∈ s, t i ^ (m i)
  have bound s : w s ∈ W.mark 0 ((∑ i ∈ s, (m i : ℝ)) * h) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa [w] using W.mark_one 0
    | @insert i s n ih =>
      unfold w
      rw [Finset.prod_insert n, Finset.sum_insert n, add_mul]
      exact W.mark_mul (W.mark_pow ((W.tap_iff _ (apex_world (tap i))).mpr (tap i)) _) ih
  classical
  apply (W.tap_iff _ _).mp (bound .univ)
  obtain ⟨i, mi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! all
    exact nz (funext all)
  rw [show w Finset.univ = t i ^ m i * w (Finset.univ.erase i)
    from (Finset.mul_prod_erase _ (fun j => t j ^ m j) (Finset.mem_univ i)).symm]
  change apex ((t i).val ^ m i * _) = _
  rw [map_mul, map_pow, apex_world (tap i), zero_pow mi, zero_mul]

private def val (W : World ι A Row) : W.raw →+* Signal A Row := W.raw.val.toRingHom

section
variable (cent : ∀ (u : W.raw) g, Commute u.val g)
    (t : Option ι → W.raw)

private def evaluate (cent : ∀ (u : W.raw) g, Commute u.val g) (t : Option ι → W.raw) :
    AddMonoidAlgebra A (Exp ι) →+* Signal A Row :=
  liftNCRingHom singleZeroRingHom
    ((val W).toMonoidHom.comp (mon t)) (fun _ _ => (cent _ _).symm)

private lemma evaluate_single (m : Exp ι) (a : A) :
    evaluate cent t (single m a) = (mon t (.ofAdd m)).val * single 0 a := by
  erw [evaluate, liftNCRingHom_single]
  exact (cent _ _).eq.symm

private lemma evaluate_sum (g) :
    evaluate cent t g = ∑ m ∈ g.coeff.support, (mon t (.ofAdd m)).val * single 0 (g.coeff m) := by
  conv_lhs => rw [← sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, evaluate_single]

private lemma vanishes (l : W.scene ⊆ V.scene)
    (g : Atom → AddMonoidAlgebra A (Exp ι)) (lift : Atom → V.raw)
    (hl : ∀ u, evaluate cent t (g u) = (lift u).val)
    (p) (e : Poly.expand g p = 0) :
    sub (go l ∘ (W.Q ∘ t)) (V.Q ∘ lift) p = 0 := by
  have a : evaluate cent t (Poly.expand g p) = val V (sub (inc l ∘ t) lift p) := by
    apply agree _ _ _ hl
    intro x
    change evaluate cent t (single _ _) = _
    rw [evaluate_single, ← map_mon]
    exact mul_one _
  rw [e, map_zero] at a
  have z : sub (inc l ∘ t) lift p = 0 := Subtype.ext a.symm
  change sub (V.Q ∘ (inc l ∘ t)) _ p = _
  rw [← map_subst, z, map_zero]

variable {P : Plan ι A Row}

private lemma op {d : ℝ} {S} {G}
    (h : ℝ) (tap : ∀ i, ((t i).val, .mark 0, h) ∈ W.scene)
    (g : AddMonoidAlgebra A (Exp ι)) (x : ℝ)
    (pay : ∀ m ∈ g.coeff.support, m ≠ 0 ∧ x ≤ (∑ i, (m i : ℝ)) * h)
    (fence : evaluate cent t g ∈ orth (G ∪ orth G))
    (l : W.scene ⊆ S) (hs : Funded P G d S) :
    Funded P G (d + 0) (insert (evaluate cent t g, .mark 0, x) S) := by
  rw [add_zero]
  refine hs.op (fun m : g.coeff.support => (mon t (.ofAdd m.val)).val)
    (fun m => g.coeff m.val) (fun _ _ => cent _ _) x ?_ _ ?_ fence
  · intro m
    exact l (W.weaker (mon_tap t h tap (pay _ m.property).1) (pay _ m.property).2)
  · rw [evaluate_sum]
    exact (Finset.sum_attach _ (fun m => (mon t (.ofAdd m)).val * single 0 (g.coeff m))).symm

end

variable {P : Plan ι A Row}

omit [Fintype ι] in
private lemma center (f : Funded P Set.univ 0 W.scene) (u : W.raw) (g) : Commute u.val g := by
  have tail_c := f.central (W.based u).choose_spec g
  obtain ⟨q, e⟩ := W.scalar u
  rw [← sub_add_cancel u.val (apex u.val)]
  refine tail_c.add_left ?_
  rw [← e]
  exact Algebra.commutes _ _

public lemma operator (f : Funded P Set.univ 0 W.scene)
    (t : Option ι → W.R) (h : ℝ) (away : ∀ i, W.sky.away (t i))
    (better : ∀ i, W.sky.better 0 h (t i))
    [Finite Atom] (g : Atom → AddMonoidAlgebra A (Exp ι)) (x : Atom → ℝ)
    (comm : ∀ u w, Commute (g u) (g w))
    (pay : ∀ u, ∀ m ∈ (g u).coeff.support, m ≠ 0 ∧ x u ≤ (∑ i, (m i : ℝ)) * h) :
    ∃ (V : World ι A Row) (l : W.scene ⊆ V.scene) (G : Set (Signal A Row)) (lift : Atom → V.R),
      Funded P G 0 V.scene ∧
      (∀ u, lift u ∈ V.sky.v 0 (x u)) ∧
      ∀ p, Poly.expand g p = 0 → sub (go l ∘ t) lift p = 0 := by
  obtain ⟨t, rfl⟩ : ∃ s, W.Q ∘ s = t := by
    choose s e using fun i => W.onto (t i)
    exact ⟨s, funext e⟩
  have tap i := W.tap_of_better (W.away_apex (away i)) (better i)
  let := Fintype.ofFinite Atom
  let eval := evaluate (center f) t
  let G := Set.range (fun u => eval (g u))
  have fence (u) : eval (g u) ∈ orth (G ∪ orth G) := by
    rintro _ (⟨w, rfl⟩ | m)
    · exact (comm u w).map eval
    · exact (m _ ⟨u, rfl⟩).symm
  obtain ⟨V, l, m, v⟩ := (f.fence G).batch
    (fun u => (eval (g u), .mark 0, x u)) (fun _ => 0)
    (fun u _ _ => op (center f) t h tap (g u) (x u) (pay u) (fence u))
  have based (u) : V.Based (eval (g u)) := ⟨_, m u⟩
  let lift := fun u => (based u).raw
  refine ⟨V, l, G, V.Q ∘ lift, by simpa using v, fun u => V.v_of_tap (u := lift u) (m u), ?_⟩
  exact vanishes (center f) t l g lift (fun _ => rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact
