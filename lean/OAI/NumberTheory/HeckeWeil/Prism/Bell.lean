module

public import OAI.NumberTheory.HeckeWeil.Prism.FeatureAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

variable {K A B : Type} [Field K] {T : Tariff K}
variable [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- Transform a feature by a feature of operators. -/
@[reducible] def Feature.onF (F : Feat (A →ₗ[K] B)) (G : Feat A) : Feat B :=
  F.both G fun f x => f x

/-- Price of a feature under a functional context. -/
def Feature.run (G : Feat A) (P : Price Site T) (F : Feat (A →ₗ[K] K)) : EReal :=
  sale P (F.onF G)

/-- A bell packet, evaluated by every functional context. -/
def Bell (P : Price Site T) (A : Type) [CommRing A] [Algebra K A] : Type 1 :=
  Set.range (fun G : Feat A => G.run P)

variable {P : Price Site T}

/-- Bell of a packet. -/
def bell (P : Price Site T) (F : Feat A) : Bell P A := ⟨_, F, rfl⟩

namespace Bell

/-- Price against this test context. -/
def eval (b : Bell P A) (F : Feat (A →ₗ[K] K)) : EReal := b.1 F

lemma eval_bell (F : Feat A) : (bell P F).eval = F.run P := rfl

@[ext] lemma ext {x y : Bell P A} (h : ∀ F, x.eval F = y.eval F) : x = y :=
  Subtype.ext (funext h)

instance : PartialOrder (Bell P A) := inferInstanceAs (PartialOrder (Set.range _))

lemma le_def {x y : Bell P A} : x ≤ y ↔ ∀ F, x.eval F ≤ y.eval F := .rfl

/-- Representative packet. -/
def rep (x : Bell P A) : Feat A := x.2.choose

lemma bell_rep (x : Bell P A) : bell P x.rep = x := Subtype.ext x.2.choose_spec

@[elab_as_elim, cases_eliminator]
theorem cases {motive : Bell P A → Prop} (x : Bell P A) (mk : ∀ F, motive (bell P F)) :
    motive x :=
  x.bell_rep ▸ mk _

instance : Mul (Bell P A) := ⟨fun x y => bell P (x.rep * y.rep)⟩

instance : One (Bell P A) := ⟨bell P 1⟩

/-- Pure bell scalar: multiplying by this adds c to test prices. -/
def cash (c : ℝ) : Bell P A := bell P ((1 : Feat A).shift c)

/-- Transform by a feature of linear maps. -/
def via (F : Feat (A →ₗ[K] B)) (x : Bell P A) : Bell P B := bell P (F.onF x.rep)

/-- Map across a plain linear map. -/
def through (f : A →ₗ[K] B) (x : Bell P A) : Bell P B := bell P (x.rep.map f)

/-- Map across an algebra map. -/
def send (f : A →ₐ[K] B) (x : Bell P A) : Bell P B := x.through f.toLinearMap

lemma through_bell (f : A →ₗ[K] B) (F : Feat A) :
    through f (bell P F) = bell P (F.map f) := by
  apply ext; intro L
  exact congrFun (congrArg eval (bell_rep (bell P F))) (L.map (·.comp f))

lemma through_mono (f : A →ₗ[K] B) : Monotone (through (P := P) f) := by
  intro x y; cases x; cases y; intro h
  rw [through_bell, through_bell]
  exact fun L => h (L.map (·.comp f))

lemma send_bell (f : A →ₐ[K] B) (F : Feat A) :
    send f (bell P F) = bell P (F.map f) := through_bell _ _

lemma send_mono (f : A →ₐ[K] B) : Monotone (send (P := P) f) := through_mono _

section Rules

variable [Quiet T] [SaleAPI]

lemma eq_match {F G : Feat A} {I : Type} (f : I → F.X) (g : I → G.X)
    (h : MatchFeatures F G f g) : bell P F = bell P G := by
  apply ext; intro L
  change sale P (L.onF F) = sale P (L.onF G)
  refine sale_match (Prod.map id f) (Prod.map id g) ?_
  constructor
  · exact fun a i j => and_congr Iff.rfl (h.rel a i.2 j.2)
  · rintro ⟨l, x⟩ hn
    change L.val l (F.val x) ≠ 0 at hn
    obtain ⟨i, rfl⟩ := h.fst x (fun e => hn (by rw [e, map_zero]))
    exact ⟨(l, i), rfl⟩
  · rintro ⟨l, x⟩ hn
    change L.val l (G.val x) ≠ 0 at hn
    obtain ⟨i, rfl⟩ := h.snd x (fun e => hn (by rw [e, map_zero]))
    exact ⟨(l, i), rfl⟩
  · exact fun i => congrArg (L.val i.1) (h.val i.2)
  · intro i hn
    change L.val i.1 (F.val (f i.2)) ≠ 0 at hn
    exact congrArg (L.s i.1 + ·) (h.s i.2 (fun e => hn (by rw [e, map_zero])))

lemma eq_congr {F G : Feat A} (f : F.X → G.X) (surj : Function.Surjective f)
    (rel : ∀ a i j, F.v.rel a i j ↔ G.v.rel a (f i) (f j))
    (s : ∀ i, F.s i = G.s (f i)) (val : ∀ i, F.val i = G.val (f i)) :
    bell P F = bell P G :=
  eq_match id f ⟨rel, fun x _ => ⟨x, rfl⟩, fun x _ => surj x, val, fun i _ => s i⟩

lemma run_onF (L : Feat (B →ₗ[K] K)) (F : Feat (A →ₗ[K] B)) (G : Feat A) :
    (F.onF G).run P L = G.run P (L.both F (fun l f => l.comp f)) := by
  unfold Feature.run
  refine sale_match id (fun i => ((i.1, i.2.1), i.2.2))
    ⟨fun a i j => and_assoc.symm, fun i _ => ⟨i, rfl⟩,
      fun i _ => ⟨(i.1.1, i.1.2, i.2), rfl⟩, fun i => rfl, fun i _ => ?_⟩
  exact (add_assoc (L.s i.1) (F.s i.2.1) (G.s i.2.2)).symm

lemma onF_mono (F : Feat (A →ₗ[K] B)) {G H : Feat A} (h : bell P G ≤ bell P H) :
    bell P (F.onF G) ≤ bell P (F.onF H) := by
  apply le_def.mpr; intro L
  simp only [eval_bell, run_onF]
  exact h _

lemma via_bell (F : Feat (A →ₗ[K] B)) (G : Feat A) :
    via F (bell P G) = bell P (F.onF G) :=
  le_antisymm (onF_mono _ (bell_rep _).le) (onF_mono _ (bell_rep _).ge)

lemma via_mono (F : Feat (A →ₗ[K] B)) : Monotone (via (P := P) F) := by
  intro x y; cases x; cases y; intro h
  rw [via_bell, via_bell]
  exact onF_mono _ h

private lemma times_left (F : Feat A) {G H : Feat A} (h : bell P G ≤ bell P H) :
    bell P (F * G) ≤ bell P (F * H) :=
  onF_mono (F.map (LinearMap.mul K A)) h

private lemma commute (F G : Feat A) : bell P (F * G) = bell P (G * F) := by
  refine eq_congr (fun i => (i.2, i.1)) (fun i => ⟨(i.2, i.1), rfl⟩)
    (fun _ _ _ => and_comm) (fun i => add_comm (F.s i.1) (G.s i.2)) ?_
  exact fun i => mul_comm (F.val i.1) (G.val i.2)

private lemma times_both {F G H I : Feat A} (h : bell P F ≤ bell P H) (i : bell P G ≤ bell P I) :
    bell P (F * G) ≤ bell P (H * I) := by
  apply (times_left F i).trans
  rw [commute F I, commute H I]
  exact times_left _ h

lemma bell_mul (F G : Feat A) :
    bell P (F * G) = bell P F * bell P G :=
  le_antisymm (times_both (bell_rep _).ge (bell_rep _).ge)
    (times_both (bell_rep _).le (bell_rep _).le)

private lemma bell_one (F : Feat A) :
    bell P (F * 1) = bell P F := by
  refine eq_congr (fun i => i.1) (fun i => ⟨(i, ()), rfl⟩)
    (fun _ _ _ => and_iff_left_of_imp (fun _ => trivial)) ?_ ?_
  · exact fun i => add_zero (F.s i.1)
  · exact fun i => mul_one (F.val i.1)

instance : CommMonoid (Bell P A) where
  mul_one := by
    intro x; cases x
    exact (bell_mul _ 1).symm.trans (bell_one _)
  one_mul := by
    intro x; cases x
    exact (bell_mul 1 _).symm.trans ((commute _ _).trans (bell_one _))
  mul_comm := by
    intro x y; cases x; cases y
    rw [← bell_mul, ← bell_mul, commute]

  mul_assoc := by
    intro x y z; cases x; cases y; cases z
    rename_i F G H
    rw [← bell_mul, ← bell_mul, ← bell_mul, ← bell_mul]
    refine eq_congr (fun i => (i.1.1, i.1.2, i.2))
      (fun i => ⟨((i.1, i.2.1), i.2.2), rfl⟩)
      (fun _ _ _ => and_assoc)
      (fun i => add_assoc (F.s i.1.1) (G.s i.1.2) (H.s i.2)) ?_
    exact fun i => mul_assoc (F.val i.1.1) (G.val i.1.2) (H.val i.2)

instance : IsOrderedMonoid (Bell P A) where
  mul_le_mul_left := by
    intro x y h z; cases x; cases y; cases z
    rw [← bell_mul, ← bell_mul]
    exact times_both h le_rfl

lemma bell_shift (F : Feat A) (r : ℝ) :
    bell P (F.shift r) = bell P F * cash r := by
  rw [cash, ← bell_mul]; symm
  refine eq_congr (fun i => i.1) (fun i => ⟨(i, ()), rfl⟩)
    (fun _ _ _ => and_iff_left_of_imp (fun _ => trivial)) ?_ ?_
  · exact fun i => congrArg (F.s i.1 + ·) (zero_add r)
  · exact fun i => mul_one (F.val i.1)

lemma eval_cash (x : Bell P A) (r : ℝ) (L : Feat (A →ₗ[K] K)) :
    (x * cash r).eval L = x.eval L + r := by
  cases x with | mk F =>
  rw [← bell_shift]
  change sale P (L.onF (F.shift r)) = sale P (L.onF F) + r
  rw [← sale_shift]
  refine sale_match id id
    ⟨fun _ _ _ => Iff.rfl, fun i _ => ⟨i, rfl⟩, fun i _ => ⟨i, rfl⟩,
      fun i => rfl, fun i _ => ?_⟩
  exact (add_assoc (L.s i.1) (F.s i.2) r).symm

lemma via_one {F : Feat (A →ₗ[K] B)} :
    via F (1 : Bell P A) = bell P (F.map (· 1)) := by
  refine (via_bell F 1).trans ?_
  exact eq_congr (fun i => i.1) (fun i => ⟨(i, ()), rfl⟩)
    (fun _ _ _ => and_iff_left_of_imp (fun _ => trivial))
    (fun i => add_zero (F.s i.1)) (fun i => rfl)

lemma via_mul_send {F : Feat (A →ₗ[K] B)} {f : B →ₐ[K] A}
    (h : ∀ i a b, F.val i (a * f b) = F.val i a * b)
    (x : Bell P A) (y : Bell P B) :
    via F (x * y.send f) = via F x * y := by
  cases x; cases y
  rename_i G H
  rw [send_bell, ← bell_mul, via_bell, via_bell, ← bell_mul]
  refine eq_congr (fun i => ((i.1, i.2.1), i.2.2)) (fun i => ⟨(i.1.1, i.1.2, i.2), rfl⟩)
    (fun _ _ _ => and_assoc.symm)
    (fun i => (add_assoc (F.s i.1) (G.s i.2.1) (H.s i.2.2)).symm)
    (fun i => h i.1 (G.val i.2.1) (H.val i.2.2))

lemma send_mul (f : A →ₐ[K] B) (x y : Bell P A) :
    (x * y).send f = x.send f * y.send f := by
  cases x; cases y
  rename_i F G
  rw [← bell_mul, send_bell, send_bell, send_bell, ← bell_mul]
  exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl)
    (fun i => map_mul f (F.val i.1) (G.val i.2))

lemma send_one (f : A →ₐ[K] B) : send (P := P) f 1 = 1 :=
  (send_bell f 1).trans (eq_congr id Function.surjective_id
    (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => map_one f))

lemma bell_prod {I : Type} [i : Fintype I] (F : I → Feat A) :
    bell P (Feature.prod F) = ∏ i, bell P (F i) := by
  revert F
  refine @Fintype.induction_empty_option
    (fun J [Fintype J] => ∀ F : J → Feat A, bell P (Feature.prod F) = ∏ j, bell P (F j))
    ?_ ?_ ?_ I i
  · intro α β _ e h F
    let := Fintype.ofEquiv β e.symm
    rw [← e.prod_comp, ← h (fun i => F (e i))]
    refine eq_congr (fun x i => x (e i))
      ((e.symm.piCongrLeft' fun j => (F j).X).surjective) ?_ ?_ ?_
    · intro a x y
      exact e.symm.forall_congr_left
    · exact fun x => (e.sum_comp (fun i => (F i).s (x i))).symm
    · exact fun x => (e.prod_comp (fun i => (F i).val (x i))).symm
  · intro F
    rw [Fintype.prod_empty]
    change _ = bell P 1
    refine eq_congr (fun _ => ()) (fun _ => ⟨fun i => PEmpty.elim i, rfl⟩)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ i => PEmpty.elim i⟩) ?_ ?_
    · intro i; exact Fintype.sum_empty (fun a => (F a).s (i a))
    · intro i; exact Fintype.prod_empty (fun a => (F a).val (i a))
  · intro α _ h F
    rw [Fintype.prod_option, ← h (fun i => F (some i)), ← bell_mul]
    refine eq_congr (fun x => (x none, fun i => x (some i)))
      Equiv.piOptionEquivProd.surjective (fun _ _ _ => Option.forall) ?_ ?_
    · exact fun i => Fintype.sum_option (fun a => (F a).s (i a))
    · exact fun i => Fintype.prod_option (fun a => (F a).val (i a))

end Rules

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
