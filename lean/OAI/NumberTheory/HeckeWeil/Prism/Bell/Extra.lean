module

public import OAI.NumberTheory.HeckeWeil.Prism.Bell
public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Routes

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

namespace Bell

lemma cash_zero : (cash 0 : Bell P A) = 1 := by
  apply ext
  intro L
  simpa using eval_cash (1 : Bell P A) 0 L

lemma cash_add (a b : ℝ) : (cash (a + b) : Bell P A) = cash a * cash b := by
  nth_rw 1 [← one_mul (cash (a + b) : Bell P A)]
  nth_rw 1 [← one_mul (cash a : Bell P A)]
  ext
  rw [eval_cash, eval_cash, eval_cash, EReal.coe_add, add_assoc]

lemma cash_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    (cash (∑ i ∈ s, f i) : Bell P A) = ∏ i ∈ s, cash (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cash_zero]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, cash_add, ih]

lemma cash_cancel (x : Bell P A) (a : ℝ) : x * cash a * cash (-a) = x := by
  rw [mul_assoc, ← cash_add, add_neg_cancel, cash_zero, mul_one]

lemma cash_le {a b : ℝ} (h : a ≤ b) : (cash a : Bell P A) ≤ cash b := by
  rw [← one_mul (cash a), ← one_mul (cash b), le_def]
  intro; rw [eval_cash, eval_cash]
  exact add_le_add_right (EReal.coe_le_coe h) _

lemma pay_le_pay_iff {x y : Bell P A} (a : ℝ) : x * cash a ≤ y * cash a ↔ x ≤ y :=
  ⟨fun h => by simpa only [cash_cancel] using mul_le_mul_left h (cash (-a)),
   fun h => mul_le_mul_left h _⟩

/-- `send` as a monoid hom. -/
def sendHom (f : A →ₐ[K] B) : Bell P A →* Bell P B where
  toFun := send f
  map_one' := send_one f
  map_mul' := send_mul f

lemma send_prod (f : A →ₐ[K] B) {ι : Type*} (s : Finset ι) (x : ι → Bell P A) :
    send f (∏ i ∈ s, x i) = ∏ i ∈ s, send f (x i) :=
  map_prod (sendHom f) _ _

omit [Quiet T] [SaleAPI] in
lemma send_comp {C : Type} [CommRing C] [Algebra K C]
    (f : B →ₐ[K] C) (g : A →ₐ[K] B) (x : Bell P A) :
    send f (send g x) = send (f.comp g) x := by
  cases x; rw [send_bell, send_bell, send_bell]; rfl

lemma send_cash (f : A →ₐ[K] B) (c : ℝ) :
    send (P := P) f (cash c) = cash c := by
  rw [cash, cash, send_bell]
  exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl)
    (fun _ => map_one _)

lemma through_cash (f : A →ₗ[K] B) (x : Bell P A) (c : ℝ) :
    through f (x * cash c) = through f x * cash c := by
  cases x
  rw [← bell_shift, through_bell, through_bell, ← bell_shift]

lemma via_cash (f : Feat (A →ₗ[K] B)) (x : Bell P A) (c : ℝ) :
    via f (x * cash c) = via f x * cash c := by
  cases x; rename_i G
  rw [← bell_shift, via_bell, via_bell, ← bell_shift]
  exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
    (fun i => (add_assoc (f.s i.1) (G.s i.2) c).symm) (fun _ => rfl)

/-- Agrees with sale for any representative. -/
def price (x : Bell P K) : EReal := sale P x.rep

lemma eval_scalar (F : Feat K) (L : Feat (K →ₗ[K] K)) :
    (bell P F).eval L = sale P (L.map (· 1)) + sale P F := by
  change sale P (L.onF F) = _
  rw [← sale_mul]
  refine sale_match id id
    ⟨fun _ _ _ => Iff.rfl, fun x _ => ⟨x, rfl⟩, fun x _ => ⟨x, rfl⟩, ?_, fun _ _ => rfl⟩
  intro i
  change L.val i.1 (F.val i.2) = L.val i.1 1 * F.val i.2
  rw [mul_comm]
  simpa using (L.val i.1).map_smul (F.val i.2) 1

lemma scalar_le {F G : Feat K} :
    bell P F ≤ bell P G ↔ sale P F ≤ sale P G := by
  simp only [le_def, eval_scalar]
  refine ⟨fun h => ?_, fun h _ => add_le_add_right h _⟩
  simpa only [sale_one, zero_add] using (show sale P 1 + sale P F ≤ sale P 1 + sale P G from
    h (.pure LinearMap.id))

lemma price_bell (F : Feat K) : price (bell P F) = sale P F :=
  (scalar_le.mp (bell_rep _).le).antisymm (scalar_le.mp (bell_rep _).ge)

@[simp] lemma price_le {x y : Bell P K} : x.price ≤ y.price ↔ x ≤ y := by
  cases x; cases y; rw [price_bell, price_bell, scalar_le]

@[simp] lemma price_inj {x y : Bell P K} : x.price = y.price ↔ x = y := by
  rw [le_antisymm_iff, price_le, price_le, ← le_antisymm_iff]

lemma price_mul (x y : Bell P K) : (x * y).price = x.price + y.price := by
  cases x; cases y; rw [← bell_mul, price_bell, price_bell, price_bell, sale_mul]

lemma price_cash (a : ℝ) : (cash a : Bell P K).price = a := by
  rw [cash, price_bell, sale_shift, sale_one, zero_add]

lemma price_via (x : Bell P A) (L : Feat (A →ₗ[K] K)) :
    (via L x).price = x.eval L := by
  cases x; rw [via_bell, price_bell]; rfl

lemma detach_cash (F : Feat K) {c : ℝ} (h : sale P F = c) :
    bell P (F.map (algebraMap K A)) = cash c := by
  have e : bell P F = cash c := by rw [← price_inj, price_bell, price_cash, h]
  exact (send_bell (Algebra.ofId K A) F).symm.trans (by rw [e, send_cash])

lemma scalar_attach (G : Feat A) (F : Feat K) {c : ℝ} (h : sale P F = c) :
    bell P (F.both G (· • ·)) = bell P G * cash c := by
  rw [← detach_cash F h, mul_comm, ← bell_mul]
  exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
    (fun _ => rfl) (fun i => Algebra.smul_def (F.val i.1) (G.val i.2))

omit [Quiet T] [SaleAPI] in
private lemma contextRoute (L : Feat (A →ₗ[K] K)) {F G : Feat A}
    {I : Type} {f : I → F.X} {g : I → G.X} {a} {c : I → K} {fee}
    (h : Routes T F G fee f g a c) :
    Routes T (L.onF F) (L.onF G) fee (Prod.map id f) (Prod.map id g) a (c ∘ Prod.snd) where
  inj := Function.injective_id.prodMap h.inj
  box := by
    intro x hx hb
    have hn : F.val x.2 ≠ 0 := fun e => hx ((congrArg _ e).trans (map_zero (L.val x.1)))
    obtain ⟨i, hi⟩ := h.box _ hn (fun b => let ⟨j, hj⟩ := hb b; ⟨_, hj.2⟩)
    exact ⟨(x.1, i), Prod.ext rfl hi⟩
  send := fun _ _ _ e => ⟨e.1, h.send e.2⟩
  has := fun _ _ e => h.has e.2
  fin := fun y => ((h.fin y.2).image (fun i => (y.1, i))).subset (by
    rintro i ⟨rfl, hc, hv⟩
    exact ⟨i.2, ⟨rfl, hc, fun e => hv ((congrArg _ e).trans (map_zero (L.val i.1)))⟩, rfl⟩)
  eqn := by
    rintro ⟨x, y⟩
    change L.val x (G.val y) = _
    rw [h.eqn, map_finsum]
    · refine finsum_inj (fun i => ⟨(x, i.1), Prod.ext rfl i.2⟩) ?_ ?_ ?_
      · intro i j e
        exact Subtype.ext (Prod.mk.inj (Subtype.mk.inj e)).2
      · rintro ⟨⟨z, i⟩, e⟩ _
        obtain ⟨hx, hy⟩ : z = x ∧ g i = y := Prod.mk.inj e
        subst z
        exact ⟨⟨i, hy⟩, rfl⟩
      · intro i; exact (L.val x).map_smul _ _
    · exact ((h.fin y).preimage Subtype.val_injective.injOn).subset fun i hn =>
        ⟨i.2, left_ne_zero_of_smul hn, right_ne_zero_of_smul hn⟩
  le := by
    rintro ⟨x, i⟩ hc hv
    change L.s x + G.s (g i) ≤ L.s x + F.s (f i) + shade T (c i) + fee
    have hn : F.val (f i) ≠ 0 := fun e => hv ((congrArg _ e).trans (map_zero (L.val x)))
    linarith [h.le i hc hn]

lemma bell_push_cash {F G : Feat A} {I : Type}
    (f : I → F.X) (g : I → G.X) (a) (c : I → K) {fee}
    (h : Routes T F G fee f g a c) :
    bell P G ≤ bell P F * cash fee := by
  apply le_def.mpr; intro L; rw [eval_cash]
  exact sale_push (contextRoute L h)

lemma bell_push {F G : Feat A} {I : Type}
    (f : I → F.X) (g : I → G.X) (a) (c : I → K)
    (h : Routes T F G 0 f g a c) :
    bell P G ≤ bell P F := by
  simpa only [cash_zero, mul_one] using bell_push_cash (P := P) f g a c h

omit [Quiet T] [SaleAPI] in
@[simp] lemma _root_.OAI.NumberTheory.HeckeWeil.Prism.shade_one (T : Tariff K) : shade T 1 = 0 := by simp [shade]

/-- Keep only outputs obtained as local function of distinct inputs. -/
lemma select_cash {F G : Feat A} (f : G.X → F.X)
    (inj : Function.Injective f)
    (send : ∀ ⦃a x y⦄, F.v.rel a (f x) (f y) → G.v.rel a x y)
    (box : ∀ x, F.val x ≠ 0 → (∀ a, ∃ y, F.v.rel a x (f y)) → x ∈ Set.range f)
    (val : ∀ x, F.val (f x) = G.val x)
    {c : ℝ} (s : ∀ x, F.val (f x) ≠ 0 → G.s x ≤ F.s (f x) + c) :
    bell P G ≤ bell P F * cash c := by
  refine bell_push_cash f id 0 (fun _ => 1) ⟨inj, box, send, fun _ _ _ => rfl, fun y =>
    (Set.finite_singleton y).subset (fun _ h => h.1), ?_, ?_⟩
  · intro y
    rw [finsum_eq_single _ (⟨y, rfl⟩ : {i // id i = y})]
    · simp [val]
    · intro x hn; exact (hn (Subtype.ext x.2)).elim
  · simpa using s

lemma select {F G : Feat A} (f : G.X → F.X)
    (send : ∀ ⦃a x y⦄, F.v.rel a (f x) (f y) → G.v.rel a x y)
    (box : ∀ x, F.val x ≠ 0 → (∀ a, ∃ y, F.v.rel a x (f y)) → x ∈ Set.range f)
    (val : ∀ x, F.val (f x) = G.val x)
    (s : ∀ x, F.val (f x) ≠ 0 → G.s x ≤ F.s (f x)) :
    bell P G ≤ bell P F := by
  have inj : Function.Injective f := fun _ _ e => G.sep fun a => send (by rw [e])
  simpa only [cash_zero, mul_one] using select_cash (P := P) f inj send box val (c := 0)
    (fun _ h => (s _ h).trans (add_zero _).ge)

lemma cut_le (F : Feat A) {t} (h : Box F.v t) :
    bell P (F.cut t) ≤ bell P F :=
  select Subtype.val (fun _ _ _ => id) (mount_cut F h).box (fun _ => rfl) (fun _ _ => le_rfl)

lemma face_le {F : Feat A} {w : F.X → ℝ} (hw : F.v.Score w)
    (hn : ∀ x, F.val x ≠ 0 → 0 ≤ w x) :
    bell P (F.face w) ≤ bell P F := by
  apply le_def.mpr; intro L
  change sale P (L.onF (F.face w)) ≤ sale P (L.onF F)
  let u : (L.onF F).X → ℝ := w ∘ Prod.snd
  refine le_trans ?_ (sale_face (w := u) (hw.comap Prod.snd le_sup_right) ?_)
  · apply le_of_eq
    refine sale_match id id
      ⟨fun _ _ _ => Iff.rfl, fun x _ => ⟨x, rfl⟩, fun x _ => ⟨x, rfl⟩, ?_, fun _ _ => rfl⟩
    intro i
    change L.val i.1 (if w i.2 = 0 then F.val i.2 else 0) =
      if w i.2 = 0 then L.val i.1 (F.val i.2) else 0
    split
    · rfl
    · exact map_zero _
  · intro i hi; exact hn _ fun e => hi ((congrArg _ e).trans (map_zero (L.val i.1)))

lemma detach_fan (a : Site) (I : Type) [Nonempty I] :
    bell P (.atom a (fun _ : I => 0) (fun _ => (1 : A))) = 1 := by
  let E := Feature.atom a (fun _ : I => 0) (fun _ => (1 : K))
  calc
    _ = bell P (E.map (algebraMap K A)) := by
      exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl)
        (fun _ => (map_one _).symm)
    _ = cash 0 := detach_cash E (by simp [E, sale_atom])
    _ = _ := cash_zero

/-- General fan at site a. -/
lemma fan_cash {F G : Feat A} (a : Site) (I : Type) [Nonempty I]
    (g : F.X × I → G.X) (c : F.X × I → K)
    (send : ∀ ⦃b⦄ (x y : F.X × I), F.v.rel b x.1 y.1 → (b = a → x.2 = y.2) →
      G.v.rel b (g x) (g y))
    (has : ∀ x y : F.X × I, F.v.rel a x.1 y.1 → x.2 = y.2 → c x = c y)
    (fin : ∀ y, {x | g x = y ∧ c x ≠ 0 ∧ F.val x.1 ≠ 0}.Finite)
    (val : ∀ y, G.val y = ∑ᶠ x : {x // g x = y}, c x.1 • F.val x.1.1)
    {fee : ℝ} (le : ∀ x, c x ≠ 0 → F.val x.1 ≠ 0 → G.s (g x) ≤ F.s x.1 + shade T (c x) + fee) :
    bell P G ≤ bell P F * cash fee := by
  rw [← mul_one (bell P F), ← detach_fan a I, ← bell_mul]
  refine bell_push_cash id g a c ⟨Function.injective_id, fun x _ _ => ⟨x, rfl⟩,
    fun b x y e => send _ _ e.1 e.2,
    fun x y e => has _ _ e.1 (e.2 rfl), ?_, ?_, ?_⟩
  · exact fun y => (fin y).subset fun x hx =>
      ⟨hx.1, hx.2.1, (mul_one _).symm.trans_ne hx.2.2⟩
  · intro y; rw [val]
    exact finsum_congr fun x => congrArg _ (mul_one _).symm
  · intro x hc hx
    change _ ≤ F.s x.1 + 0 + _ + _
    rw [add_zero]
    exact le x hc ((mul_one _).symm.trans_ne hx)

/-- Gate on a fiber. -/
lemma gate_cash {F G : Feat A} (a : Site) {I J X : Type} [Nonempty J]
    (f : X × I ≃ F.X) (g : X × J ≃ G.X) (c : I → J → K)
    (send : ∀ ⦃b x x' i i' j j'⦄, F.v.rel b (f (x, i)) (f (x', i')) → (b = a → j = j') →
      G.v.rel b (g (x, j)) (g (x', j')))
    (has : ∀ ⦃x x' i i'⦄, F.v.rel a (f (x, i)) (f (x', i')) → i = i')
    (fin : ∀ x j, {i | c i j ≠ 0 ∧ F.val (f (x, i)) ≠ 0}.Finite)
    (val : ∀ x j, G.val (g (x, j)) = ∑ᶠ i, c i j • F.val (f (x, i)))
    {fee : ℝ} (le : ∀ x i j, c i j ≠ 0 → F.val (f (x, i)) ≠ 0 →
      G.s (g (x, j)) ≤ F.s (f (x, i)) + shade T (c i j) + fee) :
    bell P G ≤ bell P F * cash fee := by
  let φ : F.X × J → G.X := fun p => g ((f.symm p.1).1, p.2)
  refine fan_cash a J φ (fun p => c (f.symm p.1).2 p.2) ?_ ?_ ?_ ?_ ?_
  · intro b x y h e
    exact send (i := (f.symm x.1).2) (i' := (f.symm y.1).2) (by simpa) e
  · intro x y h e
    exact congrArg₂ c (has (x := (f.symm x.1).1) (x' := (f.symm y.1).1) (by simpa)) e
  · intro y
    obtain ⟨⟨x, j⟩, rfl⟩ := g.surjective y
    refine ((fin x j).image (fun i => (f (x, i), j))).subset ?_
    intro p hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (g.injective hp.1)
    exact ⟨(f.symm p.1).2, ⟨hp.2.1, by simpa using hp.2.2⟩, by simp⟩
  · intro y
    obtain ⟨⟨x, j⟩, rfl⟩ := g.surjective y
    rw [val]
    refine finsum_inj (fun i => ⟨(f (x, i), j), by simp [φ]⟩) ?_ ?_ (by simp)
    · intro i k e; exact (Prod.mk.inj (f.injective (Prod.mk.inj (Subtype.mk.inj e)).1)).2
    · rintro ⟨p, hp⟩ _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (g.injective hp)
      exact ⟨(f.symm p.1).2, Subtype.ext (by simp)⟩
  · intro p; simpa [φ] using le (f.symm p.1).1 (f.symm p.1).2 p.2

lemma gate_zero {F G : Feat A} (a : Site) {I J X : Type} [Nonempty J]
    (f : X × I ≃ F.X) (g : X × J ≃ G.X) (c : I → J → K)
    (send : ∀ ⦃b x x' i i' j j'⦄, F.v.rel b (f (x, i)) (f (x', i')) → (b = a → j = j') →
      G.v.rel b (g (x, j)) (g (x', j')))
    (has : ∀ ⦃x x' i i'⦄, F.v.rel a (f (x, i)) (f (x', i')) → i = i')
    (fin : ∀ x j, {i | c i j ≠ 0 ∧ F.val (f (x, i)) ≠ 0}.Finite)
    (val : ∀ x j, G.val (g (x, j)) = ∑ᶠ i, c i j • F.val (f (x, i)))
    (le : ∀ x i j, c i j ≠ 0 → F.val (f (x, i)) ≠ 0 →
      G.s (g (x, j)) ≤ F.s (f (x, i)) + shade T (c i j)) :
    bell P G ≤ bell P F := by
  rw [← mul_one (bell P F), ← cash_zero]
  exact gate_cash a f g c send has fin val (by simpa using le)

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
