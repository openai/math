module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.OpenFor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Box

/-!
# Calibrated multi-tape cost

For the radix reduction. Single charge unit combining the call count and
circuit cost. Typically one unit per slot of an array operation.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
noncomputable section
open scoped Classical

structure Rate where
  g : ℕ
  p : ℕ
  /-- 0 if no calls available, else 1. -/
  fan : ℕ
  /-- Circuit cost per unit. -/
  price : ℕ

abbrev Rate.Tape (r : Rate) := TagTape r.g r.p

variable {A B C D : Type} [View A] [View B] [View C] [View D] {r : Rate} {m n : ℕ}

/-- A cost in combined units. -/
def Light (r : Rate) (n : ℕ) (x : A → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
    Fintype.card I * 2^r.g ≤ n * r.fan ∧
    OpenFor (fun t : I → r.Tape ↦ ∏ i, (t i).wt) (n * r.price) x

namespace Light

variable {x : A → ℚ}

lemma mono (h : Light r m x) (l : m ≤ n) : Light r n x := by
  obtain ⟨I,_,_,k,h⟩ := h
  exact ⟨I,_,_, k.trans (Nat.mul_le_mul_right _ l), h.mono (Nat.mul_le_mul_right _ l)⟩

lemma congr (h : Light r m x) {y : A → ℚ} (e : ∀ a, x a = y a) : Light r m y :=
  funext e ▸ h

lemma pull (h : Light r n x) {u : B → A} {v : A → B}
    (hu : Wired u) (hv : Wired v) (l : Function.LeftInverse v u) :
    Light r n (fun b ↦ x (u b)) := by
  obtain ⟨I,_,_,k,h⟩ := h
  exact ⟨I,_,_,k,h.pull hu hv l⟩

lemma map [Fintype A] [DecidableEq B] (h : Light r n x)
    {u : A → B} (w : Wired u) :
    Light r n (fun b ↦ ∑ a, if u a = b then x a else 0) := by
  obtain ⟨I,_,_,k,h⟩ := h
  exact ⟨I,_,_,k,h.map w⟩

lemma reindex (h : Light r n x) (e : A ≃ B) (w : Wired e) :
    Light r n (fun b ↦ x (e.symm b)) := by
  obtain ⟨I,_,_,k,h⟩ := h
  exact ⟨I,_,_,k,h.reindex e w⟩

lemma sum_right [Fintype B] {y : A × B → ℚ} (h : Light r n y) :
    Light r n (fun a ↦ ∑ b, y (a,b)) := by
  obtain ⟨I,_,_,k,h⟩ := h
  exact ⟨I,_,_,k,h.sum_right⟩

variable [Fintype A]

lemma easy (h : Easy (n*r.price) x) : Light r n x := by
  refine ⟨Empty,inferInstance,inferInstance,by simp,?_⟩
  refine (OpenFor.apply_wired h (Wired.const (fun i ↦ Empty.elim i))).congr ?_
  simp

lemma one (hf : 1 ≤ r.fan)
    (h : OpenFor (TagTape.wt (g := r.g) (w := r.p)) (2^r.g * r.price) x) :
    Light r (2^r.g) x :=
  ⟨Unit,inferInstance,inferInstance, by simpa using Nat.mul_le_mul_left (2^r.g) hf,
   h.retarget (Wired.pi (fun _ ↦ Wired.id)) (by simp)⟩

lemma openMany (h : Light r n x) (k : ℕ) (hk : n*r.fan ≤ k * 2^r.g) :
    OpenFor (fun t : Fin k → r.Tape ↦ ∏ i, (t i).wt) (n * r.price) x := by
  obtain ⟨I,_,_,l,h⟩ := h
  have le : Fintype.card I ≤ k :=
    Nat.le_of_mul_le_mul_right (l.trans hk) (Nat.two_pow_pos _)
  let e : (I ⊕ Fin (k - Fintype.card I)) ≃ Fin k :=
    Fintype.equivOfCardEq (by simp; omega)
  let u (x : I → r.Tape) (i : Fin k) :=
    Sum.elim x (fun _ ↦ TagTape.idle _ _) (e.symm i)
  have w : Wired u := Wired.pi fun i ↦ by
    unfold u
    cases e.symm i
    · exact Wired.id.app _
    · exact Wired.const _
  exact h.retarget w (fun t ↦ by
    rw [← e.prod_comp (fun i ↦ (u t i).wt), Fintype.prod_sum_type]
    simp [u,TagTape.wt,TagTape.valid_idle])

lemma close (h : Light r n x) (hf : r.fan = 0) : Easy (n*r.price) x := by
  obtain ⟨y,e,eq⟩ := h.openMany 0 (by simp [hf])
  rw [funext eq]
  simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using e.sum_right

lemma pi {I : Type} [Fintype I] {X : I → Type}
    [∀ i, View (X i)] [∀ i, Fintype (X i)]
    {x : ∀ i, X i → ℚ} {k : I → ℕ}
    (h : ∀ i, Light r (k i) (x i)) :
    Light r (∑ i, k i) (fun a : ∀ i, X i ↦ ∏ i, x i (a i)) := by
  choose J f d l h using h
  refine ⟨Sigma J,inferInstance,inferInstance, ?_, ?_⟩
  · rw [Fintype.card_sigma, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ l i
  · rw [Finset.sum_mul]
    exact (OpenFor.pi h).retarget (u := fun t i ↦ t i.1 i.2)
      (Wired.pi fun i ↦ (Wired.id.app i.1).app i.2)
      (fun t ↦ by rw [Fintype.prod_sigma])

omit [Fintype A] in
private lemma openTensor [Fintype C] [Fintype D] {t : C → ℚ} {s : D → ℚ} {y : B → ℚ}
    (h : OpenFor t m x) (k : OpenFor s n y) :
    OpenFor (fun p : C × D ↦ t p.1 * s p.2) (m+n)
      (fun p : A × B ↦ x p.1 * y p.2) := by
  obtain ⟨u,h,e⟩ := h
  obtain ⟨v,k,f⟩ := k
  refine ⟨_, (h.tensor k).pull
    ((Wired.id.fst.fst.pair Wired.id.snd.fst).pair (Wired.id.fst.snd.pair Wired.id.snd.snd))
    ((Wired.id.fst.fst.pair Wired.id.snd.fst).pair (Wired.id.fst.snd.pair Wired.id.snd.snd))
    (fun _ ↦ rfl), fun p ↦ ?_⟩
  simp only
  rw [e,f,Fintype.sum_prod_type,Finset.sum_mul_sum]
  simp only
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_mul_mul_comm ..

lemma tensor [Fintype B] {y : B → ℚ} (h : Light r m x) (k : Light r n y) :
    Light r (m+n) (fun p : A × B ↦ x p.1 * y p.2) := by
  obtain ⟨I,_,_,l,h⟩ := h
  obtain ⟨J,_,_,q,k⟩ := k
  refine ⟨I ⊕ J,inferInstance,inferInstance, ?_, ?_⟩
  · rw [Fintype.card_sum,add_mul,add_mul]
    exact Nat.add_le_add l q
  · rw [add_mul]
    refine (openTensor h k).retarget (u := fun p ↦ Sum.elim p.1 p.2) (Wired.pi ?_)
      (fun t ↦ by simp [Fintype.prod_sum_type])
    rintro (i|j)
    · exact Wired.id.fst.app i
    · exact Wired.id.snd.app j

end Light

/-- Charge for deterministic map via graph tensor. -/
def Maps (r : Rate) (n : ℕ) (f : A → B) : Prop :=
  Light r n (fun p : A × B ↦ if f p.1 = p.2 then 1 else 0)

namespace Maps
variable {f : A → B}

lemma mono (h : Maps r m f) (l : m ≤ n) : Maps r n f := Light.mono h l

lemma congr {g : A → B} (h : Maps r n f) (e : ∀ x, f x = g x) : Maps r n g :=
  funext e ▸ h

lemma pre (h : Maps r n f) (e : C ≃ A) (w : Wired e.symm) :
    Maps r n (fun c ↦ f (e c)) :=
  Light.reindex h (e.symm.prodCongr (.refl _))
    ((w.comp Wired.id.fst).pair Wired.id.snd)

variable [Fintype A] [Fintype B] [Fintype C]

lemma runs (box : Box m A) {k : ℕ} (hf : Runs k f) (l : m+k ≤ n*r.price) :
    Maps r n f := by
  have h : Runs k (fun a ↦ (a, f a)) := Reads.both hf
  refine (Light.easy ((box.easy.map_runs h).mono l)).congr ?_
  rintro ⟨a,b⟩
  simp [ite_and]

lemma wired (box : Box m A) (w : Wired f) (l : m ≤ n*r.price) : Maps r n f :=
  runs box (Reads.wired _ w) l

lemma trans {g : B → C} (h : Maps r m f) (k : Maps r n g) :
    Maps r (m+n) (fun a ↦ g (f a)) := by
  have aux := (Light.tensor h k).pull (B := (A × C) × B)
    ((Wired.id.fst.fst.pair Wired.id.snd).pair (Wired.id.snd.pair Wired.id.fst.snd))
    ((Wired.id.fst.fst.pair Wired.id.snd.snd).pair Wired.id.fst.snd)
    (fun _ ↦ rfl)
  refine aux.sum_right.congr fun p ↦ ?_
  simp only [ite_mul, one_mul, zero_mul]
  simp

omit [Fintype C] in
lemma post {g : B → C} (h : Maps r n f) (w : Wired g) :
    Maps r n (fun a ↦ g (f a)) := by
  refine (Light.map h (Wired.id.fst.pair (w.comp Wired.id.snd))).congr ?_
  rintro ⟨a,c⟩
  simp [Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro x _ h; simp [Ne.symm h]
  · simp

lemma pi {I : Type} [Fintype I] {X Y : I → Type}
    [∀ i, View (X i)] [∀ i, View (Y i)] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {f : ∀ i, X i → Y i} {k : I → ℕ}
    (h : ∀ i, Maps r (k i) (f i)) :
    Maps r (∑ i, k i) (fun x : ∀ i, X i ↦ fun i ↦ f i (x i)) := by
  have aux := (Light.pi h).pull (B := (∀ i, X i) × (∀ i, Y i))
    (u := fun p i ↦ (p.1 i,p.2 i))
    (v := fun x ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2))
    (Wired.pi fun i ↦ (Wired.id.fst.app i).pair (Wired.id.snd.app i))
    ((Wired.pi fun i ↦ (Wired.id.app i).fst).pair (Wired.pi fun i ↦ (Wired.id.app i).snd))
    (fun _ ↦ rfl)
  exact aux.congr (fun p ↦ by simp [Finset.prod_boole, funext_iff])

lemma pow (I : Type) [Fintype I] (h : Maps r m f) :
    Maps r (Fintype.card I * m) (fun x : I → A ↦ fun i ↦ f (x i)) := by
  simpa using pi (fun _ : I ↦ h)

end Maps

section
variable {I J K : Type}

omit [View A] in
/-- Permutation of records from x to y. -/
def Shuffle (x : I → A) (y : J → A) : Prop :=
  ∃ e : J ≃ I, ∀ j, y j = x (e j)

namespace Shuffle
omit [View A] [View B]
variable {x : I → A} {y : J → A} {z : K → A}

lemma relabel (x : I → A) (e : J ≃ I) : Shuffle x (fun j ↦ x (e j)) :=
  ⟨e, fun _ ↦ rfl⟩

lemma refl (x : I → A) : Shuffle x x := relabel _ (.refl _)

lemma symm (h : Shuffle x y) : Shuffle y x := by
  obtain ⟨e,h⟩ := h
  exact ⟨e.symm,fun i ↦ by rw [h,e.apply_symm_apply]⟩

lemma trans (h : Shuffle x y) (k : Shuffle y z) : Shuffle x z := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  exact ⟨f.trans e,fun i ↦ (k i).trans (h _)⟩

lemma map (h : Shuffle x y) (p : A → B) :
    Shuffle (fun i ↦ p (x i)) (fun j ↦ p (y j)) := by
  obtain ⟨e,h⟩ := h
  exact ⟨e, fun j ↦ congrArg p (h j)⟩

lemma all (h : Shuffle x y) {p : A → Prop} (hx : ∀ i, p (x i)) :
    ∀ j, p (y j) := by
  obtain ⟨e,h⟩ := h
  exact fun j ↦ (h j).symm ▸ hx _

lemma bij (h : Shuffle x y) (hx : Function.Bijective x) : Function.Bijective y := by
  obtain ⟨e,h⟩ := h
  rw [funext h]
  exact hx.comp e.bijective

lemma sum [Fintype I] [Fintype J] [AddCommMonoid B] (h : Shuffle x y) (p : A → B) :
    ∑ j, p (y j) = ∑ i, p (x i) := by
  obtain ⟨e,h⟩ := h
  exact Fintype.sum_equiv e _ _ (fun j ↦ congrArg p (h j))

lemma regions {x : K × I → A} {y : K × J → A}
    (h : ∀ k, Shuffle (fun i ↦ x (k,i)) (fun j ↦ y (k,j))) : Shuffle x y := by
  choose e h using h
  exact ⟨.prodCongrRight e, fun p ↦ h p.1 p.2⟩

lemma sigma {U V : K → Type} {x : Sigma U → A} {y : Sigma V → A}
    (h : ∀ k, Shuffle (fun i ↦ x ⟨k,i⟩) (fun j ↦ y ⟨k,j⟩)) : Shuffle x y := by
  choose e h using h
  exact ⟨.sigmaCongrRight e, fun p ↦ h p.1 p.2⟩

lemma unpack {x : I → K → A} {y : J → K → A}
    (h : Shuffle x y) : Shuffle (Function.uncurry x) (Function.uncurry y) := by
  obtain ⟨e,h⟩ := h
  exact ⟨e.prodCongr (.refl _), fun p ↦ congrFun (h p.1) p.2⟩

end Shuffle

/-- Costed arrangement. -/
structure Route (r : Rate) (n : ℕ) (f : (I → A) → (J → A)) : Prop where
  maps : Maps r n f
  shuffle : ∀ x, Shuffle x (f x)

namespace Route
variable {f : (I → A) → (J → A)}

lemma mono (h : Route r m f) (le : m ≤ n) : Route r n f :=
  ⟨h.maps.mono le, h.shuffle⟩

lemma congr (h : Route r n f) {g} (e : ∀ x, f x = g x) : Route r n g :=
  funext e ▸ h

lemma pre (h : Route r n f) (e : I ≃ K) :
    Route r n (fun x ↦ f (fun i ↦ x (e i))) :=
  ⟨h.maps.pre (e.symm.arrowCongr (.refl _)) (.pi fun _ ↦ Wired.id.app _),
    fun x ↦ (Shuffle.relabel x e).trans (h.shuffle _)⟩

variable [Fintype A] [Fintype I] [Fintype J]

lemma post (h : Route r n f) (e : K ≃ J) :
    Route r n (fun x k ↦ f x (e k)) :=
  ⟨h.maps.post (.pi fun _ ↦ Wired.id.app _), fun x ↦ (h.shuffle x).trans (.relabel _ e)⟩

lemma refl (hb : Box m A) (l : m ≤ r.price) :
    Route r (Fintype.card I) (fun x : I → A ↦ x) :=
  ⟨.wired (hb.fun_type I) .id (Nat.mul_le_mul_left _ l), Shuffle.refl⟩

lemma pow (K : Type) [Fintype K] (h : Route r m f) :
    Route r (Fintype.card K * m)
      (fun (x : K × I → A) (p : K × J) ↦ f (fun i ↦ x (p.1,i)) p.2) :=
  ⟨((h.maps.pow K).pre (.curry ..)
      (.pi fun p ↦ (Wired.id.app p.1).app p.2)).post
      (g := Function.uncurry) (.pi fun p ↦ (Wired.id.app p.1).app p.2),
    fun _ ↦ Shuffle.regions fun _ ↦ h.shuffle _⟩

variable [Fintype K]

lemma trans {g : (J → A) → (K → A)} (h : Route r m f) (k : Route r n g) :
    Route r (m+n) (fun x ↦ g (f x)) :=
  ⟨h.maps.trans k.maps, fun x ↦ (h.shuffle x).trans (k.shuffle _)⟩

lemma unpack {g : (I → K → A) → (J → K → A)} (h : Route r m g) :
    Route r m (fun x ↦ Function.uncurry (g (Function.curry x))) :=
  ⟨(h.maps.pre (.curry ..) (.pi fun p ↦ (Wired.id.app p.1).app p.2)).post
      (.pi fun p ↦ (Wired.id.app p.1).app p.2),
    fun _ ↦ (h.shuffle _).unpack⟩

lemma sigma {U V : K → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
    {f : ∀ i, (U i → A) → (V i → A)} {m : K → ℕ} (h : ∀ i, Route r (m i) (f i)) :
    Route r (∑ i, m i)
      (fun (x : Sigma U → A) (p : Sigma V) ↦ f p.1 (fun i ↦ x ⟨p.1,i⟩) p.2) :=
  ⟨((Maps.pi fun i ↦ (h i).maps).pre (.piCurry _)
      (.pi fun p ↦ (Wired.id.app p.1).app p.2)).post
      (g := fun y (p : Sigma V) ↦ y p.1 p.2) (.pi fun p ↦ (Wired.id.app p.1).app p.2),
    fun _ ↦ Shuffle.sigma fun i ↦ (h i).shuffle _⟩

end Route
end

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
