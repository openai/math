module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Algebra

/-!
### Easy opening

`OpenFor t k x`: x obtainable by contracting t with an Easy cost-k
kernel. This abstraction covers e.g. the use of a tag in an otherwise
Easy kernel (`Tagged`).

Also include the auxiliary `OpenFor.ofTests` lemma: although the object
witnessing OpenFor has to meet the *hardware* standards of Easy, that
object's actual *semantics* only matter on the support of t.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {T A B C : Type} [View T] [View A] [View B] [View C] [Fintype T]
variable {t : T → ℚ} {k d : ℕ} {x : A → ℚ}

/-- Obtained by plugging t. -/
@[expose] def OpenFor (t : T → ℚ) (k : ℕ) (x : A → ℚ) : Prop :=
  ∃ m : A × T → ℚ, Easy k m ∧ ∀ a, x a = ∑ i, m (a,i) * t i

lemma tagged_iff_openFor (g w k : ℕ) (x : A → ℚ) :
    Tagged g w k x ↔ OpenFor (TagTape.wt (g:=g) (w:=w)) k x := by
  simp [Tagged, OpenFor, TagTape.wt, mul_ite]

lemma Tagged.of_openFor {g w : ℕ} (h : OpenFor (TagTape.wt (g:=g) (w:=w)) k x) :
    Tagged g w k x := (tagged_iff_openFor ..).mpr h

namespace OpenFor

lemma mono (h : OpenFor t k x) (hle : k ≤ d) : OpenFor t d x := by
  obtain ⟨m,e,eq⟩ := h
  exact ⟨m,e.mono hle,eq⟩

lemma congr (h : OpenFor t k x) {y : A → ℚ} (e : ∀ a, x a = y a) : OpenFor t k y :=
  funext e ▸ h

lemma map [Fintype A] [DecidableEq B] (h : OpenFor t k x)
    {u : A → B} (w : Wired u) :
    OpenFor t k (fun b ↦ ∑ a, if u a = b then x a else 0) := by
  classical
  obtain ⟨m,e,eq⟩ := h
  refine ⟨_, e.map ((w.comp Wired.id.fst).pair Wired.id.snd), fun b ↦ ?_⟩
  simp_rw [eq, Finset.ite_sum_zero, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases z : u a = b <;> simp [z, ite_mul]

lemma pull (h : OpenFor t k x) {u : B → A} {v : A → B}
    (hu : Wired u) (hv : Wired v) (l : Function.LeftInverse v u) :
    OpenFor t k (fun b ↦ x (u b)) := by
  obtain ⟨m,e,eq⟩ := h
  exact ⟨_, e.pull ((hu.comp Wired.id.fst).pair Wired.id.snd)
    ((hv.comp Wired.id.fst).pair Wired.id.snd) (fun p ↦ Prod.ext (l _) rfl),
    fun b ↦ eq (u b)⟩

lemma reindex (h : OpenFor t k x) (e : A ≃ B) (w : Wired (fun a ↦ e a)) :
    OpenFor t k (fun b ↦ x (e.symm b)) := by
  obtain ⟨m,h,eq⟩ := h
  exact ⟨_, h.reindex (e.prodCongr (.refl T)) ((w.comp Wired.id.fst).pair Wired.id.snd),
    fun b ↦ eq (e.symm b)⟩

lemma sum_right [Fintype B] {y : A × B → ℚ} (h : OpenFor t k y) :
    OpenFor t k (fun a ↦ ∑ b, y (a,b)) := by
  obtain ⟨m,h,eq⟩ := h
  have e := h.pull (β:=(A × T) × B)
    ((Wired.id.fst.fst.pair Wired.id.snd).pair Wired.id.fst.snd)
    ((Wired.id.fst.fst.pair Wired.id.snd).pair Wired.id.fst.snd)
    (fun _ ↦ rfl)
  refine ⟨_, e.sum_right, fun a ↦ ?_⟩
  simp_rw [eq, Finset.sum_mul]
  exact Finset.sum_comm

lemma filter_eq [DecidableEq B] (h : OpenFor t k x)
    {u v : A → B} (hu : Wired u) (hv : Wired v) :
    OpenFor t k (fun a ↦ if u a = v a then x a else 0) := by
  obtain ⟨m,e,eq⟩ := h
  refine ⟨_, e.filter_eq (hu.comp Wired.id.fst) (hv.comp Wired.id.fst),
    fun a ↦ ?_⟩
  by_cases z : u a = v a <;> simp [z,eq]

lemma join (h : OpenFor t k x) {y : B → ℚ} (e : Easy d y)
    {u : A → B} (w : Wired u) :
    OpenFor t (k+d) (fun a ↦ x a * y (u a)) := by
  obtain ⟨m,h,eq⟩ := h
  refine ⟨_, h.join e (w.comp Wired.id.fst), fun a ↦ ?_⟩
  simp [eq, Finset.sum_mul, mul_right_comm]

lemma tensor (h : OpenFor t k x) {y : B → ℚ} (e : Easy d y) :
    OpenFor t (k+d) (fun p : A × B ↦ x p.1 * y p.2) := by
  obtain ⟨m,h,eq⟩ := h
  refine ⟨_, (h.tensor e).pull
    ((Wired.id.fst.fst.pair Wired.id.snd).pair Wired.id.fst.snd)
    ((Wired.id.fst.fst.pair Wired.id.snd).pair Wired.id.fst.snd) (fun _ ↦ rfl),
    fun p ↦ ?_⟩
  simp [eq, Finset.sum_mul, mul_right_comm]

lemma mulSign (h : OpenFor t k x) {s : A → Bool} (w : Wired s) :
    OpenFor t (k+1) (fun a ↦ if s a then -x a else x a) := by
  obtain ⟨m,h,eq⟩ := h
  refine ⟨_, h.mulSign (w.comp Wired.id.fst), fun a ↦ ?_⟩
  cases h : s a <;> simp [h,eq]

lemma apply_wired [Fintype A] {u : A → T} (e : Easy k x) (w : Wired u) :
    OpenFor t k (fun a ↦ x a * t (u a)) := by
  classical
  refine ⟨_, e.map (Wired.id.pair w), fun a ↦ ?_⟩
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_and, ite_mul, Finset.sum_ite_irrel]

lemma trans [Fintype A] (h : OpenFor t k x) {y : B → ℚ} (g : OpenFor x d y) :
    OpenFor t (k+d) y := by
  obtain ⟨m,e,eq⟩ := g
  have aux := (h.tensor e).pull
    (Wired.id.snd.pair Wired.id) Wired.id.snd (fun _ ↦ rfl)
  exact aux.sum_right.congr (fun b ↦ by simp [eq, mul_comm])

/-- Plug an opened kernel into a larger easy context. -/
lemma useIn (h : OpenFor t k x) {y : B → ℚ} (e : Easy d y) {u : B → A} (w : Wired u) :
    OpenFor t (k+d) (fun b ↦ x (u b) * y b) :=
  (h.tensor e).pull (w.pair Wired.id) Wired.id.snd (fun _ ↦ rfl)

/-- Retarget the opening via a wired map (source t is a pullback). -/
lemma retarget [Fintype A] [Fintype B] (h : OpenFor t k x)
    {z : B → ℚ} {u : T → B} (w : Wired u) (e : ∀ i, t i = z (u i)) : OpenFor z k x := by
  obtain ⟨m,h,eq⟩ := h
  have aux : OpenFor z k (fun p ↦ m p * z (u p.2)) :=
    apply_wired h (w.comp Wired.id.snd)
  exact aux.sum_right.congr (fun a ↦ by rw [eq]; simp [e])

lemma pi {I : Type} [Fintype I] [DecidableEq I] {U X : I → Type}
    [∀ i, View (U i)] [∀ i, View (X i)] [∀ i, Fintype (U i)]
    {t : ∀ i, U i → ℚ} {x : ∀ i, X i → ℚ} {k : I → ℕ}
    (h : ∀ i, OpenFor (t i) (k i) (x i)) :
    OpenFor (fun u : ∀ i, U i ↦ ∏ i, t i (u i)) (∑ i, k i)
      (fun a : ∀ i, X i ↦ ∏ i, x i (a i)) := by
  choose m hm eq using h
  let f (p : (∀ i, X i) × (∀ i, U i)) (i : I) := (p.1 i,p.2 i)
  let g (a : ∀ i, X i × U i) : (∀ i, X i) × (∀ i, U i) :=
    (fun i ↦ (a i).1, fun i ↦ (a i).2)
  have hf : Wired f := Wired.pi fun i ↦
    (Wired.id.fst.app i).pair (Wired.id.snd.app i)
  have hg : Wired g := Wired.pair (Wired.pi fun i ↦ (Wired.id.app i).fst)
    (Wired.pi fun i ↦ (Wired.id.app i).snd)
  refine ⟨_, (Easy.pi hm).pull hf hg (fun _ ↦ rfl), fun a ↦ ?_⟩
  simp [eq, Fintype.prod_sum, Finset.prod_mul_distrib, f]

variable [Fintype A] [Fintype B] {Ω : Type} [Fintype Ω]

/-- Soundness law for fakes over actual plays Ω when plugging t.

Every passing fake has bona fide out, tape, key readings. Moreover,
if its tape passes the external test (`t i ≠ 0`), the tuple of these
readings matches that of some actual play. Costed by `Tests` with the
usual determinism premise: comparing with an actual play with identical
readings, all paid signals agree.

The key is auxiliary data if needed (so that one can require the
separate hypothesis that the tuple of readings determines actual
play uniquely). -/
@[expose] def Verified (t : T → ℚ) (k : ℕ) (out : Ω → A) (tape : Ω → T)
    (key : Ω → B) : Prop :=
  Tests k
    (fun f ↦ ∃ a i b, f.Sees out a ∧ f.Sees tape i ∧ f.Sees key b ∧
      (t i ≠ 0 → ∃ ω, out ω = a ∧ tape ω = i ∧ key ω = b))
    (fun f ω ↦ f.Sees out (out ω) ∧ f.Sees tape (tape ω) ∧ f.Sees key (key ω))

omit [View T] [View A] [View B] [Fintype A] in
private lemma sum_atom [DecidableEq A] [DecidableEq T] [DecidableEq B]
    (p : (A × T) × B) (a : A) :
    (∑ i, ∑ b, (if p = ((a,i),b) then 1 else 0) * t i) =
      if p.1.1 = a then t p.1.2 else 0 := by
  obtain ⟨⟨a',i⟩,b⟩ := p
  by_cases h : a' = a <;> simp [h, ite_mul, ite_and, Finset.sum_ite_irrel]

/-- Signed or weighted counting from fake verification. -/
lemma ofTests_weighted [DecidableEq A]
    (out : Ω → A) (tape : Ω → T) (key : Ω → B)
    (inj : Function.Injective (fun ω ↦ (out ω, tape ω, key ω)))
    (verify : Verified t k out tape key)
    (card : Fintype.card (A × T × B) ≤ 2^d) :
    OpenFor t (3*k+d) (fun a ↦ ∑ ω, if out ω = a then t (tape ω) else 0) := by
  classical
  let p (ω : Ω) := ((out ω, tape ω), key ω)
  obtain ⟨Z, _, label, e, act, forth, back⟩ := Tests.complete verify p
    (by
      rintro f ⟨a,i,b,ha,hi,hb,_⟩
      exact ⟨((a,i),b), (Fake.sees_prod ..).mpr ⟨(Fake.sees_prod ..).mpr ⟨ha,hi⟩,hb⟩⟩)
    (show Fintype.card ((A × T) × B) ≤ 2^d from by simpa [mul_assoc] using card)
  have injAct : Function.Injective act := by
    intro x y eq
    have eq' : p x = p y := by rw [← forth, ← forth, eq]
    simp only [p, Prod.mk.injEq] at eq'
    exact inj (by simp [eq'.1.1,eq'.1.2,eq'.2])
  have surj (z : Z) (ht : t (label z).1.2 ≠ 0) : ∃ ω, act ω = z := by
    obtain ⟨f,⟨a,i,b,ha,hi,hb,h⟩,hf,det⟩ := back z
    have eq : label z = ((a,i),b) :=
      hf.unique ((Fake.sees_prod ..).mpr ⟨(Fake.sees_prod ..).mpr ⟨ha,hi⟩,hb⟩)
    obtain ⟨ω,rfl,rfl,rfl⟩ := h (by simpa only [eq] using ht)
    exact ⟨ω, det ω eq.symm ⟨ha,hi,hb⟩⟩
  refine ⟨_, e.sum_right, fun a ↦ ?_⟩
  let g (z : Z) := if (label z).1.1 = a then t (label z).1.2 else 0
  calc
    _ = ∑ ω, g (act ω) := by simp [g, forth, p]
    _ = ∑ z ∈ Finset.univ.image act, g z := (Finset.sum_image injAct.injOn).symm
    _ = ∑ z, g z := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro z _ hz
      have h : t (label z).1.2 = 0 := by
        by_contra h
        exact hz (by simpa using surj z h)
      simp [g,h]
    _ = _ := by
      simp_rw [g, ← sum_atom, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)

/-- If passing fakes that pass the tape test all give actual plays,
with determinism (see `OpenFor.Verified`), genuine play determined by
readings, and `t = 1` on genuine tapes, the kernel counting actual plays
of each outcome admits an easy opening. -/
lemma ofTests [DecidableEq A]
    (out : Ω → A) (tape : Ω → T) (key : Ω → B)
    (inj : Function.Injective (fun ω ↦ (out ω, tape ω, key ω)))
    (valid : ∀ ω, t (tape ω) = 1)
    (verify : Verified t k out tape key)
    (card : Fintype.card (A × T × B) ≤ 2^d) :
    OpenFor t (3*k+d) (fun a ↦ ∑ ω, if out ω = a then 1 else 0) := by
  simpa only [valid] using ofTests_weighted out tape key inj verify card

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.OpenFor
