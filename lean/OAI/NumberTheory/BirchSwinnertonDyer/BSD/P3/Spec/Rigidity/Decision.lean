module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Canonical

/-!
# Elementary tests for Laurent labels

Laurent labels are decision trees with branches according to:

* clopen tests on a leaf relative to the root;
* root zone tests.

It suffices for such tests to separate pairs with different label.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity
open BSDSpec SAC Laurent Chronicle
open CategoryTheory Limits

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S} {A B : Chronicle R W}
    {a b : Shape I} {t : Set W.V} {d e : Chart w I} {r : ℝ}

section Tree

variable {X Y J : Type*} [TopologicalSpace X]

lemma clopen_ne (f : X → Y) (h : IsLocallyConstant f) :
    IsClopen {z : X × X | f z.1 ≠ f z.2} := by
  have a := (h.comp_continuous continuous_fst).prodMk
    (h.comp_continuous continuous_snd)
  exact ⟨isOpen_compl_iff.mp (a ({z | z.1 ≠ z.2}ᶜ)), a {z | z.1 ≠ z.2}⟩

variable [CompactSpace X]

lemma finite_tests (p : J → X → Prop) (lc : ∀ j, IsLocallyConstant (p j))
    (f : X → Y) (hf : IsLocallyConstant f)
    (sep : ∀ x y, (∀ j, p j x = p j y) → f x = f y) :
    ∃ s : Finset J, ∀ x y, (∀ j ∈ s, p j x = p j y) → f x = f y := by
  obtain ⟨s,hs⟩ := (clopen_ne f hf).isClosed.isCompact.elim_finite_subcover
    (fun j => {z | p j z.1 ≠ p j z.2}) (fun j => (clopen_ne _ (lc j)).isOpen) (by
      rintro ⟨x,y⟩ h
      obtain ⟨j,hj⟩ := not_forall.mp (mt (sep x y) h)
      exact Set.mem_iUnion.mpr ⟨j,hj⟩)
  refine ⟨s,fun x y h => ?_⟩
  by_contra ne
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (@hs (x,y) ne)
  obtain ⟨hj,hne⟩ := Set.mem_iUnion.mp hj
  exact hne (h j hj)

open Classical in
lemma tree [Nonempty Y] (p : J → X → Prop) (lc : ∀ j, IsLocallyConstant (p j))
    (f : X → Y) (hf : IsLocallyConstant f)
    (sep : ∀ x y, (∀ j, p j x = p j y) → f x = f y)
    (OK : (X → Y) → Prop) (const : ∀ y, OK (fun _ => y))
    (branch : ∀ j g h, OK g → OK h → OK (fun x => if p j x then g x else h x)) :
    OK f := by
  obtain ⟨s,hs⟩ := finite_tests p lc f hf sep
  have aux (s : Finset J) (D : X → Prop)
      (hd : ∀ x y, D x → D y → (∀ j ∈ s, p j x = p j y) → f x = f y) :
      ∃ g, OK g ∧ ∀ x, D x → g x = f x := by
    induction s using Finset.induction_on generalizing D with
    | empty =>
      by_cases ne : ∃ x, D x
      · obtain ⟨x,hx⟩ := ne
        exact ⟨_,const (f x),fun y hy =>
          hd x y hx hy (fun j hj => (Finset.notMem_empty j hj).elim)⟩
      · exact ⟨_,const (Classical.arbitrary Y),fun y hy => (ne ⟨y,hy⟩).elim⟩
    | @insert j s _ ih =>
      have side (b : Prop) := ih (fun x => D x ∧ p j x = b) (by
        rintro x y ⟨hx,px⟩ ⟨hy,py⟩ e
        refine hd x y hx hy (fun i hi => ?_)
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact px.trans py.symm
        · exact e i hi)
      obtain ⟨g,hg,fg⟩ := side True
      obtain ⟨k,hk,fk⟩ := side False
      refine ⟨_,branch j g k hg hk,fun x hx => ?_⟩
      by_cases h : p j x
      · exact (_root_.ite_eq_left h).trans (fg x ⟨hx,eq_true h⟩)
      · exact (_root_.ite_eq_right h).trans (fk x ⟨hx,eq_false h⟩)
  obtain ⟨g,hg,fg⟩ := aux s (fun _ => True) (fun x y _ _ => hs x y)
  rwa [← (funext fun x => fg x trivial)]

end Tree

lemma shift_one (u : Place Qbar) : shift u 1 = u := by
  apply Subtype.ext
  ext x
  rfl

lemma shift_mul (u : Place Qbar) (g h : G) :
    shift u (g*h) = shift (shift u h) g := by
  apply Subtype.ext
  ext x
  rfl

inductive Question (v : W.V) (a : Shape I)
| leaf (i : ℝ) (hi : a.Leaf i) (p : G → Prop) (lc : IsLocallyConstant p)
| root (z : Zone (W.ref v))

variable {v : W.V}

def Question.ask : Question v a → Paint → Prop
  | .leaf i _ p _, x => p (x i * (x a.root)⁻¹)
  | .root z, x => z.test (x a.root)

lemma legal (q : Question v a) : (Mode.laur v).Label a.face q.ask := by
  cases q with
  | leaf i hi p lc =>
    refine ⟨lc.comp_continuous ((continuous_apply i).mul (continuous_apply a.root).inv), ?_⟩
    rintro x y ⟨g,_,h⟩
    change ∀ j ∈ a.face, x j * g = y j at h
    simp only [Question.ask]
    rw [← h i hi.1, ← h a.root a.root_mem, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  | root z =>
    refine ⟨z.lc.comp_continuous (continuous_apply a.root), ?_⟩
    rintro x y ⟨g,hg,h⟩
    change shift (W.ref v) g = W.ref v at hg
    change ∀ j ∈ a.face, x j * g = y j at h
    simp only [Question.ask]
    exact z.invariant (by rw [← h a.root a.root_mem, shift_mul, hg])

def Question.flip : Question v a → Question v a
  | .leaf i hi _ lc => .leaf i hi _ (lc.comp Not)
  | .root z => .root zᶜ

lemma flip_ask (q : Question v a) (x) : q.flip.ask x = (¬ q.ask x) := by
  cases q <;> rfl

private lemma gal : IsGalois ℚ Qbar := by
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  infer_instance

lemma lc_mem {U : Set G} (h : IsClopen U) : IsLocallyConstant (fun g => g ∈ U) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro p
  by_cases hp : p
  · simpa [hp, Set.preimage] using h.isOpen
  · simp [hp, Set.preimage]
    exact h.compl.isOpen

lemma relative (x y : Paint)
    (h : ∀ q : Question v a, q.ask x = q.ask y)
    (i : ℝ) (hi : i ∈ a.face) :
    x i * (x a.root)⁻¹ = y i * (y a.root)⁻¹ := by
  have := gal
  by_cases he : i = a.root
  · simp [he]
  by_contra ne
  obtain ⟨U,c,hx,hy⟩ := exists_isClopen_of_totally_separated ne
  exact hy ((h (.leaf i ⟨hi,he⟩ _ (lc_mem c))).mp hx)

variable {Y : Type*} {f : Paint → Y}

lemma questions (hf : (Mode.laur v).Label a.face f)
    (x y : Paint) (h : ∀ q : Question v a, q.ask x = q.ask y) :
    f x = f y := by
  let r (g : G) : Paint := fun i => x i * (x a.root)⁻¹ * g
  let p (g : G) := f x = f (r g)
  have lc : IsLocallyConstant p :=
    (hf.lc.comp_continuous (show Continuous r from
      continuous_pi (fun _ => continuous_const.mul continuous_id))).comp (f x = ·)
  have inv {j k : G} (he : shift (W.ref v) j = shift (W.ref v) k) :
      p j = p k := by
    suffices f (r j) = f (r k) by unfold p; rw [this]
    refine hf.eq_of ⟨j⁻¹ * k,?_,fun i _ => ?_⟩
    · change shift _ _ = _
      rw [shift_mul, ← he, ← shift_mul, inv_mul_cancel, shift_one]
    · change r j i * _ = r k i
      unfold r
      rw [mul_assoc, mul_inv_cancel_left]
  have eq : p (x a.root) = p (y a.root) :=
    h (.root ⟨p,lc,inv⟩)
  have hx : r (x a.root) = x := by funext i; simp [r]
  have hy : f (r (y a.root)) = f y := by
    refine hf.eq_of ⟨1,shift_one _,fun i hi => ?_⟩
    change r _ i * 1 = y i
    unfold r
    rw [relative x y h i hi, mul_one, inv_mul_cancel_right]
  unfold p at eq
  rw [hx,hy] at eq
  exact eq.mp rfl

open Classical in
lemma label_tree [Nonempty Y] (hf : (Mode.laur v).Label a.face f)
    (OK : (Paint → Y) → Prop) (const : ∀ y, OK (fun _ => y))
    (branch : ∀ (q : Question v a) g h, OK g → OK h →
      OK (fun x => if q.ask x then g x else h x)) :
    OK f := by
  have := gal
  exact tree _ (fun q => (legal q).lc) f hf.lc (questions hf) OK const branch

lemma label_to_laur (v : W.V) (hf : (Mode.glob (W := W)).Label a.face f) :
    (Mode.laur v).Label a.face f := by
  refine ⟨hf.lc,?_⟩
  rintro x y ⟨g,_,h⟩
  refine hf.eq_of ⟨g,trivial,fun i hi => ?_⟩
  change Trivial S ((x i * g)⁻¹ * y i)
  have eq : x i * g = y i := h i hi
  rw [eq, inv_mul_cancel]
  intro
  intros
  rfl

variable {m : Mode W} {Z T : Type*}

lemma label_shape (hf : m.Label a.face f) (l : a ≤ b) :
    m.Label b.face f :=
  ⟨hf.lc,fun ⟨g,d,h⟩ => hf.eq_of ⟨g,d,fun _ hi => h _ (l.1 hi)⟩⟩

lemma label_const (y : Y) : m.Label a.face (fun _ => y) :=
  ⟨.const _,fun _ => rfl⟩

lemma label_map (hf : m.Label a.face f) (p : Y → Z) :
    m.Label a.face (fun x => p (f x)) :=
  ⟨hf.lc.comp p, fun h => congrArg p (hf.eq_of h)⟩

lemma label_pair {g : Paint → Z} (hf : m.Label a.face f)
    (hg : m.Label a.face g) (p : Y → Z → T) :
    m.Label a.face (fun x => p (f x) (g x)) := by
  refine ⟨(hf.lc.prodMk hg.lc).comp (fun z => p z.1 z.2),?_⟩
  intro x y h
  rw [hf.eq_of h, hg.eq_of h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity
