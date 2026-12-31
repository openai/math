module

public import OAI.NumberTheory.Langlands.AG.Higher.Hat

/-!
# Filling and singular chains

`Listello`: a list of permitted algebraic singular simplices in each
degree. Free augmented chain groups. Solid = closed under facet
restrictions, acyclic. Union lemma. Criterion via an all-rims filling
condition: this allows arbitrary compatible cones over all generators
in every degree inductively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

variable {k : Type} [CommRing k]

abbrev Listello (X : Space k) := ∀ n, Set (Sig X n)

namespace Run

open simplex
variable {X Y : Space k} {n : ℕ} {P Q : Listello X}
    {M : Type*} [AddCommGroup M] [Module ℚ M]

abbrev Comb (X : Space k) (n : ℕ) := Sig X n →₀ ℚ

def here (x : Sig X n) : Comb X n := Finsupp.single x 1

def ext (f : Sig X n → M) : Comb X n →ₗ[ℚ] M := Finsupp.linearCombination ℚ f

lemma ext_here (f : Sig X n → M) (x) : ext f (here x) = f x := by simp [here,ext]

def hall (P : Listello X) (n) : Submodule ℚ (Comb X n) := Finsupp.supported ℚ ℚ (P n)

lemma hall_le {S : Submodule ℚ (Comb X n)} : hall P n ≤ S ↔ ∀ x ∈ P n, here x ∈ S := by
  rw [hall,Finsupp.supported_eq_span_single,Submodule.span_le,Set.image_subset_iff]; rfl

lemma at_hall {x} (h : x ∈ P n) : here x ∈ hall P n := hall_le.mp le_rfl x h

lemma hall_mono (h : P n ⊆ Q n) : hall P n ≤ hall Q n :=
  hall_le.mpr fun _ hx => at_hall (h hx)

lemma hall_all (X : Space k) (n) : hall (X:=X) ⊤ n = ⊤ := Finsupp.supported_univ

lemma here_eq (f g : Comb X n →ₗ[ℚ] M) {z} (hz : z ∈ hall P n)
    (h : ∀ x ∈ P n, f (here x) = g (here x)) : f z = g z :=
  (hall_le (S:=f.eqLocus g)).mpr h hz

lemma here_mem (f : Comb X n →ₗ[ℚ] M) {S : Submodule ℚ M} {z} (hz : z ∈ hall P n)
    (h : ∀ x ∈ P n, f (here x) ∈ S) : f z ∈ S :=
  (hall_le (S:=S.comap f)).mpr h hz

def diff : Comb X (n+1) →ₗ[ℚ] Comb X n :=
  ext (fun x => alt fun j => here (facet j ≫ x))

lemma diff_here (x : Sig X (n+1)) :
    diff (here x) = alt (fun j => here (facet j ≫ x)) :=
  ext_here _ _

lemma diff_diff (z : Comb X (n+2)) : diff (diff z) = 0 := by
  apply here_eq (diff.comp diff) 0 (P:=⊤) (by simp [hall_all])
  intro x _
  simp only [LinearMap.comp_apply,diff_here,alt_map]
  exact alt_alt _ fun i j => by rw [← Category.assoc,facet_swap,Category.assoc]

def Round : {n : ℕ} → Comb X n → Prop
  | 0, _ => True
  | _+1, z => diff z = 0

def Stable (P : Listello X) : Prop :=
  ∀ ⦃n x⦄, x ∈ P (n+1) → ∀ i, (facet i ≫ x) ∈ P n

structure Solid (P : Listello X) : Prop where
  stable : Stable P
  bound {n z} : z ∈ hall P n → Round z → ∃ w ∈ hall P (n+1), diff w = z

lemma Stable.diff_mem (p : Stable P) {z} (hz : z ∈ hall P (n+1)) :
    diff z ∈ hall P n :=
  here_mem diff hz fun x hx => by
    rw [diff_here]; exact alt_mem (fun _ => at_hall (p hx _))

lemma Solid.union (hp : Solid P) (hq : Solid Q) (hb : Solid (P ⊓ Q)) :
    Solid (P ⊔ Q) where
  stable _ _ h j := Or.imp (fun a => hp.stable a j) (fun a => hq.stable a j) h
  bound {n z} hz he := by
    have add (n) : hall (P ⊔ Q) n = hall P n ⊔ hall Q n := Finsupp.supported_union ..
    suffices ∃ x ∈ hall P n, Round x ∧ ∃ y ∈ hall Q n, Round y ∧ x+y=z by
      obtain ⟨x,hx,xe,y,hy,ye,rfl⟩ := this
      obtain ⟨v,hv,rfl⟩ := hp.bound hx xe
      obtain ⟨w,hw,rfl⟩ := hq.bound hy ye
      rw [add]
      exact ⟨v+w,Submodule.add_mem_sup hv hw,map_add ..⟩
    rw [add] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    cases n with
    | zero => exact ⟨x,hx,trivial,y,hy,trivial,rfl⟩
    | succ n =>
      rw [Round,map_add] at he
      have h : diff x ∈ hall (P ⊓ Q) n := by
        rw [show hall (P ⊓ Q) n = _ from Finsupp.supported_inter ..]
        exact ⟨hp.stable.diff_mem hx,by rw [eq_neg_of_add_eq_zero_left he]; exact (hall Q n).neg_mem (hq.stable.diff_mem hy)⟩
      obtain ⟨w,hw,e⟩ := hb.bound h (by cases n; trivial; exact diff_diff _)
      rw [show hall (P ⊓ Q) _ = hall P _ ⊓ hall Q _ from Finsupp.supported_inter ..] at hw
      exact ⟨x-w,(hall P _).sub_mem hx hw.1,by rw [Round,map_sub,e,sub_self],
        w+y,(hall Q _).add_mem hw.2 hy,by rwa [Round,map_add,e],by abel⟩

lemma solid_bot : Solid (⊥ : Listello X) where
  stable _ _ h := h.elim
  bound hz _ := by
    rw [show hall (X:=X) ⊥ _ = ⊥ from Finsupp.supported_empty] at hz
    obtain rfl := Submodule.mem_bot _ |>.mp hz
    exact ⟨0,Submodule.zero_mem _,map_zero _⟩

lemma solid_iSup {ι : Type*} [Finite ι] (D : ι → Listello X)
    (s : ∀ i, Solid (D i)) (h : ∀ i j, ∃ t, D i ⊓ D j = D t) :
    Solid (⨆ i, D i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∀ f : ι → ι, Solid (⨆ i ∈ S, D (f i)) by
    simpa using this Finset.univ id
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using fun _ => solid_bot (X:=X)
  | insert i S _ ih =>
    intro f
    rw [Finset.iSup_insert]
    apply (s _).union (ih f)
    choose t e using fun j => h (f i) (f j)
    simp only [inf_iSup_eq,e]
    exact ih t

def Full (P : Listello X) : Prop :=
  ∀ ⦃n⦄ (f : Fin (n+1) → Sig X n), (∀ i, f i ∈ P n) → Rim f →
    ∃ g ∈ P (n+1), ∀ i, facet i ≫ g = f i

private def Pairing (P : Listello X) : {n : ℕ} → (Sig X n → Sig X (n+1)) → Prop
  | 0, _ => True
  | _+1, c => ∀ ⦃x y⦄, x ∈ P _ → y ∈ P _ → ∀ i j, facet i ≫ x = facet j ≫ y →
      facet i.succ ≫ c x = facet j.succ ≫ c y

private structure Horn (P : Listello X) (c : Sig X n → Sig X (n+1)) : Prop where
  mem {x} : x ∈ P n → c x ∈ P (n+1)
  base {x} : x ∈ P n → facet 0 ≫ c x = x
  pair : Pairing P c

section
variable (h : Stable P) (full : Full P) [Nonempty (Sig X 1)]
include full

omit h in
private lemma start : ∃ c, Horn (n:=0) P c := by
  choose! c hc e using fun x hx => full (fun _ => x) (fun _ => hx) (Rim.zero _)
  exact ⟨c,⟨hc _,fun hx => e _ hx 0,trivial⟩⟩

include h
variable {c : Sig X n → Sig X (n+1)}

private lemma grow (hc : Horn P c) :
    ∃ d, Horn (n:=n+1) P d ∧ ∀ x ∈ P (n+1), ∀ i, facet i.succ ≫ d x = c (facet i ≫ x) := by
  have : Nonempty (Sig X (n+2)) :=
    ⟨arrow (fun _ => 0) ≫ Classical.ofNonempty (α:=Sig X 1)⟩
  let f (x : Sig X (n+1)) : Fin (n+2) → Sig X (n+1) :=
    Fin.cons x (fun i => c (facet i ≫ x))
  have fill (x) (hx : x ∈ P (n+1)) : ∃ g ∈ P (n+2), ∀ i, facet i ≫ g = f x i := by
    refine full _ (Fin.cases hx (fun i => by simpa [f] using hc.mem (h hx i))) ?_
    rw [rim_succ]
    intro i j
    cases i using Fin.cases with
    | zero => simpa [f] using hc.base (h hx j)
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [f,Fin.predAbove_zero] using (hc.base (h hx i)).symm
      | succ j =>
        cases n with
        | zero => exact Fin.elim0 j
        | succ n =>
          simp only [Fin.succ_succAbove_succ,Fin.succ_predAbove_succ,f,Fin.cons_succ]
          apply hc.pair (h hx _) (h hx _)
          rw [← Category.assoc,facet_swap,Category.assoc]
  choose! d hd e using fill
  have step x (hx : x ∈ P (n+1)) (i : Fin (n+1)) : facet i.succ ≫ d x = c (facet i ≫ x) := by simp [e x hx,f]
  refine ⟨d,⟨hd _,fun hx => e _ hx 0,?_⟩,step⟩
  intro x y hx hy i j t
  rw [step _ hx,step _ hy,t]

private lemma horn (n : ℕ) : ∃ c, Horn (n:=n) P c := by
  induction n with
  | zero => exact start full
  | succ _ ih =>
    obtain ⟨_,hc⟩ := ih
    obtain ⟨_,hd,-⟩ := grow h full hc
    exact ⟨_,hd⟩

omit h full [Nonempty (Sig X 1)] in
private lemma Horn.chain (hc : Horn P c) {z} (hz : z ∈ hall P n) :
    ext (here ∘ c) z ∈ hall P (n+1) :=
  here_mem _ hz fun _ hx => by rw [ext_here]; exact at_hall (hc.mem hx)

lemma solid : Solid P where
  stable := h
  bound {n} z hz e := by
    cases n with
    | zero =>
      obtain ⟨c,hc⟩ := horn h full 0
      refine ⟨_,hc.chain hz,here_eq (diff.comp _) LinearMap.id hz (fun x hx => ?_)⟩
      rw [LinearMap.comp_apply,ext_here,Function.comp_apply,diff_here,alt_succ,
        alt_zero,hc.base hx,sub_zero]; rfl
    | succ n =>
      obtain ⟨c,hc⟩ := horn h full n
      obtain ⟨d,hd,t⟩ := grow h full hc
      refine ⟨_,hd.chain hz,?_⟩
      have q := here_eq (diff.comp (ext (here ∘ d)))
        (LinearMap.id - (ext (here ∘ c)).comp diff) hz (fun x hx => by
          rw [LinearMap.comp_apply,ext_here,Function.comp_apply,diff_here,alt_succ,hd.base hx]
          simp [diff_here,alt_map,ext_here,t x hx])
      rw [Round] at e; simpa [e] using q

end
