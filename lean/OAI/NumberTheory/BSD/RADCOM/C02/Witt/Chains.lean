module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Layer

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

namespace Length

variable {p : Nat.Primes} {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
  {tight : Prop} {L U V : Submodule (Ainf p) M} {a b c : ℝ}
variable {N : Type*} [AddCommGroup N] [Module (Ainf p) N]
  {L' U' : Submodule (Ainf p) N}

namespace Chain

lemma le (h : Chain tight L U a) : L ≤ U := by
  induction h with
  | refl => exact le_rfl
  | step _ h ih => exact ih.trans h.le

lemma nonneg (h : Chain tight L U a) : 0 ≤ a := by
  induction h with
  | refl => exact le_rfl
  | step _ h ih => exact add_nonneg ih h.nonneg

lemma kills (h : Chain tight L U a) (hb : Attain p b) (hlt : a < b) : Kills L U b := by
  induction h generalizing b with
  | refl => exact fun _ hx => L.smul_mem _ hx
  | step g h ih =>
    exact Kills.add_limit g.nonneg h.nonneg (fun _ hc => ih hc) (fun _ hc => h.kills hc) hb hlt

lemma trans (h : Chain tight L U a) (g : Chain tight U V b) : Chain tight L V (a + b) := by
  induction g with
  | refl => rwa [add_zero]
  | step _ g ih => rw [← add_assoc]; exact ih.step g

lemma loose (h : Chain tight L U a) : Chain False L U a := by
  induction h with
  | refl => exact .refl
  | step _ h ih => exact ih.step h.loose

lemma fg_iff (h : Chain tight L U a) (ht : tight) : L.FG ↔ U.FG := by
  induction h with
  | refl => rfl
  | step _ h ih => exact ih.trans (h.fg_iff ht)

end Chain

lemma Layer.chain (h : Layer tight L U a) : Chain tight L U a := by
  simpa only [zero_add] using Chain.refl.step h

/-- Isomorphism of subquotients, witnessed by a linear relation. -/
structure Link (L U : Submodule (Ainf p) M) (L' U' : Submodule (Ainf p) N) where
  le : L ≤ U
  le' : L' ≤ U'
  rel : M → N → Prop
  mem : ∀ ⦃x y⦄, rel x y → x ∈ U
  mem' : ∀ ⦃x y⦄, rel x y → y ∈ U'
  hit : ∀ ⦃x⦄, x ∈ U → ∃ y, rel x y
  hit' : ∀ ⦃y⦄, y ∈ U' → ∃ x, rel x y
  add : ∀ ⦃x y z w⦄, rel x y → rel z w → rel (x + z) (y + w)
  smul : ∀ (r : Ainf p) ⦃x y⦄, rel x y → rel (r • x) (r • y)
  low : ∀ ⦃x y⦄, rel x y → (x ∈ L ↔ y ∈ L')

namespace Link

variable (l : Link L U L' U') {x z : M} {y w : N}

def symm : Link L' U' L U where
  le := l.le'
  le' := l.le
  rel y x := l.rel x y
  mem _ _ h := l.mem' h
  mem' _ _ h := l.mem h
  hit _ h := l.hit' h
  hit' _ h := l.hit h
  add _ _ _ _ h := l.add h
  smul r _ _ h := l.smul r h
  low _ _ h := (l.low h).symm

include l

lemma zero : l.rel 0 0 := by
  obtain ⟨y,h⟩ := l.hit U.zero_mem
  simpa only [zero_smul] using l.smul 0 h

lemma sub (h : l.rel x y) (g : l.rel z w) : l.rel (x - z) (y - w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact l.add h (by simpa only [neg_one_smul] using l.smul (-1) g)

lemma gen (h : l.rel x y) (g : l.rel z w) (hz : Gen L x z) : Gen L' y w := by
  obtain ⟨r,hr⟩ := hz
  exact ⟨r, (l.low (l.sub g (l.smul r h))).mp hr⟩

lemma kills (hk : Kills L U a) : Kills L' U' a := by
  intro y hy
  obtain ⟨x,h⟩ := l.hit' hy
  exact (l.low (l.smul _ h)).mp (hk (l.mem h))

lemma layer (h : Layer tight L U a) : Layer tight L' U' a where
  le := l.le'
  total y hy w hw := by
    obtain ⟨x,r⟩ := l.hit' hy
    obtain ⟨z,s⟩ := l.hit' hw
    exact (h.total (l.mem r) (l.mem s)).imp (l.gen r s) (l.gen s r)
  nonneg := h.nonneg
  kills _ hb hlt := l.kills (h.kills hb hlt)
  lower _ hb hk := h.lower hb (l.symm.kills hk)
  strict ht := by
    obtain ⟨ha,x,hx⟩ := h.basic ht
    obtain ⟨y,r⟩ := l.hit hx.mem
    refine ⟨ha,y,l.mem' r, ?_, fun c => (l.low (l.smul c r)).symm.trans (hx.ann c)⟩
    intro w hw
    obtain ⟨z,s⟩ := l.hit' hw
    exact l.gen r s (hx.gen (l.mem s))

lemma eq (h : L = U) : L' = U' := by
  apply le_antisymm l.le'
  subst U
  intro y hy
  obtain ⟨x,r⟩ := l.hit' hy
  exact (l.low r).mp (l.mem r)

/-- Lift any cut. -/
lemma cut (h₁ : L ≤ V) (h₂ : V ≤ U) :
    ∃ V', Nonempty (Link L V L' V') ∧ Nonempty (Link V U V' U') := by
  let V' : Submodule (Ainf p) N :=
    { carrier := {y | ∃ x ∈ V, l.rel x y}
      zero_mem' := ⟨0, V.zero_mem, l.zero⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,r⟩ ⟨z,hz,s⟩
        exact ⟨_, V.add_mem hx hz, l.add r s⟩
      smul_mem' := by
        rintro c _ ⟨x,hx,r⟩
        exact ⟨_, V.smul_mem c hx, l.smul c r⟩ }
  have lo : L' ≤ V' := by
    intro y hy
    obtain ⟨x,r⟩ := l.hit' (l.le' hy)
    exact ⟨x, h₁ ((l.low r).mpr hy), r⟩
  have hi : V' ≤ U' := by rintro _ ⟨_,_,r⟩; exact l.mem' r
  refine ⟨V', ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { le := h₁
        le' := lo
        rel := fun x y => x ∈ V ∧ l.rel x y
        mem := fun _ _ r => r.1
        mem' := fun x _ r => ⟨x,r⟩
        hit := fun _ hx => (l.hit (h₂ hx)).imp (fun _ r => ⟨hx,r⟩)
        hit' := fun _ hy => hy
        add := fun _ _ _ _ r s => ⟨V.add_mem r.1 s.1, l.add r.2 s.2⟩
        smul := fun c _ _ r => ⟨V.smul_mem c r.1, l.smul c r.2⟩
        low := fun _ _ r => l.low r.2 }
  · refine { l with le := h₂, le' := hi, low := ?_ }
    intro x y r
    refine ⟨fun hx => ⟨x,hx,r⟩, ?_⟩
    rintro ⟨z,hz,s⟩
    exact mem_of_sub (h₁ ((l.low (l.sub r s)).mpr (by rw [sub_self]; exact L'.zero_mem))) hz

lemma chain (h : Chain tight L U a) : Chain tight L' U' a := by
  induction h generalizing L' U' with
  | refl => rw [l.eq rfl]; exact .refl
  | step g h ih =>
    obtain ⟨_,⟨l₁⟩,⟨l₂⟩⟩ := l.cut g.le h.le
    exact (ih l₁).step (l₂.layer h)

end Link

namespace Link

/-- Linear map inducing an isomorphism. -/
@[no_expose] def linear (f : M →ₗ[Ainf p] N)
    (hl : L ≤ U) (hl' : L' ≤ U')
    (hinto : ∀ ⦃x⦄, x ∈ U → f x ∈ U')
    (hker : ∀ ⦃x⦄, x ∈ U → (x ∈ L ↔ f x ∈ L'))
    (honto : ∀ ⦃y⦄, y ∈ U' → ∃ x ∈ U, y - f x ∈ L') : Link L U L' U' where
  le := hl
  le' := hl'
  rel x y := x ∈ U ∧ y - f x ∈ L'
  mem _ _ r := r.1
  mem' _ _ r := mem_of_sub (hl' r.2) (hinto r.1)
  hit x hx := ⟨f x,hx,by rw [sub_self]; exact L'.zero_mem⟩
  hit' _ hy := honto hy
  add _ _ _ _ r s := by
    refine ⟨U.add_mem r.1 s.1, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact L'.add_mem r.2 s.2
  smul c _ _ r := by
    refine ⟨U.smul_mem c r.1, ?_⟩
    rw [map_smul, ← smul_sub]
    exact L'.smul_mem c r.2
  low x y r := by
    rw [hker r.1]
    exact ⟨mem_of_sub r.2, mem_of_sub (by rw [← neg_sub]; exact L'.neg_mem r.2)⟩

@[no_expose] def image (f : M →ₗ[Ainf p] N) (U : Submodule (Ainf p) M)
    (L' : Submodule (Ainf p) N) :
    Link (U ⊓ L'.comap f) U L' (L' ⊔ U.map f) := by
  refine linear f inf_le_left le_sup_left
    (fun x hx => Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
    (fun x hx => by rw [Submodule.mem_inf, Submodule.mem_comap, and_iff_right hx]) ?_
  intro y hy
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hw
  exact ⟨x,hx, by rwa [add_sub_cancel_right]⟩

@[no_expose] def swap (U V : Submodule (Ainf p) M) :
    Link (U ⊓ V) U V (V ⊔ U) := by
  simpa only [Submodule.map_id, Submodule.comap_id] using image LinearMap.id U V

end Link

namespace Chain

/-- Cut the chain through V, f.g. in tight mode. This is a Schreier refinement
argument with the extra f.g. check handled by descending along a layer. -/
lemma cut (h : Chain tight L U a) (hle : V ≤ U) (hfg : tight → V.FG) :
    ∃ b c, Chain tight L (L ⊔ V) b ∧ Chain tight (L ⊔ V) U c ∧ b + c = a := by
  induction h generalizing V with
  | refl =>
      rw [sup_eq_left.mpr hle]
      exact ⟨0,0,.refl,.refl,add_zero _⟩
  | @step W U d e g h ih =>
      -- Cut upper layer; descending through first piece preserves f.g.
      obtain ⟨b,c,hb,hc,hbc⟩ := h.cut hle hfg
      have hfg' : tight → (V ⊓ W).FG := fun ht =>
        (((Link.swap V W).symm.layer hb).fg_iff ht).mpr (hfg ht)
      obtain ⟨i,j,hi,hj,hij⟩ := ih inf_le_right hfg'
      rw [← sup_inf_assoc_of_le V g.le] at hi hj
      -- Two transpositions
      have eq : W ⊔ (L ⊔ V) = W ⊔ V := by rw [← sup_assoc, sup_eq_left.mpr g.le]
      rw [← eq] at hb hc
      have lo := hi.step ((Link.swap _ W).symm.layer hb)
      rw [inf_comm] at hj
      have up := (Link.swap W _).chain hj
      rw [sup_comm] at hc
      exact ⟨_,_,lo, up.step hc, by rw [add_add_add_comm, hij, hbc]⟩

lemma loose_cut (h : Chain False L U a) (hl : L ≤ V) (hu : V ≤ U) :
    ∃ b c, Chain False L V b ∧ Chain False V U c ∧ b + c = a := by
  simpa only [sup_eq_right.mpr hl] using h.cut hu False.elim

lemma layer_eq (h : Chain False L U a) (g : Layer False L U b) : a = b := by
  induction h generalizing b with
  | refl => exact g.unique (.refl (tight := False) _) |>.symm
  | step h i ih =>
    obtain ⟨_,_,h₁,h₂,e⟩ := g.loose_cut h.le i.le
    rw [ih h₁, i.unique h₂, e]

lemma unique_loose (h : Chain False L U a) (g : Chain False L U b) : a = b := by
  induction h generalizing b with
  | refl => exact (g.layer_eq (.refl _)).symm
  | step h i ih =>
    obtain ⟨_,_,g₁,g₂,e⟩ := g.loose_cut h.le i.le
    rw [ih g₁, ← g₂.layer_eq i, e]

lemma unique {t : Prop} (h : Chain tight L U a) (g : Chain t L U b) : a = b :=
  h.loose.unique_loose g.loose

end Chain

end Length
end OAI.NumberTheory.BSD.RADCOM.Witt
