module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Average
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Certificate

/-!
# Families with buffer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable {X Y Z : Space G P} {L M : Obj G P} {c d e : Width}
  {a b : ℝ}

/-- Internal list (read also just outside the averaging range). -/
structure Deck (L : Obj G P) where
  pack : ℤ → Pack L

def Deck.atDial (S : Deck L) (j : Dial G c) : Pack L :=
  ⟨fun i => S.pack (j i) i⟩

abbrev Strip (X : Space G P) (c : Width) := Dial G c → Set X

def push (f : X ⟶ Y) (A : Strip X c) : Strip Y c :=
  fun j => f '' (A j)

variable {A B : Strip X c} {j : Dial G c}

theorem push_mem (f : X ⟶ Y) {x} (hx : x ∈ A j) : f x ∈ push f A j := ⟨_,hx,rfl⟩

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : Strip X c) :
    push g (push f A) = push (f ≫ g) A :=
  funext fun _ => Set.image_image ..

theorem push_add (f : X ⟶ Y) (A B : Strip X c) :
    push f (A+B) = push f A + push f B :=
  funext fun _ => Set.image_add ..

@[simp] theorem push_id (A : Strip X c) : push (𝟙 _) A = A :=
  funext fun _ => Set.image_id _

def Fits (A : Strip X c) (a : ℝ) : Prop := ∀ ⦃j x⦄, x ∈ A j → Level a x

theorem Fits.mono (h : Fits A a) (le : a ≤ b) : Fits A b :=
  fun _ _ hx => (h hx).mono le

theorem Fits.add (h : Fits A a) (k : Fits B a) : Fits (A+B) a := by
  rintro _ _ ⟨_,hx,_,hy,rfl⟩; exact (h hx).add (k hy)

theorem Fits.push (h : Fits A a) (f : X ⟶ Y) : Fits (push f A) a := by
  rintro _ _ ⟨_,hx,rfl⟩; exact (h hx).map f

structure Shape (A : Strip X c) : Prop where
  presentation : ∃ (L : Obj G P) (S : Pack L) (φ : Pre L → X), Plot S φ ∧
    ∃ D : Deck L, ∀ j, (D.atDial j).body ⊆ S.body ∧ φ '' (D.atDial j).body = A j
  step {j : Dial G c} : A j ⊆ A j.up

namespace Shape

theorem plot (h : Shape A) (j) : ∃ (L : Obj G P) (S : Pack L) (φ : Pre L → X),
    Plot S φ ∧ φ '' S.body = A j := by
  obtain ⟨_,_,_,g,_,r⟩ := h.presentation
  exact ⟨_,_,_,g.mono (r j).1, (r j).2⟩

theorem zero (h : Shape A) : 0 ∈ A j := by
  obtain ⟨_,S,_,g,e⟩ := h.plot j
  rw [← e]; exact ⟨_,S.zero_mem,g.zero⟩

theorem push (h : Shape A) (f : X ⟶ Y) : Shape (push f A) := by
  obtain ⟨_,_,_,g,D,r⟩ := h.presentation
  refine ⟨⟨_,_,_,g.map f,D,fun j => ?_⟩,fun hx => Set.image_mono h.step hx⟩
  exact ⟨(r j).1,by rw [Internal.push,← (r j).2,Set.image_image]⟩

open Raw in
theorem add (h : Shape A) (k : Shape B) : Shape (A+B) := by
  obtain ⟨L,S,φ,g,D,r⟩ := h.presentation
  obtain ⟨M,T,ψ,i,E,t⟩ := k.presentation
  refine ⟨⟨_,_,_,(g.left T).add (i.right S),⟨fun n => (D.pack n).prod (E.pack n)⟩,fun j => ?_⟩,
    fun hx => Set.add_subset_add h.step k.step hx⟩
  change ((D.atDial j).prod (E.atDial j)).body ⊆ _ ∧
    _ '' ((D.atDial j).prod (E.atDial j)).body = _
  rw [Pi.add_apply,← (r j).2,← (t j).2]
  refine ⟨fun _ hx => Pack.mem_prod.mpr
    ⟨(r j).1 (Pack.mem_prod.mp hx).1,(t j).1 (Pack.mem_prod.mp hx).2⟩,
    Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,hx,rfl⟩
    exact Set.add_mem_add ⟨_,(Pack.mem_prod.mp hx).1,rfl⟩ ⟨_,(Pack.mem_prod.mp hx).2,rfl⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x.pair y,by simp [hx,hy],by simp⟩

theorem fits (h : Shape A) : ∃ a, Fits A a := by
  obtain ⟨_,S,φ,g,D,r⟩ := h.presentation
  obtain ⟨x,e⟩ := S.generic
  have hx : x ∈ S.body := by rw [e]; exact MulAction.mem_orbit_self x
  obtain ⟨a,ha⟩ := exists_level (φ x)
  refine ⟨a, fun j y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := (r j).2.ge hy
  obtain ⟨u,rfl⟩ := e.le ((r j).1 hz)
  rw [g.op _ hx]
  exact ha.op _

end Shape

structure Buffer (A : Strip X c) (a : ℝ) : Prop extends Shape A where
  slide {j : Dial G c} {x y : X} : x ∈ A j → Level a y → x+y ∈ A j.up

structure Belt (A : Strip X c) : Prop extends Shape A where
  buffer : ∃ a, Buffer A a

namespace Buffer

theorem belt (h : Buffer A a) : Belt A := ⟨h.toShape,_,h⟩

theorem mono (h : Buffer A a) (le : b ≤ a) : Buffer A b :=
  ⟨h.toShape,fun hx l => h.slide hx (l.mono le)⟩

theorem inside (h : Buffer A a) {x} (hx : Level a x) : x ∈ A j := by
  simpa using h.slide (j := j.dn) h.zero hx

theorem add (h : Buffer A a) (k : Shape B) : Buffer (A+B) a := by
  refine ⟨h.toShape.add k,?_⟩
  rintro _ _ _ ⟨_,hx,_,hy,rfl⟩ l
  rw [add_right_comm]
  exact Set.add_mem_add (h.slide hx l) (k.step hy)

theorem push (h : Buffer A a) {f : X ⟶ Y} (hf : Covers f) : Buffer (push f A) a := by
  refine ⟨h.toShape.push f,?_⟩
  rintro _ _ _ ⟨_,hx,rfl⟩ l
  obtain ⟨_,l',rfl⟩ := hf l
  exact ⟨_,h.slide hx l',map_add ..⟩

end Buffer

theorem Belt.add (h : Belt A) (k : Shape B) : Belt (A+B) :=
  let ⟨_,h⟩ := h.buffer; (h.add k).belt

theorem Belt.push (h : Belt A) {f : X ⟶ Y} (hf : Covers f) : Belt (push f A) :=
  let ⟨_,h⟩ := h.buffer; (h.push hf).belt

theorem push_neg_id (A : Strip X c) : push (-𝟙 X) A = -A := by
  funext j; simp [push]

theorem Fits.neg (h : Fits A a) : Fits (-A) a :=
  push_neg_id A ▸ h.push _

theorem Buffer.neg (h : Buffer A a) : Buffer (-A) a :=
  push_neg_id A ▸ h.push (fun _ _ l => ⟨_,l.neg,by simp⟩)

theorem Belt.neg (h : Belt A) : Belt (-A) :=
  let ⟨_,h⟩ := h.buffer; h.neg.belt

def Above (A : Strip X c) (B : Strip X d) : Prop :=
  ∃ a, Buffer A a ∧ Fits B a

namespace Above
variable {D : Strip X d}

theorem belt (h : Above A D) : Belt A := h.choose_spec.1.belt

theorem slide (h : Above A D) {k x y} (hx : x ∈ A j) (hy : y ∈ D k) :
    x+y ∈ A j.up :=
  let ⟨_,h,t⟩ := h; h.slide hx (t hy)

theorem neg_left (h : Above A D) : Above (-A) D :=
  let ⟨_,h,t⟩ := h; ⟨_,h.neg,t⟩

theorem neg_right (h : Above A D) : Above A (-D) :=
  let ⟨_,h,t⟩ := h; ⟨_,h,t.neg⟩

theorem push (h : Above A D) {f : X ⟶ Y} (hf : Covers f) :
    Above (push f A) (push f D) :=
  let ⟨_,h,t⟩ := h; ⟨_,h.push hf,t.push f⟩

end Above

abbrev lvl (X : Space G P) (a : ℝ) : Set X := { x | Level a x }

/-- Finite filtered spaces. -/
structure FiniteSpace (X : Space G P) : Prop where
  recognize (b : ℝ) :
    ∃ a ≤ b, ∀ ⦃L : Obj G P⦄ ⦃S : Pack L⦄ ⦃φ : Pre L → X⦄, Plot S φ →
      ∃ E : Pack L, (∀ x ∈ S.body, Level a (φ x) → x ∈ E.body) ∧
        ∀ x ∈ S.body, x ∈ E.body → Level b (φ x)
  bounds (a b : ℝ) :
    ∃ x : H G, Moderate x ∧ Upper (lvl X a) (lvl X b) x.val
  high (c : Width) (a : ℝ) : ∃ A : Strip X c, Buffer A a
  low (c : Width) (a : ℝ) : ∃ A : Strip X c, Belt A ∧ Fits A a

theorem finiteSpace_of_both (hy : FiniteSpace Y) (hz : FiniteSpace Z)
    {f : X ⟶ Y} {g : Z ⟶ X} (hf : Reflects f) (hg : Covers g) : FiniteSpace X where
  recognize b := by
    obtain ⟨a,le,h⟩ := hy.recognize b
    refine ⟨a,le,fun _ _ _ k => ?_⟩
    obtain ⟨E,w,v⟩ := h (k.map f)
    exact ⟨E,fun _ hx l => w _ hx (l.map f),fun _ hx he => hf (v _ hx he)⟩
  bounds a b := by
    obtain ⟨x,m,h⟩ := hy.bounds a b
    exact ⟨x,m,h.via f (fun _ l => Level.map l f) (fun _ l => hf l)⟩
  high c a :=
    let ⟨_,h⟩ := hz.high c a
    ⟨_,h.push hg⟩
  low c a :=
    let ⟨_,h,k⟩ := hz.low c a
    ⟨_,h.push hg,k.push g⟩

theorem FiniteSpace.iso (hx : FiniteSpace X) (f : X ⟶ Y) [IsIso f] :
    FiniteSpace Y := finiteSpace_of_both hx hx (reflects_iso (inv f)) (covers_iso f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
