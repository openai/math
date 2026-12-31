module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Valuation

/-! # Places of fields -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable (L M N : Type) [Field L] [Field M] [Field N]

/-- Place of fields, packaged with arbitrary values outside the domain. -/
structure Place where
  dom : Subring L
  val : L → M
  zero : val 0 = 0
  one : val 1 = 1
  add : ∀ {x y}, x ∈ dom → y ∈ dom → val (x+y) = val x + val y
  mul : ∀ {x y}, x ∈ dom → y ∈ dom → val (x*y) = val x * val y
  outside : ∀ {x}, x ∉ dom → x⁻¹ ∈ dom ∧ val x⁻¹ = 0

variable {L M N}
namespace Place
variable (f : Place L M) {A : Subring L} {B : Subring M} {x y : L}
instance : CoeFun (Place L M) (fun _ => L → M) := ⟨val⟩

attribute [simp] zero one

def on (h : A ≤ f.dom) : A →+* M where
  toFun x := f x
  map_zero' := f.zero
  map_one' := f.one
  map_add' x y := f.add (h x.property) (h y.property)
  map_mul' x y := f.mul (h x.property) (h y.property)

@[simp] lemma on_apply (h : A ≤ f.dom) (x : A) : f.on h x = f x := rfl

lemma neg (hx : x ∈ f.dom) : f (-x) = - f x := map_neg (f.on le_rfl) ⟨_,hx⟩

lemma sub (hx : x ∈ f.dom) (hy : y ∈ f.dom) : f (x-y) = f x - f y :=
  map_sub (f.on le_rfl) ⟨_,hx⟩ ⟨_,hy⟩

lemma invert (hx : x ∈ f.dom) (hn : f x ≠ 0) : x⁻¹ ∈ f.dom ∧ f x⁻¹ = (f x)⁻¹ := by
  have hi : x⁻¹ ∈ f.dom := by
    by_contra h
    simpa [hn] using (f.outside h).2
  have x0 : x ≠ 0 := by rintro rfl; exact hn f.zero
  exact ⟨hi, eq_inv_of_mul_eq_one_right (by rw [← f.mul hx hi, mul_inv_cancel₀ x0, f.one])⟩

def pre (B : Subring M) : Subring L where
  carrier := { x | x ∈ f.dom ∧ f x ∈ B }
  zero_mem' := ⟨f.dom.zero_mem, by simp⟩
  one_mem' := ⟨f.dom.one_mem, by simp⟩
  add_mem' := fun ⟨hx,a⟩ ⟨hy,b⟩ =>
    ⟨add_mem hx hy, by rw [f.add hx hy]; exact add_mem a b⟩
  mul_mem' := fun ⟨hx,a⟩ ⟨hy,b⟩ =>
    ⟨mul_mem hx hy, by rw [f.mul hx hy]; exact mul_mem a b⟩
  neg_mem' := fun ⟨hx,a⟩ => ⟨neg_mem hx, by rw [f.neg hx]; exact neg_mem a⟩

def onTo (h : A ≤ f.pre B) : A →+* B :=
  (f.on (fun _ hx => (h hx).1)).codRestrict _ (fun x => (h x.property).2)

lemma ahead {B' : Subring M} (h : B ≤ B') : f.pre B ≤ f.pre B' :=
  fun _ hx => ⟨hx.1,h hx.2⟩

def send (A : Subring L) : Subring M := (f.on (inf_le_right (a := A))).range

lemma begin_send (h : A ≤ f.dom) : A ≤ f.pre (f.send A) :=
  fun _ hx => ⟨h hx, ⟨⟨_,hx,h hx⟩, rfl⟩⟩

lemma send_le (h : A ≤ f.pre B) : f.send A ≤ B := by
  rintro _ ⟨x,rfl⟩
  exact (h x.property.1).2

def vpre (v : ValuationSubring M) : ValuationSubring L where
  toSubring := f.pre v.toSubring
  mem_or_inv_mem' x := by
    by_cases hx : x ∈ f.dom
    · by_cases h : f x ∈ v
      · exact .inl ⟨hx,h⟩
      · obtain ⟨m,e⟩ := f.invert hx (fun e => h (e ▸ v.zero_mem))
        exact .inr ⟨m,e.symm ▸ (v.mem_or_inv_mem _).resolve_left h⟩
    · exact .inr ⟨(f.outside hx).1, by rw [(f.outside hx).2]; exact v.zero_mem⟩

def thenDo (g : Place M N) : Place L N where
  dom := f.pre g.dom
  val x := g (f x)
  zero := by simp
  one := by simp
  add hx hy := by rw [f.add hx.1 hy.1, g.add hx.2 hy.2]
  mul hx hy := by rw [f.mul hx.1 hy.1, g.mul hx.2 hy.2]
  outside := by
    intro x h
    by_cases hx : x ∈ f.dom
    · have a : f x ∉ g.dom := fun m => h ⟨hx,m⟩
      obtain ⟨m,e⟩ := f.invert hx (fun e => a (e ▸ g.dom.zero_mem))
      exact ⟨⟨m,e.symm ▸ (g.outside a).1⟩, e.symm ▸ (g.outside a).2⟩
    · obtain ⟨m,e⟩ := f.outside hx
      exact ⟨⟨m,e.symm ▸ g.dom.zero_mem⟩, e.symm ▸ g.zero⟩

lemma then_pre (g : Place M N) (C : Subring N) :
    (f.thenDo g).pre C = f.pre (g.pre C) := by
  ext; exact and_assoc

def full (f : L →+* M) : Place L M where
  dom := ⊤
  val := f
  zero := map_zero f
  one := map_one f
  add _ _ := map_add f ..
  mul _ _ := map_mul f ..
  outside h := (h trivial).elim

def id (L : Type) [Field L] := full (RingHom.id L)

@[simp] lemma id_pre (A : Subring L) : (id L).pre A = A := by
  ext; exact ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩

def equalizer (g : Place L M) : Subring L where
  carrier := { x | x ∈ f.dom ∧ x ∈ g.dom ∧ f x = g x }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun ⟨x,X,e⟩ ⟨y,Y,d⟩ =>
    ⟨add_mem x y, add_mem X Y, by rw [f.add x y,g.add X Y,e,d]⟩
  mul_mem' := fun ⟨x,X,e⟩ ⟨y,Y,d⟩ =>
    ⟨mul_mem x y, mul_mem X Y, by rw [f.mul x y,g.mul X Y,e,d]⟩
  neg_mem' := fun ⟨x,X,e⟩ => ⟨neg_mem x, neg_mem X, by rw [f.neg x,g.neg X,e]⟩

end Place
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
