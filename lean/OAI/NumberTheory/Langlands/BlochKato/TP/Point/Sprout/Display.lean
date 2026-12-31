module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Cost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.PriceChain

/-!
# Compact quotients as Stone sets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set
open Pre (compact)

structure Display (W : Field) (Y : Type) [MulAction (Endo W) Y] where
  α : Type
  [small : Countable α]
  has : Tu W α → Y → Prop
  unique {x y z} : has x y → has x z → y=z
  move (m : Endo W) {x y} : has x y → has (m • x) (m • y)
  surj (y) : ∃ x, has x y
  kernel : Kpt {z | ∃ y, has (fst z) y ∧ has (snd z) y}

attribute [instance] Display.small

def stone (W : Field) (Y : Type) [MulAction (Endo W) Y] :=
  Nonempty (Display W Y)

variable {W : Field} {Y Z : Type} [MulAction (Endo W) Y] [MulAction (Endo W) Z]

namespace Display

variable (d : Display W Y)

def pre (A : Set Y) : Set (Tu W d.α) :=
  {x | ∃ y ∈ A, d.has x y}

def img (T : Set (Tu W d.α)) : Set Y :=
  {y | ∃ x ∈ T, d.has x y}

theorem ip (A) : d.img (d.pre A) = A := by
  ext y
  constructor
  · rintro ⟨_,⟨_,h,a⟩,b⟩; exact d.unique a b ▸ h
  · intro h
    obtain ⟨_,a⟩ := d.surj y
    exact ⟨_,⟨_,h,a⟩,a⟩

theorem mem {x y} (h : d.has x y) (A) :
    x ∈ d.pre A ↔ y ∈ A :=
  ⟨by rintro ⟨_,g,r⟩; exact d.unique r h ▸ g, fun g => ⟨_,g,h⟩⟩

theorem pre_mono : Monotone d.pre := by
  rintro _ _ le _ ⟨_,g,r⟩
  exact ⟨_,le g,r⟩

theorem pre_compact {A} (a : compact (Endo W) A) : Kpt (d.pre A) := by
  rcases a with rfl|⟨y,rfl⟩
  · exact .inl (eq_empty_of_forall_notMem (by rintro _ ⟨_,g,_⟩; exact g))
  obtain ⟨x,h⟩ := d.surj y
  convert (d.kernel.inter ((k_orb x).sub Sum.inl)).net.project Sum.inr Sum.inr_injective |>.kpt using 1
  apply Subset.antisymm
  · rintro z ⟨_,⟨m,rfl⟩,g⟩
    exact ⟨Sum.elim (m • x) z, ⟨⟨_,d.move m h,g⟩,⟨m,rfl⟩⟩,rfl⟩
  · rintro _ ⟨_,⟨⟨_,r,s⟩,m,e⟩,rfl⟩
    exact ⟨_,⟨m,d.unique (d.move m h) ((show m • x = _ from e).symm ▸ r)⟩,s⟩

theorem dom_compact : Kpt (d.pre univ) := by
  convert (d.kernel.net.project Sum.inl Sum.inl_injective).kpt using 1
  ext x
  exact ⟨by rintro ⟨_,_,g⟩; exact ⟨Sum.elim x x,⟨_,g,g⟩,rfl⟩,
    by rintro ⟨_,⟨_,g,_⟩,rfl⟩; exact ⟨_,trivial,g⟩⟩

theorem img_compact {T} (a : Kpt T) (sub : T ⊆ d.pre univ) :
    compact (Endo W) (d.img T) := by
  rcases a with rfl|⟨x,rfl⟩
  · exact .inl (eq_empty_of_forall_notMem (by rintro _ ⟨_,g,_⟩; exact g))
  obtain ⟨y,_,h⟩ := sub (self_orb x)
  refine .inr ⟨y,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact ⟨_,⟨m,rfl⟩,d.move m h⟩
  · rintro _ ⟨_,⟨m,rfl⟩,g⟩
    exact ⟨m,d.unique (d.move m h) g⟩

theorem compact_of_pre {A} (a : Kpt (d.pre A)) :
    compact (Endo W) A :=
  d.ip A ▸ d.img_compact a (d.pre_mono (subset_univ A))

def prod (e : Display W Z) : Display W (Y × Z) where
  α := d.α ⊕ e.α
  has x p := d.has (fst x) p.1 ∧ e.has (snd x) p.2
  unique a b := Prod.ext (d.unique a.1 b.1) (e.unique a.2 b.2)
  move m _ _ a := ⟨d.move m a.1,e.move m a.2⟩
  surj p := by
    obtain ⟨x,g⟩ := d.surj p.1
    obtain ⟨y,h⟩ := e.surj p.2
    exact ⟨Sum.elim x y,g,h⟩
  kernel := by
    let f : d.α → d.α ⊕ e.α := Sum.inl
    let g : e.α → d.α ⊕ e.α := Sum.inr
    convert (d.kernel.sub (Sum.map f f)).inter (e.kernel.sub (Sum.map g g)) using 1
    apply Subset.antisymm
    · rintro _ ⟨_,⟨a,b⟩,c,h⟩
      exact ⟨⟨_,a,c⟩,⟨_,b,h⟩⟩
    · rintro _ ⟨⟨y,a,c⟩,z,b,h⟩
      exact ⟨(y,z),⟨a,b⟩,c,h⟩

theorem sub {f : Y → Z} (e : Display W Z)
    (eq : Pre.equivar (Endo W) f) (inj : Function.Injective f)
    (c : compact (Endo W) (range f)) : stone W Y :=
  ⟨{
    α := e.α
    has := fun x y => e.has x (f y)
    unique := fun s t => inj (e.unique s t)
    move := fun m x y h => by rw [eq]; exact e.move m h
    surj := fun _ => e.surj _
    kernel := by
      convert e.kernel.inter ((e.pre_compact c).sub Sum.inl) using 1
      apply Subset.antisymm
      · rintro _ ⟨_,g,h⟩; exact ⟨⟨_,g,h⟩,_,⟨_,rfl⟩,g⟩
      · rintro _ ⟨⟨_,g,h⟩,_,⟨_,rfl⟩,a⟩
        exact ⟨_,a,e.unique g a ▸ h⟩
  }⟩

theorem quot (d : Display W Y) {f : Y → Z}
    (eq : Pre.equivar (Endo W) f) (sur : Function.Surjective f)
    (c : compact (Endo W) {p : Y × Y | f p.1 = f p.2}) : stone W Z :=
  ⟨{
    α := d.α
    has := fun x z => ∃ y, d.has x y ∧ f y = z
    unique := by
      rintro _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩; exact congrArg f (d.unique h k)
    move := by
      rintro m _ _ ⟨_,h,rfl⟩; exact ⟨_,d.move m h,eq m _⟩
    surj := by
      intro z
      obtain ⟨y,rfl⟩ := sur z
      obtain ⟨_,a⟩ := d.surj y
      exact ⟨_,_,a,rfl⟩
    kernel := by
      convert! (d.prod d).pre_compact c using 1
      apply Subset.antisymm
      · rintro _ ⟨_,⟨y,a,rfl⟩,z,b,h⟩
        exact ⟨(y,z),h.symm,a,b⟩
      · rintro _ ⟨⟨y,z⟩,h,a,b⟩
        exact ⟨_,⟨y,a,h⟩,z,b,rfl⟩
  }⟩

theorem pi {ι : Type} [Countable ι] {Y : ι → Type} [∀ i, MulAction (Endo W) (Y i)]
    (d : ∀ i, Display W (Y i)) : stone W (∀ i, Y i) :=
  ⟨{
    α := Σ i, (d i).α
    has := fun x y => ∀ i, (d i).has (fun j => x ⟨i,j⟩) (y i)
    unique := fun g h => funext fun i => (d i).unique (g i) (h i)
    move := fun m x _ h i => (d i).move (x := fun j => x ⟨i,j⟩) m (h i)
    surj := by
      intro y
      choose x g using fun i => (d i).surj (y i)
      exact ⟨fun p => x p.1 p.2,g⟩
    kernel := by
      let f (i) : (d i).α → Σ i, (d i).α := fun j => ⟨i,j⟩
      convert k_iInter (fun i => (d i).kernel.sub (Sum.map (f i) (f i))) using 1
      apply Subset.antisymm
      · rintro _ ⟨_,g,h⟩
        exact mem_iInter.mpr fun i => ⟨_,g i,h i⟩
      · intro z hz
        have h (i) : ∃ y, (d i).has (restr (f i) (fst z)) y ∧
            (d i).has (restr (f i) (snd z)) y :=
          mem_iInter.mp hz i
        choose y hy using h
        exact ⟨y,fun i => (hy i).1,fun i => (hy i).2⟩
  }⟩

theorem base : stone W (X W) :=
  ⟨{
    α := Unit
    has := fun x y => x () = y
    unique := fun g h => g.symm.trans h
    move := fun m _ _ h => congrArg m.act h
    surj := fun y => ⟨fun _ => y,rfl⟩
    kernel := by
      convert k_eval (same (W := W) (Sum.inl ()) (Sum.inr ())) using 1
      ext z
      rw [eval_same]
      exact ⟨by rintro ⟨_,g,h⟩; exact g.trans h.symm, fun h => ⟨_,h,rfl⟩⟩
  }⟩

end Display
end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
