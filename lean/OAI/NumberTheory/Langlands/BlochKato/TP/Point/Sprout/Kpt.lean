module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Pool

/-!
# Compact sets

Presentations indexed by nets for entropy calculations later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

abbrev Tu (W : Field) (α : Type) := α → X W

variable {W : Field} {α β ι κ : Type}

def restr (f : α → β) (x : Tu W β) := x ∘ f

def Kpt (Y : Set (Tu W α)) := Pre.compact (Endo W) Y

variable {Y Z : Set (Tu W α)}

abbrev orb (x : Tu W α) := MulAction.orbit (Endo W) x

theorem k_orb (x : Tu W α) : Kpt (orb x) := .inr ⟨x,rfl⟩

theorem self_orb (x : Tu W α) : x ∈ orb x := ⟨1,one_smul _ _⟩

theorem eval_bot : eval (⊥ : Obs W α) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨_,_,t⟩ := (eval_possible hx).exists
  exact t

theorem Kpt.of_separated [Countable α]
    (h : ∀ x, (theory Y).sat x → x ∈ Y) : Kpt Y := by
  rcases Y.eq_empty_or_nonempty with e|⟨z,hz⟩
  · exact .inl e
  obtain ⟨x,hx⟩ := generic (theory Y) (fun _ a => eval_possible (a hz))
  refine .inr ⟨x, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact h _ (fun _ a => m.preserves _ x ((hx _).mpr (Conj.gen a).need))
  · exact fun y hy => homogeneous x y fun A a =>
      eval_need (Γ := (theory Y).basis) (fun _ b => b hy) ((hx A).mp a)

theorem Kpt.separated [Countable α] (h : Kpt Y)
    (x : Tu W α) (hx : (theory Y).sat x) : x ∈ Y := by
  rcases h with rfl|⟨z,rfl⟩
  · rw [← eval_bot]; exact hx ⊥ (empty_subset _)
  · exact homogeneous z x fun A a => hx A (by
      rintro _ ⟨m,rfl⟩; exact m.preserves A _ a)

theorem Kpt.inter [Countable α] (a : Kpt Y) (b : Kpt Z) : Kpt (Y ∩ Z) :=
  .of_separated fun _ h =>
    ⟨a.separated _ (fun _ t => h _ (inter_subset_left.trans t)),
     b.separated _ (fun _ t => h _ (inter_subset_right.trans t))⟩

theorem k_iInter [Countable α] {Y : ι → Set (Tu W α)} (a : ∀ i, Kpt (Y i)) :
    Kpt (⋂ i, Y i) :=
  .of_separated fun _ h =>
    mem_iInter.mpr fun i => (a i).separated _ (fun _ t => h _ ((iInter_subset _ i).trans t))

theorem k_eval [Countable α] (A : Obs W α) : Kpt (eval A) :=
  .of_separated fun _ h => h A Subset.rfl

structure Net (A : ι → Obs W α) (Y : Set (Tu W α)) : Prop where
  inh : Nonempty ι
  directed : Directed (· ≥ ·) A
  inside (i) : Y ⊆ eval (A i)
  exact {x} : (∀ i, x ∈ eval (A i)) → x ∈ Y

abbrev Above (Y : Set (Tu W α)) := (theory Y).basis

instance (Y : Set (Tu W α)) : Nonempty (Above Y) := ⟨⟨⊤,(theory Y).top⟩⟩

theorem Kpt.net [Countable α] (a : Kpt Y) : Net (Subtype.val : Above Y → _) Y where
  inh := inferInstance
  directed p q := by
    obtain ⟨_,k,r⟩ := (theory Y).directed _ p.prop _ q.prop
    exact ⟨⟨_,k⟩,le_inf_iff.mp r⟩
  inside p := p.prop
  exact h := a.separated _ (fun _ t => h ⟨_,t⟩)

theorem net_eval (A : Obs W α) : Net (fun _ : Unit => A) (eval A) :=
  ⟨inferInstance,fun _ _ => ⟨(),le_rfl,le_rfl⟩,fun _ => Subset.rfl,fun h => h ()⟩

variable {A : ι → Obs W α}

theorem Net.kpt [Countable α] (a : Net A Y) : Kpt Y :=
  .of_separated fun _ h => a.exact (fun i => h _ (a.inside i))

theorem Net.sub (a : Net A Y) (f : α → β) :
    Net (fun i => (A i).sub f) (restr f ⁻¹' Y) :=
  ⟨a.inh,by
    intro i j
    obtain ⟨_,hi,hj⟩ := a.directed i j
    exact ⟨_,Obs.sub_mono hi f,Obs.sub_mono hj f⟩,
   fun i _ h => eval_sub.mpr (a.inside i h), fun h => a.exact h⟩

theorem Net.inter (a : Net A Y) {B : κ → Obs W α} (b : Net B Z) :
    Net (fun i : ι × κ => A i.1 ⊓ B i.2) (Y ∩ Z) where
  inh := ⟨(a.inh.some,b.inh.some)⟩
  directed i j := by
    obtain ⟨s,u,v⟩ := a.directed i.1 j.1
    obtain ⟨t,w,z⟩ := b.directed i.2 j.2
    exact ⟨(s,t),inf_le_inf u w,inf_le_inf v z⟩
  inside i _ h := eval_inf.mpr ⟨a.inside _ h.1,b.inside _ h.2⟩
  exact h := ⟨a.exact (fun i => (eval_inf.mp (h (i,b.inh.some))).1),
    b.exact (fun i => (eval_inf.mp (h (a.inh.some,i))).2)⟩

theorem Kpt.sub [Countable α] [Countable β] (a : Kpt Y) (f : α → β) :
    Kpt (restr f ⁻¹' Y) :=
  (a.net.sub f).kpt

def Net.sys (a : Net A Y) : System W α where
  basis := {B | ∃ i, A i ≤ B}
  top := ⟨a.inh.some,le_top⟩
  directed := by
    rintro _ ⟨i,u⟩ _ ⟨j,v⟩
    obtain ⟨_,r,s⟩ := a.directed i j
    exact ⟨_,⟨_,le_rfl⟩,le_inf (le_trans r u) (le_trans s v)⟩

theorem Net.of_sat (a : Net A Y) {x} (h : a.sys.sat x) : x ∈ Y :=
  a.exact (fun i => h _ ⟨i,le_rfl⟩)

theorem Obs.project_mono {A B : Obs W α} (le : A ≤ B)
    (f : β → α) (hf : Function.Injective f) :
    A.project f hf ≤ B.project f hf :=
  fun i => image_mono (le i)

private theorem project_split [Countable α] [Countable β]
    {A : ι → Obs W (β ⊕ α)} {Y} (a : Net A Y) (x)
    (h : ∀ i, x ∈ eval (A i).left) : ∃ y, Sum.elim x y ∈ Y := by
  obtain ⟨y,t⟩ := solve a.sys x (by
    rintro _ ⟨i,r⟩
    exact eval_mono (Obs.project_mono r _ _) (h i))
  exact ⟨y,a.of_sat t⟩

theorem Net.project [Countable α] [Countable β] (a : Net A Y)
    (f : β → α) (hf : Function.Injective f) :
    Net (fun i => (A i).project f hf) (restr f '' Y) where
  inh := a.inh
  directed i j := by
    obtain ⟨_,r,s⟩ := a.directed i j
    exact ⟨_,Obs.project_mono r f hf,Obs.project_mono s f hf⟩
  inside i := by
    rintro _ ⟨_,y,rfl⟩
    exact eval_project (a.inside i y) f hf
  exact {x} h := by
    classical
    let g := Function.extend f Sum.inl Sum.inr
    obtain ⟨y,t⟩ := project_split (a.sub g) x fun i => eval_mono (by
      rintro j _ ⟨z,hz,rfl⟩
      apply Obs.mem_left.mpr
      refine ⟨z,?_⟩
      change Sum.elim (z ∘ f) z ∘ g ∈ (A i).test j
      convert hz using 2
      funext p
      by_cases a : ∃ q, f q = p
      · obtain ⟨q,rfl⟩ := a
        simp [g,hf.extend_apply]
      · simp [g,Function.extend,a]) (h i)
    refine ⟨_,(show restr g _ ∈ Y from t),?_⟩
    funext p; simp [restr,g,hf.extend_apply]

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
