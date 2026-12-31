module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Lens

/-!
Tuples in inverse systems of lens quotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble

variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
  {I : Type} [Preorder I]

structure Spool (I : Type) [Preorder I] (E : Point) (A : Type)
    [AddCommGroup A] [Module E.R A] where
  lens : I → Lens E A
  mono : Monotone (fun i => (lens i).den)

namespace Spool

variable (s : Spool I E A) {i j k : I}

abbrev Track := ∀ i, (s.lens i).Q

instance clearTrack : Clear E s.Track := clear_pi

def scan : A →ₗ[E.R] s.Track := LinearMap.pi fun i => (s.lens i).proj

def edge (h : i ≤ j) : (s.lens i).Q →ₗ[E.R] (s.lens j).Q := Lens.further (s.mono h)

theorem edge_proj (h : i ≤ j) (a) : s.edge h ((s.lens i).proj a) = (s.lens j).proj a :=
  Lens.further_ap _ _

theorem self_edge (x : (s.lens i).Q) : s.edge le_rfl x = x := by
  obtain ⟨a,rfl⟩ : ∃ a, (s.lens i).proj a = x := Submodule.mkQ_surjective _ x
  exact s.edge_proj _ _

theorem through (h : i ≤ j) (k' : j ≤ k) (x) :
    s.edge k' (s.edge h x) = s.edge (h.trans k') x := by
  obtain ⟨a,rfl⟩ : ∃ a, (s.lens i).proj a = x := Submodule.mkQ_surjective _ x
  rw [edge_proj,edge_proj,edge_proj]

def spool (x : ∀ i, Pebble E (s.lens i).Q) : Submodule E.R s.Track where
  carrier := {a | (∀ i, a i ∈ (x i).sub) ∧ ∀ i j (h : i ≤ j), s.edge h (a i) = a j}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ _ _ => map_zero _⟩
  add_mem' := by
    rintro a b ⟨ha,p⟩ ⟨hb,q⟩
    exact ⟨fun i => Submodule.add_mem _ (ha i) (hb i),
      fun i j h => by rw [Pi.add_apply,map_add,p,q]; rfl⟩
  smul_mem' := by
    rintro r a ⟨ha,p⟩
    exact ⟨fun i => Submodule.smul_mem _ r (ha i),
      fun i j h => by rw [Pi.smul_apply,map_smul,p]; rfl⟩

theorem spool_mono {x y : ∀ i, Pebble E (s.lens i).Q} (le : ∀ i, x i ≤ y i) :
    s.spool x ≤ s.spool y :=
  fun _ h => ⟨fun i => (sub_le.mpr (le i)) (h.1 i), h.2⟩

theorem spool_val_le (x : ∀ i, Pebble E (s.lens i).Q) (i) :
    (s.spool x).map (LinearMap.proj i) ≤ (x i).sub := by
  rintro _ ⟨a,h,rfl⟩; exact h.1 i

variable (cd : ∀ i j : I, ∃ k, k ≤ i ∧ k ≤ j) (x : ∀ i, Pebble E (s.lens i).Q)
    (onto : ∀ {i j} (h : i ≤ j), send (s.edge h) (x i) = x j)
    (inj : ∀ {k} (h : k ≤ i), Set.InjOn (s.edge h) (x k).sub)
include cd inj

theorem spool_inj :
    Set.InjOn (LinearMap.proj i : s.Track →ₗ[E.R] _) (s.spool x) := by
  rintro a ⟨ha,p⟩ b ⟨hb,q⟩ e
  funext j
  obtain ⟨k,h,l⟩ := cd i j
  have u : a k = b k := inj h (ha k) (hb k) (by rw [p,q]; exact e)
  rw [← p k j l, ← q k j l,u]

include onto

theorem spool_val : (s.spool x).map (LinearMap.proj i) = (x i).sub := by
  refine le_antisymm (spool_val_le ..) ?_
  intro a ha
  have exists_pre (k : I) (h : k ≤ i) : ∃ b ∈ (x k).sub, s.edge h b = a :=
    (sub_le.mpr (onto h).ge) ha
  choose b hb eq using exists_pre
  have maps {k j} (l : k ≤ j) (h : k ≤ i) : s.edge l (b k h) ∈ (x j).sub :=
    (sub_le.mpr (onto l).le) ⟨_, hb k h, rfl⟩
  have agree {k j} (l : k ≤ j) (h : j ≤ i) : s.edge l (b k (l.trans h)) = b j h :=
    inj h (maps ..) (hb ..) (by rw [through,eq,eq])
  choose d left right using cd i
  let y : s.Track := fun j => s.edge (right j) (b _ (left j))
  have all (j k) (h : k ≤ i) (l : k ≤ j) : y j = s.edge l (b _ h) := by
    obtain ⟨n,u,v⟩ := cd k (d j)
    unfold y
    rw [← agree u h, ← agree v (left j), through,through]
  refine ⟨y, ⟨fun j => maps _ _, ?_⟩, eq _ (left i)⟩
  intro j k l
  rw [all k _ (left j) ((right j).trans l)]
  exact through ..

theorem spool_pebble : ∃ p : Pebble E s.Track,
    p.sub = s.spool x ∧ ∀ j, send (LinearMap.proj j) p = x j := by
  let f : (s.spool x) →ₗ[E.R] (x i).sub := {
    toFun := fun a => ⟨a.val i, a.property.1 i⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  have bi : Function.Bijective f := by
    constructor
    · intro a b e
      exact Subtype.ext (s.spool_inj cd x inj a.property b.property (congrArg Subtype.val e))
    · intro p
      obtain ⟨a,h,r⟩ := (s.spool_val cd x onto inj).ge p.property
      exact ⟨⟨a,h⟩,Subtype.ext r⟩
  let p : Pebble E s.Track :=
    ⟨_, (x i).stone.of_bijective (E.equivar_linearMap f) bi,
      ne_top_of_le_ne_top (x i).finite (E.length_le_of_injective _ bi.1)⟩
  refine ⟨p,rfl,fun j => ext_sub (le_antisymm (spool_val_le ..) ?_)⟩
  obtain ⟨k,h,l⟩ := cd i j
  have ik {z} (t : z ≤ k) : Set.InjOn (s.edge t) (x z).sub :=
    fun _ ha _ hb e => inj (t.trans h) ha hb (by rw [← through s t h, e, through])
  intro b m
  obtain ⟨a,ha,rfl⟩ := (sub_le.mpr (onto l).ge) m
  obtain ⟨y,hy,rfl⟩ := (s.spool_val cd x onto ik).ge ha
  exact ⟨y,hy,(hy.2 k j l).symm⟩

end Spool
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
