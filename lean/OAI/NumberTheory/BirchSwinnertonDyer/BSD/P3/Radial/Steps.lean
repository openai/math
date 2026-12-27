module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Cuts.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Kernels and elementary rewrite calculus
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory SharedCat FM Filter

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type} {L : C}
open CategoryTheory.Limits

/-- An operator preserves a subobject. -/
def Keeps (f : L ⟶ L) (A : Subobject L) : Prop :=
  ∀ ⦃u : El L⦄, u ∈ A → ap f u ∈ A

namespace Keeps

variable {A B : Subobject L} {f g : L ⟶ L}

lemma comp (h : Keeps f A) (k : Keeps g A) : Keeps (f ≫ g) A := by
  intro u hu
  rw [ap_comp]
  exact k (h hu)

lemma sup (h : Keeps f A) (k : Keeps f B) : Keeps f (A ⊔ B) := by
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := FM.mem_sup.mp hu
  rw [map_add]; exact FM.mem_sup.mpr ⟨_, h hx, _, k hy, rfl⟩

lemma bot (f : L ⟶ L) : Keeps f ⊥ := by
  intro u hu
  rw [(FM.mem_bot u).mp hu]
  simp

lemma finset_sup {α : Type*} {a : Finset α} {A : α → Subobject L}
    (h : ∀ i ∈ a, Keeps f (A i)) : Keeps f (a.sup A) := by
  classical
  induction a using Finset.induction with
  | empty => exact bot f
  | @insert i a _ ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih fun _ k => h _ (Finset.mem_insert_of_mem k))

lemma diff (h : Keeps f A) {u v : El L} (hu : u - v ∈ A) : ap f u - ap f v ∈ A := by
  rw [← map_sub]; exact h hu

end Keeps

namespace Cuts

variable (S : Cuts ι L) {s t : Zone ι} {u : El L}

def piece (s : Zone ι) : Subobject L := imageSubobject (S.P s)

@[simp] lemma mem_piece : u ∈ S.piece s ↔ ∀ᶠ x in S.supp u, x ∈ s := by
  rw [piece, FM.mem_imageSubobject]
  exact ⟨by rintro ⟨x,rfl⟩; exact S.cut .., fun h => ⟨_, S.zone.mp h⟩⟩

lemma mono_piece : Monotone S.piece := fun _ _ h =>
  FM.le_iff.mpr fun {_} hx => S.mem_piece.mpr ((S.mem_piece.mp hx).mono h)

lemma keeps_piece (s t : Zone ι) : Keeps (S.P s) (S.piece t) :=
  fun _ hu => S.mem_piece.mpr (S.ev_cut _ (S.mem_piece.mp hu))

lemma piece_inf (s t : Zone ι) : S.piece (s ⊓ t) = S.piece s ⊓ S.piece t := by
  rw [FM.ext_iff]; simp [eventually_and]

lemma piece_sup (s t : Zone ι) : S.piece (s ⊔ t) = S.piece s ⊔ S.piece t := by
  refine le_antisymm (FM.le_iff.mpr ?_)
    (sup_le (S.mono_piece le_sup_left) (S.mono_piece le_sup_right))
  intro u hu
  refine FM.mem_sup.mpr ⟨_, S.mem_piece.mpr (S.cut s u), _, S.mem_piece.mpr ?_, S.split _ _⟩
  rw [S.cut_iff]
  exact (S.mem_piece.mp hu).mono fun _ hx => (Zone.mem_sup.mp hx).resolve_left

lemma piece_top : S.piece ⊤ = ⊤ := by rw [FM.ext_iff]; simp
lemma piece_bot : S.piece ⊥ = ⊥ := by rw [FM.ext_iff]; simp

end Cuts

namespace Steps

variable [Fintype ι] (R : Steps ι L) {e f g : Edge ι} {I J : Band} {u v : El L}

/-- Kernel at thickness given by the band width. -/
def K (e : Edge ι) (I : Band) : Subobject L := kernelSubobject (R.W e I)

lemma mem_K : u ∈ R.K e I ↔ ap (R.W e I) u = 0 := FM.mem_kernelSubobject ..

lemma eq_iff : ap (R.W e I) u = ap (R.W e I) v ↔ u - v ∈ R.K e I := by
  rw [R.mem_K, map_sub, sub_eq_zero]

lemma output (e I u) : ∀ᶠ x in R.supp (ap (R.W e I) u), x e.i ∈ I := by
  apply (R.band_iff (f := ax e.i)).mpr
  rw [← ap_comp, R.proj]

lemma fixes (h : ∀ᶠ x in R.supp u, x e.i ∈ I) : ap (R.W e I) u = u := by
  rw [← (R.band_iff (f := ax e.i)).mp h, ← ap_comp, R.incl]

lemma eq_zero_of_mem (h : u ∈ R.K e I) (k : ∀ᶠ x in R.supp u, x e.i ∈ I) : u = 0 := by
  rw [← R.fixes k, R.mem_K.mp h]

lemma eq_of_mem (h : u - v ∈ R.K e I) (k : ∀ᶠ x in R.supp u, x e.i ∈ I)
    (k' : ∀ᶠ x in R.supp v, x e.i ∈ I) : u = v :=
  sub_eq_zero.mp (R.eq_zero_of_mem h (R.ev_sub k k'))

lemma unique_rep (h : v - u ∈ R.K e I) (k : ∀ᶠ x in R.supp v, x e.i ∈ I) :
    ap (R.W e I) u = v := by
  rw [← R.eq_iff.mpr h, R.fixes k]

lemma idempotent (e I u) : ap (R.W e I) (ap (R.W e I) u) = ap (R.W e I) u :=
  R.fixes (R.output ..)

lemma sub_mem (e I u) : ap (R.W e I) u - u ∈ R.K e I := R.eq_iff.mp (R.idempotent ..)

lemma sub_mem' (e I u) : u - ap (R.W e I) u ∈ R.K e I := R.eq_iff.mp (R.idempotent ..).symm

lemma K_shrink (h : f = e ∨ f = e.rev) (k : J.width ≤ I.width) :
    R.K e I ≤ R.K f J := by
  rw [FM.le_iff]; intro u hu
  rw [R.mem_K, ← R.shrink _ _ _ _ h k, ap_comp, R.mem_K.mp hu, map_zero]

lemma K_le (k : J.width ≤ I.width) : R.K e I ≤ R.K e J := R.K_shrink (.inl rfl) k

lemma K_eq (k : I.width = J.width) : R.K e I = R.K e J :=
  le_antisymm (R.K_le k.ge) (R.K_le k.le)

@[simp] lemma K_rev (e : Edge ι) (I) : R.K e.rev I = R.K e I :=
  le_antisymm (R.K_shrink (.inr rfl) le_rfl) (R.K_shrink (.inr rfl) le_rfl)

lemma K_triangle {H : Band} (hi : f.i = e.i) (hj : g.i = e.j) (hk : f.j = g.j)
    (hw : I.width + J.width ≤ H.width) :
    R.K e H ≤ R.K f I ⊔ R.K g J := by
  rw [FM.le_iff]; intro u hu
  refine FM.mem_sup.mpr ⟨_, R.sub_mem' _ _ u, _, R.mem_K.mpr ?_, sub_add_cancel ..⟩
  rw [← ap_comp, ← R.triangle _ _ _ _ _ _ hi hj hk hw, ap_comp, R.mem_K.mp hu, map_zero]

lemma level_spec {k : ι} (h : e.Away k) : R.Level (R.W e I) (ax k) :=
  Cuts.level_iff.mpr (R.spec _ _ _ h)

lemma raises_total (e I) : R.Raises (R.W e I) total := Cuts.raises_iff.mpr (R.tri _ _)

lemma keeps (h : f.Away e.i) : Keeps (R.W e I) (R.K f J) := by
  intro u hu
  rw [R.mem_K, ← ap_comp, ← R.leaf _ _ _ _ h, ap_comp, R.mem_K.mp hu, map_zero]

lemma remove {A : Subobject L} (h : Keeps (R.W e I) A) :
    u ∈ R.K e I ⊔ A ↔ ap (R.W e I) u ∈ A := by
  constructor
  · intro hu
    obtain ⟨x,hx,y,hy,rfl⟩ := FM.mem_sup.mp hu
    rw [map_add, R.mem_K.mp hx, zero_add]; exact h hy
  · intro hu; exact FM.mem_sup.mpr ⟨_, R.sub_mem' _ _ u, _, hu, sub_add_cancel ..⟩

lemma remove_leaf {A : Subobject L} (h : Keeps (R.W e I) A)
    (hu : u ∈ R.K e I ⊔ A) (hi : ∀ᶠ x in R.supp u, x e.i ∈ I) : u ∈ A := by
  rw [← R.fixes hi]; exact (R.remove h).mp hu

lemma comm_ap (hi : f.Away e.i) (hj : e.Away f.i) (I J u) :
    ap (R.W e I) (ap (R.W f J) u) = ap (R.W f J) (ap (R.W e I) u) := by
  apply R.unique_rep
  · rw [← map_sub]; exact R.keeps hj (R.sub_mem ..)
  · exact (R.level_spec hi _).band (R.output ..)

lemma keeps_high {f : Form ι} (h : R.Level (R.W e I) f) (a) :
    Keeps (R.P (high f a)) (R.K e I) := by
  intro u hu; rw [R.mem_K, h, R.mem_K.mp hu, map_zero]

lemma keeps_low {f : Form ι} (h : R.Level (R.W e I) f) (a) :
    Keeps (R.P (high f a)ᶜ) (R.K e I) := by
  intro u hu; rw [R.mem_K, (h u).low_comm, R.mem_K.mp hu, map_zero]

lemma keeps_band {f : Form ι} (h : R.Level (R.W e I) f) (J : Band) :
    Keeps (R.P (J.cut f)) (R.K e I) := by
  intro u hu; rw [R.mem_K, (h u).band_comm, R.mem_K.mp hu, map_zero]

variable {R}

lemma Graded.level_total (h : R.Graded) (e I) : R.Level (R.W e I) total :=
  Cuts.level_iff.mpr (h e I)

lemma Graded.bdd (h : R.Graded) (e I) (hu : R.Bdd u) : R.Bdd (ap (R.W e I) u) := by
  rw [Cuts.bdd_iff]
  apply Tight.omitted e.j ((h.level_total _ _ u).tight (hu.tight _))
  intro i hi
  by_cases hi' : i = e.i
  · rw [hi']; exact Tight.band (R.output ..)
  · exact (R.level_spec ⟨hi', hi⟩ u).tight (hu.tight _)

end Steps

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
