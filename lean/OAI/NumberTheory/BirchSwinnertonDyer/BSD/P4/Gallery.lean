module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Data.Int.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- Tail projections and a splitting of each band, on some object. -/
structure Gallery (X : C) where
  tail (i : ℤ) : X ⟶ X
  /-- Band `[i,j)`. -/
  B (i j : ℤ) : C
  read (i j : ℤ) : X ⟶ B i j
  write (i j : ℤ) : B i j ⟶ X
  tail_tail (i j) : tail i ≫ tail j = tail (max i j)
  read_write (i j) : read i j ≫ write i j = tail i - tail (max i j)
  write_read (i j) : write i j ≫ read i j = 𝟙 _

namespace Gallery

attribute [reassoc] tail_tail read_write write_read

variable {X Y Z : C} (G : Gallery X) (H : Gallery Y)
  {i j k l : ℤ}

@[reassoc]
lemma tail_eq (i : ℤ) : G.tail i ≫ G.tail i = G.tail i := by
  rw [G.tail_tail,max_self]

instance (i j) : Mono (G.write i j) where
  right_cancellation {_} f g e := by
    simpa only [Category.assoc,G.write_read,Category.comp_id] using
      congrArg (· ≫ G.read i j) e

instance (i j) : Epi (G.read i j) where
  left_cancellation {_} f g e := by
    simpa only [G.write_read_assoc] using
      congrArg (G.write i j ≫ ·) e

@[reassoc]
lemma tail_read (i j) : G.tail i ≫ G.read i j = G.read i j := by
  rw [← cancel_mono (G.write i j),Category.assoc,G.read_write,
    Preadditive.comp_sub,G.tail_eq,G.tail_tail,max_eq_right (le_max_left ..)]

@[reassoc]
lemma write_tail (i j) : G.write i j ≫ G.tail i = G.write i j := by
  rw [← cancel_epi (G.read i j),G.read_write_assoc,G.read_write,
    Preadditive.sub_comp,G.tail_eq,G.tail_tail,max_eq_left (le_max_left ..)]

@[reassoc]
lemma tail_read_zero (i j) : G.tail j ≫ G.read i j = 0 := by
  rw [← cancel_mono (G.write i j),zero_comp, Category.assoc,G.read_write,
    Preadditive.comp_sub,G.tail_tail,G.tail_tail,max_eq_right (le_max_right ..),
    max_comm j i,sub_self]

@[reassoc]
lemma write_tail_zero (i j) : G.write i j ≫ G.tail j = 0 := by
  rw [← cancel_epi (G.read i j),comp_zero,G.read_write_assoc,
    Preadditive.sub_comp,G.tail_tail,G.tail_tail,max_eq_left (le_max_right ..),sub_self]

@[reassoc]
lemma read_write' (i j) : G.read i j ≫ G.write i j = G.tail i - G.tail i ≫ G.tail j := by
  rw [read_write,tail_tail]

/-- Sends one tail into another. -/
def Sends (f : X ⟶ Y) (i k : ℤ) : Prop :=
  G.tail i ≫ f ≫ H.tail k = G.tail i ≫ f

/-- Reads the indicated band map. Includes both tail conditions. -/
structure Reads (f : X ⟶ Y) {i j k l} (b : G.B i j ⟶ H.B k l) : Prop where
  lower : G.Sends H f i k
  upper : G.Sends H f j l
  band : G.write i j ≫ f ≫ H.read k l = b

attribute [reassoc] Reads.band

variable {G H} {K : Gallery Z} {f f' : X ⟶ Y} {g : Y ⟶ Z} {m n : ℤ}
  {b b' : G.B i j ⟶ H.B k l} {c : H.B k l ⟶ K.B m n}

namespace Sends

@[reassoc]
lemma eq (h : G.Sends H f i k) : G.tail i ≫ f ≫ H.tail k = G.tail i ≫ f := h

@[reassoc]
lemma post (h : G.Sends H f i k) {a : Z ⟶ X} (ha : a ≫ G.tail i = a) :
    a ≫ f ≫ H.tail k = a ≫ f := by
  rw [← ha,Category.assoc, h.eq,Category.assoc]

@[reassoc]
lemma write (h : G.Sends H f i k) (j : ℤ) :
    G.write i j ≫ f ≫ H.tail k = G.write i j ≫ f :=
  h.post (G.write_tail _ _)

@[reassoc]
lemma read_zero (h : G.Sends H f j l) (k : ℤ) :
    G.tail j ≫ f ≫ H.read k l = 0 := by
  rw [← Category.assoc,← h.eq,Category.assoc,Category.assoc,H.tail_read_zero,
    comp_zero,comp_zero]

lemma id : G.Sends G (𝟙 _) i i := by simp [Sends,tail_eq]

lemma comp (h : G.Sends H f i k) (t : H.Sends K g k m) : G.Sends K (f ≫ g) i m := by
  unfold Sends
  rw [Category.assoc,← Category.assoc, t.post (by rw [Category.assoc,h.eq]), Category.assoc]

lemma mono (h : G.Sends H f i k) (hi : i ≤ j) (hk : l ≤ k) : G.Sends H f j l := by
  have e : G.tail j ≫ G.tail i = G.tail j := by rw [tail_tail,max_eq_left hi]
  unfold Sends
  rw [← Category.assoc,← h.post e,Category.assoc,Category.assoc,tail_tail,max_eq_left hk]

lemma reads (lo : G.Sends H f i k) (hi : G.Sends H f j l) :
    G.Reads H f (G.write i j ≫ f ≫ H.read k l) :=
  ⟨lo,hi,rfl⟩

lemma zero : G.Sends H 0 i k := by simp [Sends]

lemma add (h : G.Sends H f i k) (t : G.Sends H f' i k) : G.Sends H (f+f') i k := by
  simp only [Sends,Preadditive.add_comp,Preadditive.comp_add,h.eq,t.eq]

lemma neg (h : G.Sends H f i k) : G.Sends H (-f) i k := by
  simp only [Sends,Preadditive.neg_comp,Preadditive.comp_neg,h.eq]

lemma smul {R : Type*} [Semiring R] [Linear R C] (h : G.Sends H f i k) (r : R) :
    G.Sends H (r • f) i k := by
  simp only [Sends,Linear.smul_comp,Linear.comp_smul,h.eq]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → (X ⟶ Y)}
    (h : ∀ a ∈ s, G.Sends H (f a) i k) : G.Sends H (∑ a ∈ s, f a) i k := by
  rw [Sends, Preadditive.sum_comp,Preadditive.comp_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl h

end Sends
namespace Reads

lemma unique (h : G.Reads H f b) (t : G.Reads H f b') : b = b' :=
  h.band.symm.trans t.band

@[reassoc]
lemma square (h : G.Reads H f b) :
    G.tail i ≫ f ≫ H.read k l = G.read i j ≫ b := by
  rw [← h.band,G.read_write'_assoc,Preadditive.sub_comp,Category.assoc,
    h.upper.read_zero,comp_zero,sub_zero]

@[reassoc]
lemma post (h : G.Reads H f b) {a : Z ⟶ X} (ha : a ≫ G.tail i = a) :
    a ≫ f ≫ H.read k l = a ≫ G.read i j ≫ b := by
  rw [← ha,Category.assoc, Category.assoc, h.square, G.tail_read_assoc]

lemma of_square (lo : G.Sends H f i k) (hi : G.Sends H f j l)
    (hb : G.tail i ≫ f ≫ H.read k l = G.read i j ≫ b) : G.Reads H f b where
  lower := lo
  upper := hi
  band := by
    rw [← G.write_tail i j,Category.assoc,hb,G.write_read_assoc]

lemma id : G.Reads G (𝟙 _) (𝟙 (G.B i j)) :=
  ⟨.id,.id,by rw [Category.id_comp,write_read]⟩

lemma comp (h : G.Reads H f b) (t : H.Reads K g c) :
    G.Reads K (f ≫ g) (b ≫ c) where
  lower := h.lower.comp t.lower
  upper := h.upper.comp t.upper
  band := by
    rw [Category.assoc, ← Category.assoc, t.post (by rw [Category.assoc,h.lower.write]),
      Category.assoc,h.band_assoc]

lemma inv [IsIso f] [IsIso b] (h : G.Reads H f b)
    (lo : H.Sends G (inv f) k i) (hi : H.Sends G (inv f) l j) :
    H.Reads G (inv f) (inv b) := by
  have h' := lo.reads hi
  have t := h.comp h'
  rw [IsIso.hom_inv_id] at t
  have e := t.unique .id
  exact ⟨lo,hi,by rw [← cancel_epi b,e,IsIso.hom_inv_id]⟩

lemma zero : G.Reads H 0 (0 : G.B i j ⟶ H.B k l) :=
  ⟨.zero,.zero,by simp⟩

lemma add (h : G.Reads H f b) (t : G.Reads H f' b') : G.Reads H (f+f') (b+b') :=
  ⟨h.lower.add t.lower,h.upper.add t.upper,by
    rw [Preadditive.add_comp,Preadditive.comp_add,h.band,t.band]⟩

lemma neg (h : G.Reads H f b) : G.Reads H (-f) (-b) :=
  ⟨h.lower.neg,h.upper.neg,by rw [Preadditive.neg_comp,Preadditive.comp_neg,h.band]⟩

lemma sub (h : G.Reads H f b) (t : G.Reads H f' b') : G.Reads H (f-f') (b-b') := by
  simpa only [sub_eq_add_neg] using h.add t.neg

lemma smul {R : Type*} [Semiring R] [Linear R C] (h : G.Reads H f b) (r : R) :
    G.Reads H (r • f) (r • b) :=
  ⟨h.lower.smul r,h.upper.smul r,by rw [Linear.smul_comp,Linear.comp_smul,h.band]⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → (X ⟶ Y)} {b : ι → (G.B i j ⟶ H.B k l)}
    (h : ∀ a ∈ s, G.Reads H (f a) (b a)) : G.Reads H (∑ a ∈ s, f a) (∑ a ∈ s, b a) :=
  ⟨.sum (fun a ha => (h a ha).lower),.sum (fun a ha => (h a ha).upper),by
    rw [Preadditive.sum_comp,Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun a ha => (h a ha).band⟩

lemma pow {x : End X} {y : End (G.B i j)}
    (h : G.Reads G x.asHom y.asHom) (n : ℕ) : G.Reads G (x^n).asHom (y^n).asHom := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact id
  | succ n ih => rw [pow_succ,pow_succ]; exact h.comp ih

end Reads

/-! ### Change of category -/

variable {D : Type*} [Category* D] [Preadditive D]

section

variable (F : C ⥤ D) [F.Additive]

/-- Push along an additive functor. -/
@[instance_reducible]
def map (G : Gallery X) (F : C ⥤ D) [F.Additive] : Gallery (F.obj X) where
  tail i := F.map (G.tail i)
  B i j := F.obj (G.B i j)
  read i j := F.map (G.read i j)
  write i j := F.map (G.write i j)
  tail_tail i j := by rw [← F.map_comp,G.tail_tail]
  read_write i j := by rw [← F.map_comp,G.read_write,F.map_sub]
  write_read i j := by rw [← F.map_comp,G.write_read,F.map_id]

lemma Sends.map (h : G.Sends H f i k) :
    (G.map F).Sends (H.map F) (F.map f) i k := by
  dsimp only [Sends,Gallery.map]
  rw [← F.map_comp,← F.map_comp,h.eq,F.map_comp]

lemma Reads.map (h : G.Reads H f b) :
    (G.map F).Reads (H.map F) (F.map f) (F.map b) where
  lower := h.lower.map F
  upper := h.upper.map F
  band := by
    dsimp only [Gallery.map]
    rw [← F.map_comp,← F.map_comp,h.band]

variable [F.Faithful]

lemma sends_map_iff :
    (G.map F).Sends (H.map F) (F.map f) i k ↔ G.Sends H f i k :=
  ⟨fun h => F.map_injective (by rw [F.map_comp,F.map_comp,F.map_comp]; exact h),
    fun h => h.map F⟩

lemma reads_map_iff :
    (G.map F).Reads (H.map F) (F.map f) (F.map b) ↔ G.Reads H f b := by
  refine ⟨fun h => ⟨(sends_map_iff F).mp h.lower, (sends_map_iff F).mp h.upper,
    F.map_injective ?_⟩,fun h => h.map F⟩
  rw [F.map_comp,F.map_comp]
  exact h.band

end

variable (G) {F F' : C ⥤ D} [F.Additive] [F'.Additive]

lemma sends_natTrans (η : F ⟶ F') (i : ℤ) :
    (G.map F).Sends (G.map F') (η.app X) i i := by
  dsimp only [Sends,map]
  rw [← η.naturality, ← Category.assoc, ← F.map_comp,G.tail_eq]

lemma reads_natTrans (η : F ⟶ F') (i j : ℤ) :
    (G.map F).Reads (G.map F') (η.app X) (η.app (G.B i j)) where
  lower := G.sends_natTrans _ _
  upper := G.sends_natTrans _ _
  band := by
    dsimp only [map]
    rw [← η.naturality, ← Category.assoc, ← F.map_comp,G.write_read,F.map_id,Category.id_comp]

end Gallery
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
