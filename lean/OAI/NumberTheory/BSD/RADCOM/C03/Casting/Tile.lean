module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Piece

/-!
# Tiles

A homogeneous (one-register) row of bounded points, allowing zero
slots. Needed for tensoring arrays organized by grades. Here inclusions
of blocks are handled using the pieces toolkit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {F : Frame} [Copies F] {A B C : F}

abbrev tray (ι : Type) [Fintype ι] (h : Nonempty ι) : Slots := ⟨ι⟩

@[ext]
structure Tile (W : Web F) [Lat W] (A : F) (ι : Type) [Fintype ι] where
  row (h : Nonempty ι) : Row W A (tray ι h)
  cap (h) : Capped (row h)

namespace Tile

variable {W : Web F} [Lat W]
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

instance [IsEmpty ι] : Subsingleton (Tile W A ι) :=
  ⟨fun _ _ => Tile.ext (funext fun h => isEmptyElim h.some)⟩

lemma ext_row (h : Nonempty ι) {x y : Tile W A ι} (e : x.row h = y.row h) : x = y :=
  Tile.ext (funext fun _ => e)

instance : Lattice (Tile W A ι) where
  le x y := ∀ h, x.row h ≤ y.row h
  le_refl _ _ := le_rfl
  le_trans _ _ _ a b h := (a h).trans (b h)
  le_antisymm _ _ a b := Tile.ext (funext fun h => (a h).antisymm (b h))
  inf x y := ⟨_, fun h => (x.cap h).inf (y.cap h)⟩
  sup x y := ⟨_, fun h => (x.cap h).sup (y.cap h)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  le_inf _ _ _ a b h := le_inf (a h) (b h)
  sup_le _ _ _ a b h := sup_le (a h) (b h)

instance : Zero (Tile W A ι) := ⟨⟨fun _ => 0, fun _ => capped_zero⟩⟩

@[simp] lemma row_zero (h) : (0 : Tile W A ι).row h = 0 := rfl
@[simp] lemma row_inf (x y : Tile W A ι) (h) :
    (x ⊓ y).row h = x.row h ⊓ y.row h := rfl
@[simp] lemma row_sup (x y : Tile W A ι) (h) :
    (x ⊔ y).row h = x.row h ⊔ y.row h := rfl

lemma le_def (x y : Tile W A ι) : x ≤ y ↔ ∀ h, x.row h ≤ y.row h := Iff.rfl

def flat (r : ℝ) : Tile W A ι := ⟨fun _ => anchor r, fun _ => ⟨_,_,le_rfl,le_rfl⟩⟩

@[simp] lemma row_flat (r : ℝ) (h) : (flat r : Tile W A ι).row h = anchor r := rfl

@[simp] lemma flat_zero : (flat 0 : Tile W A ι) = 0 := by ext; simp

def slide (x : Tile W A ι) (r : ℝ) : Tile W A ι :=
  ⟨_, fun h => (x.cap h).shift r⟩

@[simp] lemma row_slide (x : Tile W A ι) (r : ℝ) (h) :
    (x.slide r).row h = shift (x.row h) r := rfl

lemma bounded (x : Tile W A ι) : ∃ a b : ℝ, flat a ≤ x ∧ x ≤ flat b := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0,0,(Subsingleton.elim ..).le,(Subsingleton.elim ..).le⟩
  | inr h =>
    obtain ⟨a,b,l,u⟩ := x.cap h
    exact ⟨a,b,fun _ => l,fun _ => u⟩

def act (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ B)) (x : Tile W A ι) : Tile W B κ :=
  ⟨_, fun h =>
    (x.cap (h.map σ.symm)).gact (Row.deco (J := tray _ h) σ g)⟩

@[simp] lemma row_act (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ B)) (x : Tile W A ι) (h) :
    (act σ g x).row h =
      Row.deco (J := tray _ h) σ g ▷ᵍ x.row (h.map σ.symm) := rfl

@[simp] lemma act_zero (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ B)) :
    act σ g (0 : Tile W A ι) = 0 := by ext; simp

lemma act_seq (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ B)) (e : κ ≃ τ) (f : κ → (B ⟶ᵍ C))
    (x : Tile W A ι) :
    act e f (act σ g x) = act (σ.trans e) (fun i => g i ≫ᵍ f (σ i)) x := by
  ext
  rw [row_act, row_act, row_act, ← Web.act_seq, Row.deco_seq]

def perm (σ : ι ≃ κ) (x : Tile W A ι) : Tile W A κ :=
  act σ (fun _ => F.id A) x

lemma row_perm (σ : ι ≃ κ) (x : Tile W A ι) (h) :
    (perm σ x).row h =
      F.rowsPerm A _ _ σ ▷ᵍ x.row (h.map σ.symm) := by rw [perm, row_act, Row.deco_id]

lemma perm_refl (x : Tile W A ι) : perm (.refl _) x = x := by
  ext; rw [perm, row_act, Row.deco_refl, Web.act_id]

variable (z : A ▣ B ⟶ᵍ C)

def tensor (x : Tile W A ι) (y : Tile W B κ) : Tile W C (ι × κ) :=
  ⟨fun h => Row.tensor z (x.row (h.map Prod.fst)) (y.row (h.map Prod.snd)),
    fun _ => ((x.cap _).gten (y.cap _)).gact _⟩

lemma row_tensor (x : Tile W A ι) (y : Tile W B κ) (h) :
    (tensor z x y).row h =
      Row.tensor z (x.row (h.map Prod.fst)) (y.row (h.map Prod.snd)) := rfl

@[simp] lemma tensor_zero :
    tensor z (0 : Tile W A ι) (0 : Tile W B κ) = 0 := by
  ext; simp [row_tensor, Row.tensor]

lemma tensor_flat (s t : ℝ) :
    tensor z (flat s : Tile W A ι) (flat t : Tile W B κ) = flat (s+t) := by
  ext; simp [row_tensor, Row.tensor]

lemma tensor_mono {x x' : Tile W A ι} {y y' : Tile W B κ} (hx : x ≤ x') (hy : y ≤ y') :
    tensor z x y ≤ tensor z x' y' := fun _ => Row.mono z (hx _) (hy _)

lemma tensor_slide (x : Tile W A ι) (y : Tile W B κ) (s : ℝ) :
    tensor z x (y.slide s) = (tensor z x y).slide s := by
  ext; simp [row_tensor, Row.tensor, ten_shift, Lat.act_shift]

lemma tensor_act (e : ι ≃ τ) (g : ι → (A ⟶ᵍ A)) (x : Tile W A ι)
    (f : κ ≃ υ) (h : κ → (B ⟶ᵍ B)) (y : Tile W B κ) :
    tensor z (act e g x) (act f h y) =
      act (e.prodCongr f) (fun p => Wire.parallel z (g p.1) (h p.2)) (tensor z x y) := by
  ext
  rw [row_tensor, row_act, row_act, row_act, row_tensor]
  exact Row.tensor_deco ..

lemma tensor_swap (z' : B ▣ A ⟶ᵍ C) (x : Tile W A ι) (y : Tile W B κ) :
    act (Equiv.prodComm ..) (fun _ => z⁻¹ᵍ ≫ᵍ F.swap _ _ ≫ᵍ z') (tensor z x y) =
      tensor z' y x := by
  ext h
  rw [row_act, row_tensor, row_tensor]
  exact Row.tensor_swap z z' (x.row (h.map Prod.snd)) (y.row (h.map Prod.fst))

lemma tensor_assoc {D E T : F} (p : A ▣ B ⟶ᵍ D) (q : D ▣ C ⟶ᵍ T)
    (r : B ▣ C ⟶ᵍ E) (s : A ▣ E ⟶ᵍ T)
    (h : p ⊠ᵍ F.id C ≫ᵍ q = F.assoc A B C ≫ᵍ F.id A ⊠ᵍ r ≫ᵍ s)
    (x : Tile W A ι) (y : Tile W B κ) (t : Tile W C τ) :
    perm (Equiv.prodAssoc ..) (tensor q (tensor p x y) t) =
      tensor s x (tensor r y t) := by
  ext k
  rw [row_perm]
  simp only [row_tensor]
  exact Row.tensor_assoc p q r s h (x.row (k.map Prod.fst))
    (y.row ((k.map Prod.snd).map Prod.fst)) (t.row ((k.map Prod.snd).map Prod.snd))

/-! ## Tile piece calculus -/

variable [Blocks W]

def Part (e : ι → κ) (x : Tile W A ι) (y : Tile W A κ) : Prop :=
  ∀ h, Row.Piece e (x.row h) (y.row (h.map e))

variable {e : ι → κ} {x : Tile W A ι} {y : Tile W A κ}

lemma Part.inj (p : Part e x y) : Function.Injective e :=
  fun i _ w => (p ⟨i⟩).inj w

lemma Part.slide_by (p : Part e x y) (s : ℝ) :
    Part e (x.slide s) (y.slide s) := fun h => (p h).shift_by _

variable [Polished W]

lemma Part.trans (p : Part e x y) {f : κ → τ} {t}
    (q : Part f y t) : Part (fun i => f (e i)) x t :=
  fun h => (p h).trans (q _) (t.cap _)

lemma part_refl (x : Tile W A ι) : Part id x x :=
  fun _ => Row.piece_refl _ (x.cap _)

lemma part_flat (i : ι → κ) (hi : Function.Injective i) (r : ℝ) :
    Part i (flat r : Tile W A ι) (flat r) :=
  fun _ => Row.piece_anchor _ hi _

lemma part_zero (i : ι → κ) (hi : Function.Injective i) :
    Part i (0 : Tile W A ι) 0 := by simpa using (part_flat (W := W) (A := A) i hi 0)

lemma part_perm (σ : ι ≃ κ) (x : Tile W A ι) : Part σ x (perm σ x) := by
  intro h
  rw [row_perm]
  exact Row.piece_perm _ _ (x.cap h)

lemma Part.act (p : Part e x y)
    (σ : ι ≃ τ) (f : κ ≃ υ) (g : ι → (A ⟶ᵍ A)) (h : κ → (A ⟶ᵍ A))
    (d : τ → υ)
    (ht : ∀ i, f (e i) = d (σ i)) (hg : ∀ i, h (e i) = g i) :
    Part d (act σ g x) (act f h y) := by
  have hd : Function.Injective d := by
    intro i j k
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [← ht, ← ht] at k
    exact congrArg σ (p.inj (f.injective k))
  intro ht'
  exact (p (ht'.map σ.symm)).act (K := tray _ ht') (L := tray _ (ht'.map d))
    (y.cap _) σ f g h d hd ht hg

lemma Part.tensor (p : Part e x y) {f : τ → υ}
    {x' : Tile W B τ} {y'} (q : Part f x' y') :
    Part (Prod.map e f) (tensor z x x') (tensor z y y') := by
  have a : Part (Prod.map e id) (Tile.tensor z x x') (Tile.tensor z y x') :=
    fun h => (p (h.map Prod.fst)).tensor_right z (x'.row (h.map Prod.snd))
  have b : Part (Prod.map id f) (Tile.tensor z y x') (Tile.tensor z y y') :=
    fun h => (q (h.map Prod.snd)).tensor_left z (y.row (h.map Prod.fst))
  exact a.trans b

lemma part_unit_right (u : F.unit ⟶ᵍ B) (p : A ▣ B ⟶ᵍ A)
    (h : F.id A ⊠ᵍ u ≫ᵍ p = F.unitor A) (x : Tile W A ι) (j : κ) :
    Part (fun i => (i,j)) x (tensor p x 0) := by
  intro k
  rw [row_tensor, row_zero, Row.tensor_unit_right u p h]
  exact Row.piece_lay (J := (tray _ k).prod (tray κ ⟨j⟩))
    (Equiv.prodComm ..) _ (fun _ => x.cap k) j

lemma part_unit_left (u : F.unit ⟶ᵍ B) (p : B ▣ A ⟶ᵍ A)
    (h : u ⊠ᵍ F.id A ≫ᵍ p = F.swap _ _ ≫ᵍ F.unitor A) (x : Tile W A ι) (j : κ) :
    Part (fun i => (j,i)) x (tensor p 0 x) := by
  intro k
  rw [row_tensor, row_zero, Row.tensor_unit_left u p h]
  exact Row.piece_lay (J := (tray κ ⟨j⟩).prod (tray _ k))
    (.refl _) _ (fun _ => x.cap k) j

lemma test {y t : Tile W A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : Tile W A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x' t ∧ x ≤ x') :
    y ≤ t := by
  refine fun _ => Row.test (y.cap _) (t.cap _) ?_
  intro j
  obtain ⟨ι,_,e,x,x',⟨i,w⟩,p,q,le⟩ := h j
  exact ⟨tray ι ⟨i⟩,e,_,_,⟨i,w⟩,p ⟨i⟩,q ⟨i⟩,le ⟨i⟩⟩

lemma test_eq {y t : Tile W A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x : Tile W A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x t) :
    y = t := by
  ext
  refine Row.test_eq (y.cap _) (t.cap _) ?_
  intro j
  obtain ⟨ι,_,e,x,⟨i,w⟩,p,q⟩ := h j
  exact ⟨tray ι ⟨i⟩,e,_,⟨i,w⟩,p ⟨i⟩,q ⟨i⟩⟩

variable {P : Type*} {I : P → Type} [∀ p, Fintype (I p)]
  {d : ∀ p, I p → κ}

lemma exists_pack (hd : Divides d) (x : ∀ p, Tile W A (I p)) :
    ∃ y, ∀ p, Part (d p) (x p) y := by
  have ne (p : hd.live) : Nonempty (I p) := (hd.mem_live _).mp p.2
  have h : Divides (fun p : hd.live => d p) :=
    hd.restrict _ (fun p => (hd.mem_live p).mpr)
  cases isEmpty_or_nonempty κ with
  | inl h =>
    exact ⟨0, fun p hi => isEmptyElim (d p hi.some)⟩
  | inr k =>
    obtain ⟨y,hy,r⟩ := Row.exists_pack (J := tray _ k) (T := fun p => tray _ (ne p)) h
      (fun p => (x p).row (ne p)) (fun p => (x p).cap (ne p))
    exact ⟨⟨fun _ => y, fun _ => hy⟩, fun p hi => r ⟨p,(hd.mem_live p).mpr hi⟩⟩

def pack (hd : Divides d) (x : ∀ p, Tile W A (I p)) : Tile W A κ :=
  (exists_pack hd x).choose

lemma part_pack (hd : Divides d) (x : ∀ p, Tile W A (I p)) (p) :
    Part (d p) (x p) (pack hd x) := (exists_pack hd x).choose_spec p

lemma zero_of_parts {y : Tile W A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ),
      j ∈ Set.range e ∧ Part e 0 y) :
    y = 0 := by
  apply test_eq
  intro j
  obtain ⟨ι,_,e,hj,p⟩ := h j
  exact ⟨ι,_,e,0,hj,p,part_zero e p.inj⟩

end Tile
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
