module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Gate
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Wire

/-!
# Raw rows

A row has slots I of copies of a given register. We lay out equal-width
blocks of slots, tensor rows via a product-slot layout, and also use
decorated relabelings. Functoriality by the semantics on frame labels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

variable {F : Frame} [Copies F] {A B C : F} {I J K L : Slots}

abbrev Row (W : Web F) (A : F) (I : Slots) := W (F.copy I ▣ A)

namespace Row

variable {W : Web F}

def layGate (A : F) (e : K × I ≃ J) :
    F.copy K ▣ F.copy I ▣ A ⟶ᵍ F.copy J ▣ A :=
  F.rowsFuse A K I ≫ᵍ F.rowsPerm A (K.prod I) J e

@[simp] lemma eval_layGate (e : K × I ≃ J) (ω k i a) :
    F.eval (layGate A e) ω (F.pack (F.write K ω k, F.pack (F.write I ω i, a))) =
      F.pack (F.write J ω (e (k,i)), a) := by
  rw [layGate, F.eval_seq, eval_rowsFuse, eval_rowsPerm]

def lay [BlockData W] (e : K × I ≃ J) (x : K → Row W A I) : Row W A J :=
  layGate A e ▷ᵍ stack K x

section
variable [Lat W] [Blocks W] (e : K × I ≃ J)

lemma lay_le (x y : K → Row W A I) : lay e x ≤ lay e y ↔ ∀ k, x k ≤ y k := by
  rw [lay, lay, le_act_iff, stack_le_iff]

lemma lay_mono {x y : K → Row W A I} (h : ∀ k, x k ≤ y k) : lay e x ≤ lay e y :=
  (lay_le e x y).mpr h

@[simp] lemma lay_anchor (r : ℝ) :
    lay e (fun _ => (anchor r : Row W A I)) = anchor r := by simp [lay]

lemma lay_sup (x y : K → Row W A I) :
    lay e (fun k => x k ⊔ y k) = lay e x ⊔ lay e y := by
  simp only [lay, Blocks.stack_sup, Lat.act_sup]

lemma lay_inf (x y : K → Row W A I) :
    lay e (fun k => x k ⊓ y k) = lay e x ⊓ lay e y := by
  simp only [lay, Blocks.stack_inf, Lat.act_inf]

lemma lay_shift (x : K → Row W A I) (s : ℝ) :
    lay e (fun k => shift (x k) s) = shift (lay e x) s := by
  simp only [lay, Blocks.stack_shift, Lat.act_shift]

lemma inCap_lay (x : K → Row W A I) (a b : ℝ) :
    InCap a b (lay e x) ↔ ∀ k, InCap a b (x k) := by
  rw [InCap, ← lay_anchor (A := A) e, ← lay_anchor (A := A) e b, lay_le, lay_le]
  exact forall_and.symm

def layPane {d} (x : K → SlotPane W A d I) : SlotPane W A d J :=
  (bandCell W A d).perm (K.prod I) J e ((bandCell W A d).stack K I x)

@[simp] lemma val_layPane {d} (x : K → SlotPane W A d I) :
    (layPane e x).val = lay e (fun k => (x k).val) := by
  rw [lay, layGate, Web.act_seq]
  rfl

lemma mem_layPane {d} (m : Glass W A d) (x) (v : J → m.V) :
    v ∈ m.read (layPane e x) ↔ ∀ k, (fun i => v (e (k,i))) ∈ m.read (x k) := by
  rw [layPane, m.mem_perm, m.mem_stripe]

end

/-- Decorated relabeling. -/
def deco (e : I ≃ J) (g : I → (A ⟶ᵍ B)) :
    F.copy I ▣ A ⟶ᵍ F.copy J ▣ B :=
  F.ctrl I g ≫ᵍ F.rowsPerm B I J e

@[simp] lemma eval_deco (e : I ≃ J) (g : I → (A ⟶ᵍ B)) (ω i a) :
    F.eval (deco e g) ω (F.pack (F.write I ω i, a)) =
      F.pack (F.write J ω (e i), F.eval (g i) ω a) := by simp [deco]

lemma deco_id (e : I ≃ J) :
    deco e (fun _ => F.id A) = F.rowsPerm A I J e := by rw [deco, ctrl_id, F.id_seq]

lemma deco_seq (e : I ≃ J) (g : I → (A ⟶ᵍ B)) (f : J ≃ K) (h : J → (B ⟶ᵍ C)) :
    deco e g ≫ᵍ deco f h = deco (e.trans f) (fun i => g i ≫ᵍ h (e i)) :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

lemma deco_refl (I : Slots) (A : F) :
    deco (I := I) (J := I) (.refl _) (fun _ => F.id A) = F.id _ :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

lemma stack_constant_ctrl [Lat W] [Blocks W] (K : Slots) (g : A ⟶ᵍ B) (x : K → W A) :
    stack K (fun k => g ▷ᵍ x k) = (F.id _ ⊠ᵍ g) ▷ᵍ stack K x := by
  rw [← Blocks.ctrl_stack K (fun _ => g)]
  congr 1
  exact F.faithful (by simp [Frame.forall_pack, forall_write])

variable (z : A ▣ B ⟶ᵍ C)

def zip (I J : Slots) :
    (F.copy I ▣ A) ▣ (F.copy J ▣ B) ⟶ᵍ F.copy (I.prod J) ▣ C :=
  F.shuffle _ _ _ _ ≫ᵍ F.fuse I J ⊠ᵍ z

def tensor (x : Row W A I) (y : Row W B J) : Row W C (I.prod J) :=
  zip z I J ▷ᵍ (x ⊗ᵍ y)

@[simp] lemma eval_zip (I J : Slots) (ω i j a b) :
    F.eval (zip z I J) ω (F.pack (F.pack (F.write I ω i, a), F.pack (F.write J ω j, b))) =
      F.pack (F.write (I.prod J) ω (i,j), F.eval z ω (F.pack (a,b))) := by simp [zip]

lemma mono [Lat W] {x x' : Row W A I} {y y' : Row W B J}
    (hx : x ≤ x') (hy : y ≤ y') : tensor z x y ≤ tensor z x' y' :=
  act_mono W _ (ten_mono hx hy)

lemma tensor_deco (e : I ≃ K) (g : I → (A ⟶ᵍ A)) (x : Row W A I)
    (f : J ≃ L) (h : J → (B ⟶ᵍ B)) (y : Row W B J) :
    tensor z (deco e g ▷ᵍ x) (deco f h ▷ᵍ y) =
      deco (I := I.prod J) (J := K.prod L) (e.prodCongr f)
        (fun p => Wire.parallel z (g p.1) (h p.2)) ▷ᵍ tensor z x y := by
  rw [tensor, tensor, ← Web.act_par, ← Web.act_seq, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write, Wire.parallel]
  intro ω i a j b
  rw [eval_deco]
  simp

lemma tensor_swap (z' : B ▣ A ⟶ᵍ C) (x : Row W A I) (y : Row W B J) :
    deco (I := I.prod J) (J := J.prod I) (Equiv.prodComm ..)
        (fun _ => z⁻¹ᵍ ≫ᵍ F.swap _ _ ≫ᵍ z') ▷ᵍ tensor z x y = tensor z' y x := by
  rw [tensor, tensor, ← W.act_swap x y, ← Web.act_seq, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω i a j b
  rw [eval_deco]
  simp

def append (e : K × I ≃ L) (J : Slots) :
    K × (I.prod J) ≃ (L.prod J) :=
  (Equiv.prodAssoc ..).symm.trans (e.prodCongr (.refl _))

lemma tensor_lay [Lat W] [Blocks W] (e : K × I ≃ L)
    (x : K → Row W A I) (y : Row W B J) :
    tensor z (lay e x) y = lay (append e J) (fun k => tensor z (x k) y) := by
  simp only [tensor, lay]
  rw [stack_constant_ctrl, ← Blocks.stack_ten]
  have h := (W.act_par (layGate A e) (F.id _) (stack K x) y)
  rw [Web.act_id] at h
  simp only [← h, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω k i a j b
  rw [eval_layGate]
  rfl

def prepend (I : Slots) (e : K × J ≃ L) :
    K × (I.prod J) ≃ (I.prod L) :=
  ((Equiv.prodAssoc ..).symm.trans ((Equiv.prodComm ..).prodCongr (.refl _))).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr e))

lemma tensor_lay_right [Lat W] [Blocks W] (x : Row W A I)
    (e : K × J ≃ L) (y : K → Row W B J) :
    tensor z x (lay e y) = lay (prepend I e) (fun k => tensor z x (y k)) := by
  simp only [tensor, lay]
  simp only [← fun k => W.act_swap (y k) x, ← Web.act_seq]
  rw [stack_constant_ctrl, ← Blocks.stack_ten, ← W.act_swap _ x]
  have h := (W.act_par (layGate B e) (F.id _) (stack K y) x)
  rw [Web.act_id] at h
  simp only [← h, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω k j b i a
  rw [eval_layGate]
  rfl

lemma tensor_assoc {D E T : F} (p : A ▣ B ⟶ᵍ D) (q : D ▣ C ⟶ᵍ T)
    (r : B ▣ C ⟶ᵍ E) (s : A ▣ E ⟶ᵍ T)
    (h : p ⊠ᵍ F.id C ≫ᵍ q = F.assoc A B C ≫ᵍ F.id A ⊠ᵍ r ≫ᵍ s)
    (x : Row W A I) (y : Row W B J) (t : Row W C K) :
    F.rowsPerm T ((I.prod J).prod K) (I.prod (J.prod K)) (Equiv.prodAssoc ..) ▷ᵍ
      tensor q (tensor p x y) t = tensor s x (tensor r y t) := by
  have hp := W.act_par (zip p I J) (F.id _) (x ⊗ᵍ y) t
  have hr := W.act_par (F.id _) (zip r J K) x (y ⊗ᵍ t)
  rw [Web.act_id] at hp hr
  simp only [tensor, ← hp, ← hr, ← W.act_assoc x y t, ← Web.act_seq]
  congr 1
  apply F.faithful
  intro ω
  simp only [Frame.forall_pack, forall_write]
  intro i a j b k c
  have hh := congrArg (fun g => F.eval g ω (F.pack (F.pack (a,b),c))) h
  simp at hh
  simp
  rw [eval_zip, eval_zip, eval_rowsPerm, hh]
  rfl

/-- Extend by a raw point (no slots), and gate-identify. -/
def sideGate (I : Slots) : (F.copy I ▣ A) ▣ B ⟶ᵍ F.copy I ▣ C :=
  F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ z

@[simp] lemma eval_sideGate (I : Slots) (ω i a b) :
    F.eval (sideGate z I) ω (F.pack (F.pack (F.write I ω i, a), b)) =
      F.pack (F.write I ω i, F.eval z ω (F.pack (a,b))) := by simp [sideGate]

def side (x : Row W A I) (y : W B) : Row W C I :=
  sideGate z I ▷ᵍ (x ⊗ᵍ y)

lemma tensor_stack [Lat W] [Blocks W] (x : Row W A I) (y : J → W B) :
    tensor z x (stack J y) =
      lay (J := I.prod J) (Equiv.prodComm J I) (fun j => side z x (y j)) := by
  simp only [tensor, lay, side]
  simp only [← fun j => W.act_swap (y j) x, ← Web.act_seq]
  rw [stack_constant_ctrl, ← Blocks.stack_ten, ← W.act_swap (stack J y) x]
  simp only [← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]

lemma tensor_zero_right [Lat W] [Blocks W] (x : Row W A I) (J : Slots) :
    tensor z x (0 : Row W B J) =
      lay (J := I.prod J) (Equiv.prodComm J I) (fun _ => side z x 0) := by
  simpa using tensor_stack z x (fun _ : J => 0)

lemma side_unit (u : F.unit ⟶ᵍ B) (p : A ▣ B ⟶ᵍ A)
    (h : F.id A ⊠ᵍ u ≫ᵍ p = F.unitor A) (x : Row W A I) :
    side p x 0 = x := by
  have g : F.id (F.copy I ▣ A) ⊠ᵍ u ≫ᵍ sideGate p I = F.unitor _ := by
    apply F.faithful
    simp [Frame.forall_pack, forall_write]
    intro ω a b
    simpa using congrArg (fun t => F.eval t ω (F.pack (a,b))) h
  simpa [side] using congrArg (fun t => t ▷ᵍ (x ⊗ᵍ W.o F.unit)) g

lemma tensor_unit_right [Lat W] [Blocks W] (u : F.unit ⟶ᵍ B) (p : A ▣ B ⟶ᵍ A)
    (h : F.id A ⊠ᵍ u ≫ᵍ p = F.unitor A) (x : Row W A I) (J : Slots) :
    tensor p x (0 : Row W B J) =
      lay (J := I.prod J) (Equiv.prodComm J I) (fun _ => x) := by
  simp only [tensor_zero_right, side_unit u p h]

lemma tensor_unit_left [Lat W] [Blocks W] (u : F.unit ⟶ᵍ A) (p : A ▣ B ⟶ᵍ B)
    (h : u ⊠ᵍ F.id B ≫ᵍ p = F.swap _ _ ≫ᵍ F.unitor B) (x : Row W B J) (I : Slots) :
    tensor p (0 : Row W A I) x =
      lay (J := I.prod J) (Equiv.refl _) (fun _ : I => x) := by
  let q := F.swap B A ≫ᵍ p
  have hq : F.id B ⊠ᵍ u ≫ᵍ q = F.unitor B := by
    apply F.faithful
    simp [q, Frame.forall_pack]
    intro ω b a
    simpa using congrArg (fun t => F.eval t ω (F.pack (a,b))) h
  rw [← tensor_swap q p, tensor_unit_right u q hq, show q⁻¹ᵍ ≫ᵍ F.swap B A ≫ᵍ p = F.id _
    from F.inv_seq_self q, deco_id, lay, lay, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω i j b; rw [eval_rowsPerm]; rfl

end Row
end OAI.NumberTheory.BSD.RADCOM.C02
