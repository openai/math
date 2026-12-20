module

public import OAI.NumberTheory.HeckeWeil.G.Recode
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.HeckeWeil.EN.Frame
public import OAI.NumberTheory.HeckeWeil.EN.Geometry
public import OAI.NumberTheory.HeckeWeil.G.Relative
public import OAI.NumberTheory.BSD.Cat.SMC.Sq
public import OAI.NumberTheory.BSD.C05.Sep.StageFlag
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.Nary

/-!
# Entropy anchors and binary wiring
-/

@[expose] public section
noncomputable section

/-!
## Register frames as symmetric monoidal categories
-/

section

open OAI.NumberTheory.BSD.Cat SMC

namespace OAI.NumberTheory.HeckeWeil.G

namespace Frame

variable (F : Frame)

/-- A frame as a category. -/
@[implicit_reducible] def smc : SMC where
  Obj := F.Reg
  Hom' := F.Gate
  id' := F.id
  comp' g h := h ≫ᵍ g
  id_comp' := seq_id
  comp_id' := id_seq
  assoc' _ _ _ := (seq_seq ..).symm

variable {F}

lemma smc_comp {A B C : F.smc.Obj} (g : B ⟶ˢ C) (h : A ⟶ˢ B) :
    g ∘ˢ h = h ≫ᵍ g := rfl

lemma smc_id (A : F.smc.Obj) : A.id = F.id A := rfl

def iso {A B : F.smc.Obj} (g : A ⟶ᵍ B) : A ≅ˢ B :=
  ⟨g, g⁻¹ᵍ, seq_inv _, inv_seq_self _⟩

lemma iso_hom {A B : F.smc.Obj} (g : A ⟶ᵍ B) : (iso g).hom = g := rfl

lemma iso_inv {A B : F.smc.Obj} (g : A ⟶ᵍ B) : (iso g).inv = g⁻¹ᵍ := rfl

attribute [local simp] smc_comp iso_hom iso_inv smc_id

instance : F.smc.Tensor where
  obj := F.box
  unit := F.unit
  map := F.par
  assoc A B C := iso (F.assoc A B C)
  braid A B := iso (F.swap A B)
  unitLeft A := iso (F.swap _ _ ≫ᵍ F.unitor A)
  unitRight A := iso (F.unitor A)
  map_id := par_id
  map_comp _ _ _ _ := par_seq ..
  assoc_nat _ _ _ := by chase_gate
  braid_nat _ _ := by chase_gate
  unitLeft_nat _ := by chase_gate
  unitRight_nat _ := by chase_gate
  pentagon _ _ _ _ := by chase_gate
  triangle _ _ := by chase_gate
  symmetry _ _ := by chase_gate
  hexagon _ _ _ := by chase_gate

lemma smc_tensor_obj (A B : F.smc.Obj) : A ⊗ˢ B = A ▣ B := rfl
lemma smc_unit : F.smc.unit = F.unit := rfl

lemma smc_tens {A B C D : F.smc.Obj} (g : A ⟶ˢ B) (h : C ⟶ˢ D) :
    g ⊗ʰ h = g ⊠ᵍ h := rfl

lemma smc_assoc (A B C : F.smc.Obj) : A.assoc B C = iso (F.assoc A B C) := rfl
lemma smc_braid (A B : F.smc.Obj) : A.braid B = iso (F.swap A B) := rfl

lemma smc_unitLeft (A : F.smc.Obj) :
    A.unitLeft = iso (F.swap _ _ ≫ᵍ F.unitor A) := rfl

lemma smc_unitRight (A : F.smc.Obj) : A.unitRight = iso (F.unitor A) := rfl

end Frame
namespace Recode

open HeckeWeil.G.Frame

variable {F G : Frame} (r : Recode F G)

@[implicit_reducible] def smc : Fun F.smc G.smc where
  obj := r
  map := r.map
  map_id := r.map_id
  map_comp _ _ := r.map_seq ..

lemma smc_obj (A : F.smc.Obj) : r.smc.obj A = r A := rfl

lemma smc_map {A B : F.smc.Obj} (g : A ⟶ˢ B) : r.smc.map g = r.map g := rfl

instance : r.smc.Monoidal := by
  refine {
    tens := fun A B => iso (r.zip A B)⁻¹ᵍ
    unit := iso r.start⁻¹ᵍ
    naturality := ?_
    assoc := ?_
    braid := ?_
    unitLeft := ?_
    unitRight := ?_
  }
  all_goals
    intros
    dsimp only [smc_tensor_obj, smc_unit, smc_obj,
      smc_comp, iso_hom, iso_inv, smc_id, smc_tens, smc_assoc, smc_braid,
      smc_unitLeft, smc_unitRight, smc_map]
    chase_gate

end Recode
end OAI.NumberTheory.HeckeWeil.G
end

/-!
## Physical semantics of structural isomorphisms

Any formal path between two tensor expressions respects filling a label
at each variable's positions (even with repeated variables). Consequently
a reindexing or sum isomorphism acts by the corresponding permutation of
labels.
-/

section

open OAI.NumberTheory.BSD.Cat SMC

namespace OAI.NumberTheory.HeckeWeil.G.Frame

variable (F : Frame)

/-- Physical label of a finite product of registers indexed by Fin. -/
def packet (ω : F.Ω) : {n : ℕ} → (X : Fin n → F.smc.Obj) →
      ((i : Fin n) → F.L (X i) ω) ≃ F.L (Obj.pack X) ω
  | 0, X =>
    haveI : Subsingleton (F.L (Obj.pack X) ω) := F.sub ω
    ⟨fun _ => F.dot ω, fun _ i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i, fun _ => Subsingleton.elim ..⟩
  | _+1, X => ((Fin.consEquiv (fun i => F.L (X i) ω)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (packet ω (fun i => X i.succ)))).trans F.pack

variable {F} {ω : F.Ω} {n : ℕ}

lemma packet_succ (X : Fin (n+1) → F.smc.Obj) (a) :
    F.packet ω X a =
      F.pack (a 0, F.packet ω (fun i => X i.succ) (fun i => a i.succ)) := by
  rw [packet]
  rfl

section path

variable {α : Type*} (X : α → F.smc.Obj) (x : (i : α) → F.L (X i) ω)

/-- Fill the ports of a formal tensor expression. -/
def fill (t : Form α) : F.L (t.eval X) ω :=
  Form.rec (motive := fun t => F.L (t.eval X) ω)
    x (F.dot ω) (fun _ _ a b => F.pack (a,b))
    (fun v labels => F.packet ω (fun i => (v i).eval X) labels)
    t

lemma eval_fill {t u : Form α} (p : Form.Path t u) :
    F.eval (p.eval X).hom ω (fill X x t) = fill X x u := by
  induction p with
  | refl t => exact F.eval_id ..
  | symm p ih =>
    change F.eval (p.eval X).inv ω _ = _
    rw [← ih, ← F.eval_seq]
    rw [show _ ≫ᵍ _ = F.id _ from (p.eval X).inv_hom, eval_id]
  | trans p q ih jh =>
    change F.eval ((p.eval X).hom ≫ᵍ (q.eval X).hom) ω _ = _
    rw [eval_seq, ih, jh]
  | tens p q ih jh =>
    change F.eval ((p.eval X).hom ⊠ᵍ (q.eval X).hom) ω
      (F.pack (fill X x _, fill X x _)) = F.pack (fill X x _, fill X x _)
    rw [eval_par, ih, jh]

  | assoc t u v => exact F.eval_assoc ..
  | braid t u => exact F.eval_swap ..
  | unitLeft t =>
    change F.eval (F.swap _ _ ≫ᵍ F.unitor _) ω (F.pack (F.dot ω, fill X x t)) = _
    rw [eval_seq, eval_swap, eval_unitor]
  | unitRight t => exact F.eval_unitor ..
  | packZero _ => exact (F.sub ω).allEq ..
  | packSucc v =>
    change F.eval (F.id _ ≫ᵍ F.id _ ⊠ᵍ F.id _) ω
      (F.packet ω _ (fun i => fill X x (v i))) = _
    erw [par_id, id_seq, eval_id, packet_succ]
    rfl

end path

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- Labels of a finite tensor. -/
def parcel (F : Frame) (ω : F.Ω) (X : ι → F.smc.Obj) :
    ((i : ι) → F.L (X i) ω) ≃ F.L (Obj.tensor X) ω :=
  (Equiv.piCongrLeft (fun i => F.L (X i) ω) (enumFin ι)).symm.trans
    (F.packet ω (fun i => X (enumFin ι i)))

lemma eval_tensorEquiv (e : ι ≃ κ) (X : κ → F.smc.Obj) (x : ∀ i, F.L (X i) ω) :
    F.eval (Obj.tensorEquiv e X).hom ω
      (F.parcel ω (fun i => X (e i)) (fun i => x (e i))) = F.parcel ω X x :=
  eval_fill X x (Form.tensorEquiv _ _ e)

lemma eval_tensorSum (X : ι ⊕ κ → F.smc.Obj) (x : ∀ i, F.L (X i) ω) :
    F.eval (Obj.tensorSum X).hom ω (F.parcel ω X x) =
      F.pack (F.parcel ω (fun i => X (.inl i)) (fun i => x (.inl i)),
        F.parcel ω (fun j => X (.inr j)) (fun j => x (.inr j))) :=
  eval_fill X x (Form.tensorSum ..)

end OAI.NumberTheory.HeckeWeil.G.Frame
end

/-!
## Wiring binary words in an entropy frame

At level n the letter object is a bit repeated n·M(n) times. A word is
a finite tensor power of this object, so its labels at level n are
n·M(n) instances of binary strings of that length. Hence each permutation
of the finite strings acts by applying it in parallel at all levels.

Address permutations and splitting a word are compatible with this
action. Also, the action of a permutation preserving one part is a
controlled gate when viewed via the splitting.
-/

section

namespace OAI.NumberTheory.BSD.C02.Fence

open HeckeWeil G Ent
open Cat SMC

variable (s : C02.Scale)

abbrev entFrame := frame s.ent

/-- Repetition positions. -/
abbrev Spots (n : ℕ+) := Fin ((n : ℕ) * (s.M n : ℕ))

lemma cost_bit (n : ℕ+) :
    s.ent.cost (fun n => Spots s n → Bool) n = Real.log 2 := by
  change ((n : ℝ) * s.M n)⁻¹ * Real.log (Nat.card (Spots s n → Bool)) = _
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Spots, Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
    inv_mul_cancel_left₀ (by positivity)]

/-- The bit object, at rate log 2. -/
abbrev bit : Reg s.ent where
  carrier n := Spots s n → Bool
  group _ := Reg.anyGroup _
  bd := ⟨_, .of_forall (fun n => (cost_bit s n).le)⟩

abbrev letter : (entFrame s).smc.Obj := bit s

abbrev Word (ι : Type) [Finite ι] : (entFrame s).smc.Obj :=
  Obj.tensor (fun _ : ι => letter s)

lemma rate_bit : Reg.rate (letter s) = Real.log 2 :=
  tendsto_nhds_unique (bit s).tendsto_rate <|
    tendsto_const_nhds.congr' <| .of_forall fun n => (cost_bit s n).symm

lemma rate_word (ι : Type) [Finite ι] :
    Reg.rate (Word s ι) = Nat.card ι * Real.log 2 := by
  suffices h : ∀ n, Reg.rate (Obj.pack (fun _ : Fin n => letter s)) = n * Real.log 2 from
    h (Nat.card ι)
  intro n
  induction n with
  | zero =>
      change Reg.rate (Reg.unit _) = _
      rw [Reg.rate_unit, Nat.cast_zero, zero_mul]
  | succ n ih =>
      change Reg.rate (letter s ×ₑ Obj.pack (fun _ : Fin n => letter s)) = _
      rw [Reg.rate_prod, rate_bit, ih, Nat.cast_succ]
      ring

variable {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν]

/-- Physical labels described by words at every repetition position. -/
def label (ι : Type) [Finite ι] (n : ℕ+) :
    (Spots s n → ι → Bool) ≃ (entFrame s).L (Word s ι) ⟨n⟩ :=
  ((Equiv.piComm (fun _ : Spots s n => fun _ : ι => Bool)).trans
      (Equiv.arrowCongr (Equiv.refl _) Equiv.ulift.symm)).trans
    ((entFrame s).parcel ⟨n⟩ (fun _ => letter s))

/-- Apply a permutation of strings in parallel at every level. -/
def perm (g : Equiv.Perm (ι → Bool)) : Word s ι ≅ˢ Word s ι :=
  Frame.iso <| ⟨fun n =>
    let E := (label s ι n).trans Equiv.ulift
    (E.symm.trans (Equiv.arrowCongr (Equiv.refl _) g)).trans E⟩

lemma eval_perm (g : Equiv.Perm (ι → Bool)) (n x) :
    (entFrame s).eval (perm s g).hom ⟨n⟩ (label s ι n x) =
      label s ι n (fun k => g (x k)) := by
  change label s ι n (fun k => g ((label s ι n).symm (label s ι n x) k)) = _
  rw [Equiv.symm_apply_apply]

private lemma word_gate_ext {B : (entFrame s).smc.Obj} {f g : Word s ι ⟶ˢ B}
    (h : ∀ n x, (entFrame s).eval f ⟨n⟩ (label s ι n x) =
      (entFrame s).eval g ⟨n⟩ (label s ι n x)) : f = g := by
  apply (entFrame s).faithful
  rintro ⟨n⟩ y
  obtain ⟨x,rfl⟩ := (label s ι n).surjective y
  exact h ..

lemma perm_one : perm s (1 : Equiv.Perm (ι → Bool)) = .refl _ := by
  refine Obj.Iso.ext (word_gate_ext s fun _ _ => ?_)
  rw [eval_perm, Obj.Iso.refl_hom, Frame.smc_id, Frame.eval_id]
  rfl

lemma perm_mul (g h : Equiv.Perm (ι → Bool)) :
    perm s (g * h) = (perm s h).trans (perm s g) := by
  refine Obj.Iso.ext (word_gate_ext s fun _ _ => ?_)
  rw [eval_perm, Obj.Iso.trans_hom, Frame.smc_comp, Frame.eval_seq, eval_perm, eval_perm]
  rfl

lemma perm_addr (e : Equiv.Perm ι) :
    perm s (Equiv.arrowCongr e (Equiv.refl Bool)) =
      Obj.tensorEquiv e (fun _ => letter s) := by
  refine Obj.Iso.ext (word_gate_ext s fun n x => ?_)
  rw [eval_perm]
  let y (i : ι) : (entFrame s).L (letter s) ⟨n⟩ := ⟨fun k => x k (e.symm i)⟩
  have hy : label s ι n x =
      (entFrame s).parcel ⟨n⟩ (fun _ : ι => letter s) (fun i => y (e i)) := by
    change (entFrame s).parcel ⟨n⟩ (fun _ : ι => letter s) (fun i => ⟨fun k => x k i⟩) = _
    simp [y]
  rw [hy]
  exact ((entFrame s).eval_tensorEquiv e (fun _ => letter s) y).symm

variable (e : ι ⊕ κ ≃ ν)

/-- Split the letters. -/
def halve : Word s ν ≅ˢ Word s ι ⊗ˢ Word s κ :=
  (Obj.tensorEquiv e (fun _ => letter s)).symm.trans (Obj.tensorSum (fun _ => letter s))

lemma eval_halve (n x) :
    (entFrame s).eval (halve s e).hom ⟨n⟩ (label s ν n x) =
      (entFrame s).pack
        (label s ι n (fun k i => x k (e (.inl i))), label s κ n (fun k j => x k (e (.inr j)))) := by
  let y (i : ν) : (entFrame s).L (letter s) ⟨n⟩ := ⟨fun k => x k i⟩
  have h := (entFrame s).eval_tensorEquiv e (fun _ => letter s) y
  change _ = label s ν n x at h
  rw [← h, ← Frame.eval_seq, ← Frame.smc_comp, halve, Obj.Iso.trans_hom,
    Obj.Iso.symm_hom, Obj.Hom.assoc, Obj.Iso.inv_hom, Obj.Hom.comp_id]
  exact (entFrame s).eval_tensorSum (fun _ => letter s) (fun i => y (e i))

lemma perm_halve (g : Equiv.Perm (ν → Bool))
    (g₁ : Equiv.Perm (ι → Bool)) (g₂ : Equiv.Perm (κ → Bool))
    (h₁ : ∀ x i, g x (e (.inl i)) = g₁ (fun i => x (e (.inl i))) i)
    (h₂ : ∀ x j, g x (e (.inr j)) = g₂ (fun j => x (e (.inr j))) j) :
    (perm s g).trans (halve s e) =
      (halve s e).trans ((perm s g₁).tens (perm s g₂)) := by
  refine Obj.Iso.ext (word_gate_ext s fun n x => ?_)
  rw [Obj.Iso.trans_hom, Obj.Iso.trans_hom, Frame.smc_comp, Frame.smc_comp,
    Frame.eval_seq, Frame.eval_seq, eval_perm, eval_halve, eval_halve,
    Obj.Iso.tens_hom, Frame.smc_tens, Frame.eval_par, eval_perm, eval_perm]
  simp_rw [h₁, h₂]

private lemma gate_ctrl {t : HeckeWeil.Ent.Scale} {A B : Reg t} (g : Gate (A ×ₑ B) (A ×ₑ B))
    (h : ∀ i x, (g i x).1 = x.1) :
    ∃ p, g = Gate.ctrl p := by
  let f (i) (a : A i) (b : B i) := (g i (a,b)).2
  have hf (i) (a : A i) : Function.Injective (f i a) := by
    intro b c hbc
    have : (a,b) = (a,c) :=
      (g i).injective (Prod.ext ((h ..).trans (h i (a,c)).symm) hbc)
    exact congrArg Prod.snd this
  refine ⟨(fun i a => Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp (hf i a))), ?_⟩
  funext i
  exact Equiv.ext fun x => Prod.ext (h ..) rfl

lemma perm_ctrl (g : Equiv.Perm (ν → Bool))
    (hg : ∀ x i, g x (e (.inl i)) = x (e (.inl i))) :
    ∃ p, (perm s g).trans (halve s e) =
      (halve s e).trans (Frame.iso (Gate.ctrl p).up) := by
  let c := (halve s e).symm.trans ((perm s g).trans (halve s e))
  let d : Gate (Word s ι ×ₑ Word s κ) (Word s ι ×ₑ Word s κ) := c.hom.down
  suffices h : ∀ i x, (d i x).1 = x.1 by
    obtain ⟨p, hp⟩ := gate_ctrl d h
    refine ⟨p, Obj.Iso.ext ?_⟩
    rw [← hp, Obj.Iso.trans_hom (halve s e)]

    change _ = c.hom ∘ˢ _
    simp [c]
  intro n z
  obtain ⟨y, hy⟩ := ((entFrame s).eval (halve s e).hom ⟨n⟩).surjective ⟨z⟩
  obtain ⟨x,rfl⟩ := (label s ν n).surjective y
  change ((entFrame s).eval c.hom ⟨n⟩ ⟨z⟩).down.1 = (⟨z⟩ : ULift _).down.1
  rw [← hy]
  rw [← Frame.eval_seq, ← Frame.smc_comp]
  have hc : c.hom ∘ˢ (halve s e).hom = (halve s e).hom ∘ˢ (perm s g).hom := by simp [c]
  rw [hc, Frame.smc_comp, Frame.eval_seq, eval_perm, eval_halve, eval_halve]
  simp_rw [hg]
  rfl

end OAI.NumberTheory.BSD.C02.Fence
end

/-!
## Realizing entropy flags

To make a binary permutation system in a category, it suffices to
realize an entropy geometry, on anchors and all tensor-gate operations
thereon. A realization (`Player`) relates these entropy states to flags
of the same metric geometry, with Gaussian pair displacements.
-/

section

open OAI.NumberTheory.HeckeWeil G Ent AR

namespace OAI.NumberTheory.BSD.C02.Fence

open Cat SMC

variable {s : HeckeWeil.Ent.Scale}

section
variable {C : ShaFiniteness.Stage} [C.Tensor] [C.Full]

/-- Tensor flags (spelled-out push formula). -/
def patch {X Y : C.Obj} (p : X.Flt) (q : Y.Flt) : (X ⊗ₒ Y).Flt :=
  cadd (ShaFiniteness.pushF (· ⊗ₛ ⊤) p) (ShaFiniteness.pushF (⊤ ⊗ₛ ·) q)

end

/-- A realization for anchor computations. Links allow keeping
the flag calculations over chosen categorical tensor products.
-/
structure Player (G : Geo s) (C : ShaFiniteness.Stage) [C.Tensor] [C.Full] where
  r : Fun (frame s).smc C.smc
  [mon : r.Monoidal]
  vol (a) : (show C.Obj from r.obj a).vol = 1
  Plays {a} {X : C.Obj} (j : r.obj a ≅ˢ X.sObj) (x : G a) (p : X.Flt) : Prop
  zero {a} {X : C.Obj} (j : r.obj a ≅ˢ X.sObj) : Plays j 0 0

  heat {a} {X : C.Obj} (j : r.obj a ≅ˢ X.sObj) (t : ℝ) :
    ∃ p, Plays j (anchor t) p
  distance {a} {X : C.Obj} {j : r.obj a ≅ˢ X.sObj} {x y p q} :
    Plays j x p → Plays j y q → dist p q = dist x y
  relative {a} {X : C.Obj} {j : r.obj a ≅ˢ X.sObj} {x y p q} :
    Plays j x p → Plays j y q → RelativeGaussian p q
  act {a b} {X Y : C.Obj} {i : r.obj a ≅ˢ X.sObj} {j : r.obj b ≅ˢ Y.sObj}
      (g : Gate a b) (f : X ≅ₒ Y)
      (h : Sq i.hom j.hom (r.map g.up) f.hom) {x p} :
    Plays i x p → Plays j (g.act x) (f.mapF p)
  ten {a b} {X Y : C.Obj} {i : r.obj a ≅ˢ X.sObj} {j : r.obj b ≅ˢ Y.sObj}
      {x y p q} :
    Plays i x p → Plays j y q →
      Plays (X := X ⊗ₒ Y) ((r.tensIso a b).trans (i.tens j)) (x ⊗ₑ y) (patch p q)

attribute [instance] Player.mon

namespace Player

variable {G : Geo s} {C : ShaFiniteness.Stage} [C.Tensor] [C.Full]
variable (P : Player G C)
variable {a : (frame s).smc.Obj} {X : C.Obj} (j : P.r.obj a ≅ˢ X.sObj)

def hot (t : ℝ) : X.Flt := (P.heat j t).choose

lemma plays_hot (t : ℝ) : P.Plays j (anchor t) (P.hot j t) :=
  (P.heat j t).choose_spec

lemma unique {j : P.r.obj a ≅ˢ X.sObj} {x p q}
    (hp : P.Plays j x p) (hq : P.Plays j x q) : p = q := by
  rw [← dist_eq_zero, P.distance hp hq, dist_self]

lemma hot_zero : P.hot j 0 = 0 :=
  P.unique (P.plays_hot j 0) (by rw [anchor, Axis.shift_zero]; exact P.zero j)

lemma hot_act {b : (frame s).smc.Obj} {Y : C.Obj} (k : P.r.obj b ≅ˢ Y.sObj)
    (g : a ≅ˢ b) (f : X ≅ₒ Y)
    (h : Sq j.hom k.hom (P.r.map g.hom) f.hom) (t : ℝ) :
    f.mapF (P.hot j t) = P.hot k t := by
  have hv := P.act g.hom.down f h (P.plays_hot j t)
  rw [Gate.act, G.on_anchor] at hv
  exact P.unique hv (P.plays_hot k t)

lemma hot_ten {b : (frame s).smc.Obj} {Y : C.Obj} (k : P.r.obj b ≅ˢ Y.sObj) (t : ℝ) :
    patch (P.hot j t) (P.hot k t) =
      P.hot ((P.r.tensIso a b).trans (j.tens k)) t := by
  have hv := P.ten (P.plays_hot j t) (P.plays_hot k t)
  rw [tensor, G.cross_anchor] at hv
  exact P.unique hv (P.plays_hot ..)

end Player
end OAI.NumberTheory.BSD.C02.Fence
end

/-!
## Casting word action to a tensor stage

Transport binary string permutations via the player's monoidal functor.
Keep the n-ary comparison isos as links to also transport flags.
-/

section

namespace OAI.NumberTheory.BSD.C02.Fence.Player

open HeckeWeil G Ent AR
open Cat SMC
open ShaFiniteness.Stage.Obj

variable {s : C02.Scale} {G : Geo s.ent}
variable {C : ShaFiniteness.Stage} [C.Tensor] [C.Full] (P : Player G C)

section link

variable {a b c : (entFrame s).smc.Obj} {X Y Z : C.Obj}

/-- Two links intertwine a pair of isos. -/
def Par (i : P.r.obj a ≅ˢ X.sObj) (j : P.r.obj b ≅ˢ Y.sObj)
    (g : a ≅ˢ b) (f : X ≅ₒ Y) : Prop :=
  Sq i.hom j.hom (P.r.map g.hom) f.hom

namespace Par

variable {P} {i : P.r.obj a ≅ˢ X.sObj} {j : P.r.obj b ≅ˢ Y.sObj}
variable {g : a ≅ˢ b} {f : X ≅ₒ Y}

lemma unique (h : P.Par i j g f) {f' : X ≅ₒ Y} (h' : P.Par i j g f') : f = f' :=
  Iso.ext fun x => by
    change f.hom x = f'.hom x
    rw [show f.hom = f'.hom from i.cancel_right (h.w.symm.trans h'.w)]

lemma refl : P.Par i i (.refl _) (.refl _) := by
  unfold Par
  rw [Obj.Iso.refl_hom, P.r.map_id]
  exact Sq.hid _

lemma symm (h : P.Par i j g f) : P.Par j i g.symm f.symm :=
  Sq.hinv (t := P.r.mapIso g) (b := f.toSMC) h

lemma trans {k : P.r.obj c ≅ˢ Z.sObj} {g' : b ≅ˢ c} {f' : Y ≅ₒ Z}
    (h : P.Par i j g f) (h' : P.Par j k g' f') :
    P.Par i k (g.trans g') (f.trans f') := by
  unfold Par
  rw [Obj.Iso.trans_hom, P.r.map_comp]
  exact Sq.horiz h h'

lemma tens {d : (entFrame s).smc.Obj} {W : C.Obj}
    {k : P.r.obj c ≅ˢ Z.sObj} {l : P.r.obj d ≅ˢ W.sObj} {g' : c ≅ˢ d} {f' : Z ≅ₒ W}
    (h : P.Par i j g f) (h' : P.Par k l g' f') :
    P.Par ((P.r.tensIso a c).trans (i.tens k)) ((P.r.tensIso b d).trans (j.tens l))
      (g.tens g') (f.tens f') :=
  (P.r.tensIso_sq ..).vert (Sq.tens h h')

lemma act (h : P.Par i j g f) {x p} : P.Plays i x p →
    P.Plays j (g.hom.down.act x) (f.mapF p) :=
  P.act _ _ h

lemma hot (h : P.Par i j g f) (t : ℝ) :
    f.mapF (P.hot i t) = P.hot j t :=
  P.hot_act i j g f h t

end Par
end link

def cell : C.Obj := P.r.obj (letter s)

lemma vol_cell : P.cell.vol = 1 := P.vol _

abbrev Row (ι : Type) [Finite ι] : C.Obj := ShaFiniteness.Stage.Obj.tensor (fun _ : ι => P.cell)

def link (ι : Type) [Finite ι] : P.r.obj (Word s ι) ≅ˢ (P.Row ι).sObj :=
  P.r.tensorIso _

def flag (ι : Type) [Finite ι] (t : ℝ) : (P.Row ι).Flt :=
  P.hot (P.link ι) t

variable {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν]

def castPerm (g : Equiv.Perm (ι → Bool)) : P.Row ι ≅ₒ P.Row ι :=
  Iso.ofSMC <| ((P.link ι).symm.trans (P.r.mapIso (perm s g))).trans (P.link ι)

lemma par_perm (g : Equiv.Perm (ι → Bool)) :
    P.Par (P.link ι) (P.link ι) (perm s g) (P.castPerm g) := by
  constructor
  change _ = ((P.link ι).hom ∘ˢ P.r.map _ ∘ˢ (P.link ι).inv) ∘ˢ _
  simp

lemma castPerm_one : P.castPerm (ι := ι) 1 = .refl _ := by
  refine (P.par_perm 1).unique ?_
  rw [perm_one]
  exact .refl

lemma castPerm_mul (g h : Equiv.Perm (ι → Bool)) :
    P.castPerm (g * h) = (P.castPerm h).trans (P.castPerm g) := by
  refine (P.par_perm _).unique ?_
  rw [perm_mul]
  exact (P.par_perm _).trans (P.par_perm _)

lemma castPerm_flag (g : Equiv.Perm (ι → Bool)) (t : ℝ) :
    (P.castPerm g).mapF (P.flag ι t) = P.flag ι t :=
  (P.par_perm g).hot _

variable (ι)

lemma plays_flag (t : ℝ) : P.Plays (P.link ι) (anchor t) (P.flag ι t) :=
  P.plays_hot ..

lemma flag_zero : P.flag ι 0 = 0 :=
  P.hot_zero _

lemma dist_flag (t u : ℝ) :
    dist (P.flag ι t) (P.flag ι u) = Real.sqrt (Nat.card ι * Real.log 2) * |t - u| := by
  rw [P.distance (P.plays_flag ..) (P.plays_flag ..), dist_anchor, G.rate_eq, rate_word]

lemma relative_flag (t u : ℝ) :
    RelativeGaussian (P.flag ι t) (P.flag ι u) :=
  P.relative (P.plays_flag ..) (P.plays_flag ..)

end OAI.NumberTheory.BSD.C02.Fence.Player
end
