module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Token
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Wire

/-!
# Travel

A plot at a logical register is a partial display: some physical
register, with its rows labeled injectively by tokens. Given plots
and a logical gate, we can try to simulate the gate by a physical
gate (`Fits`); more generally, by a wire (`Routes`).

On `Regular` inputs, this gives at most one result.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ
open Exp
variable [Copies F] {D : τ → Slots}
variable {X Y Z U : Exp.frame F D}
local notation "𝓔" => Exp.frame F D

variable {R S T B : Mark.frame F τ}

structure Plot (X : 𝓔) (R : 𝓡) where
  read : ∀ {ω}, F.L R.1 ω → Token X R.2 ω
  inj : ∀ {ω}, Function.Injective (read (ω := ω))

@[ext] lemma Plot.ext {p q : Plot X R}
    (e : ∀ ω (r : F.L R.1 ω), p.read r = q.read r) : p = q := by
  cases p; cases q
  congr
  funext ω r
  exact e _ _

def Plot.zip (p : Plot X R) (q : Plot Y S) :
    Plot (X ▣ Y) (R ▣ S) where
  read {ω} v :=
    let a : F.L R.1 ω × F.L S.1 ω := F.pack.symm v
    (p.read a.1).zip (q.read a.2)
  inj e :=
    have a := Token.zip_inj e
    F.pack.symm.injective (Prod.ext (p.inj a.1) (q.inj a.2))

lemma Plot.zip_read (p : Plot X R) (q : Plot Y S) {ω} (r : F.L R.1 ω) (s : F.L S.1 ω) :
    (p.zip q).read (F.pack (r,s)) = (p.read r).zip (q.read s) := by
  simp [Plot.zip]

def Plot.array (p : Plot X R) (I : Slots) :
    Plot ((𝓔).copy I ▣ X) (I ▤ R) where
  read {ω} v :=
    let a : F.L (F.copy I) ω × F.L R.1 ω := F.pack.symm v
    (p.read a.2).pre a.1
  inj e :=
    have a := Token.pre_inj e
    F.pack.symm.injective (Prod.ext a.1 (p.inj a.2))

lemma Plot.array_read (p : Plot X R) (I : Slots) {ω} (i : F.L (F.copy I) ω) (r : F.L R.1 ω) :
    (p.array I).read (F.pack (i,r)) = (p.read r).pre i := by
  simp [Plot.array]

def Fits (p : Plot X R) (q : Plot Y S) (g : X ⟶ᵍ Y) (a : R ⟶ᵍ S) : Prop :=
  ∀ ω (r : F.L R.1 ω), Along g a.2 (p.read r) (q.read (F.eval a.1 ω r))

def Routes (p : Plot X R) (q : Plot Y S) (g : X ⟶ᵍ Y) (w : Wire R S) : Prop :=
  ∀ i ω (r : F.L R.1 ω), Along g (w.lay i) (p.read r) (q.read (w.send i r))

def Regular {W : Web 𝓡} (p : Plot X R) (x : W R) : Prop :=
  ∀ (h : Hom R.2 R.2) ω (r s : F.L R.1 ω),
    Along ((𝓔).id X) h (p.read r) (p.read s) →
    ∃ a : R ⟶ᵍ R, a.2 = h ∧ Fits p p ((𝓔).id X) a ∧ a ▷ᵍ x = x

variable {p : Plot X R} {q : Plot Y S} {t : Plot Z T} {u : Plot U B}
  {g : X ⟶ᵍ Y} {j : Y ⟶ᵍ Z} {k : Z ⟶ᵍ U} {a : R ⟶ᵍ S}

namespace Fits

lemma refl (p : Plot X R) : Fits p p ((𝓔).id X) ((𝓡).id R) := by
  intro ω r
  rw [id_fst, Frame.eval_id]
  exact Along.refl _

lemma trans {b : S ⟶ᵍ T} (e : Fits p q g a) (f : Fits q t j b) :
    Fits p t (g ≫ᵍ j) (a ≫ᵍ b) := by
  intro ω r
  rw [seq_fst, Frame.eval_seq]
  exact (e _ _).trans (f _ _)

lemma inv (e : Fits p q g a) : Fits q p g⁻¹ᵍ a⁻¹ᵍ := by
  intro ω s
  obtain ⟨r,rfl⟩ := (F.eval a.1 ω).surjective s
  rw [inv_fst, Frame.eval_inv_after]
  exact (e _ _).symm

lemma par {b : T ⟶ᵍ B} (e : Fits p q g a) (f : Fits t u k b) :
    Fits (p.zip t) (q.zip u) (g ⊠ᵍ k) (a ⊠ᵍ b) := by
  intro ω; erw [F.forall_pack]
  intro r r'
  erw [par_fst, Frame.eval_par, Plot.zip_read, Plot.zip_read]
  exact Along.zip_iff.mpr ⟨e _ _, f _ _⟩

lemma swap (p : Plot X R) (q : Plot Y S) :
    Fits (p.zip q) (q.zip p) ((𝓔).swap ..) ((𝓡).swap ..) := by
  intro ω; erw [F.forall_pack]
  intro r s
  erw [swap_fst, Frame.eval_swap, Plot.zip_read, Plot.zip_read]
  exact Along.swap ..

lemma assoc (p : Plot X R) (q : Plot Y S) (t : Plot Z T) :
    Fits ((p.zip q).zip t) (p.zip (q.zip t)) ((𝓔).assoc ..) ((𝓡).assoc ..) := by
  intro ω; erw [F.forall_pack, F.forall_pack]
  intro r s v
  erw [assoc_fst, Frame.eval_assoc]
  erw [Plot.zip_read, Plot.zip_read, Plot.zip_read, Plot.zip_read]
  exact Along.assoc (p.read r) (q.read s) (t.read v)

lemma array (I : Slots) (e : Fits p q g a) :
    Fits (p.array I) (q.array I) ((𝓔).id _ ⊠ᵍ g) (arrayMap I a) := by
  intro ω; erw [F.forall_pack]
  intro i r
  dsimp only [arrayMap]
  rw [Frame.eval_par, Frame.eval_id, Plot.array_read, Plot.array_read]
  exact (e ω r).prefix_id i

lemma arrayAssoc (I : Slots) (p : Plot X R) (q : Plot Y S) :
    Fits ((p.array I).zip q) ((p.zip q).array I)
      ((𝓔).assoc ..) (Mark.arrayAssoc I R S) := by
  intro ω; erw [F.forall_pack, F.forall_pack]
  intro i r s
  dsimp only [Mark.arrayAssoc]
  erw [Frame.eval_assoc, Plot.zip_read, Plot.array_read, Plot.array_read, Plot.zip_read]
  exact Along.zip_pre ..

lemma ctrl (I : Slots) (f : I → (X ⟶ᵍ Y)) (b : I → (R.1 ⟶ᵍ S.1)) (h : Hom R.2 S.2)
    (e : ∀ i, Fits p q (f i) (b i ⌣ₘ h)) :
    Fits (p.array I) (q.array I) ((𝓔).ctrl I f) (F.ctrl I b ⌣ₘ h) := by
  intro ω; erw [F.forall_pack, forallWrite]
  intro i r
  rw [gate₁, Copies.eval_ctrl, Plot.array_read, Plot.array_read]
  exact Along.ctrl I f i (e i ω r)

end Fits

variable {w : Wire R S} {v : Wire S T}

lemma Fits.one [Full F] (e : Fits p q g a) : Routes p q g (.one a) := by
  intro i ω r; rw [Wire.one_send]; exact e ω r

namespace Routes

lemma trans (e : Routes p q g w) (f : Routes q t j v) :
    Routes p t (g ≫ᵍ j) (w.trans v) := by
  intro ji ω r; rw [Wire.trans_send]
  exact (e ji.2 ω r).trans (f ji.1 ω _)

lemma fst (t : Plot Z T) (e : Routes p q g w) :
    Routes (p.zip t) (q.zip t) (g ⊠ᵍ (𝓔).id _) (w.fst T) := by
  intro i ω; erw [F.forall_pack]
  intro r s; rw [Wire.fst_send, Plot.zip_read, Plot.zip_read]
  exact Along.zip_iff.mpr ⟨e _ _ _, Along.refl _⟩

lemma array (I : Slots) (e : Routes p q g w) :
    Routes (p.array I) (q.array I) ((𝓔).id _ ⊠ᵍ g) (w.lift I) := by
  intro j ω; erw [F.forall_pack]
  intro i r
  rw [Wire.lift_send, Plot.array_read, Plot.array_read]
  exact (e j ω r).prefix_id i

lemma array_id {q : Plot X S} (I : Slots) (e : Routes p q ((𝓔).id _) w) :
    Routes (p.array I) (q.array I) ((𝓔).id _) (w.lift I) := by
  simpa only [Frame.par_id] using e.array I

end Routes

variable {W : Web (Mark.frame F τ)} {x : W R} {y : W S} {z : W T} {b : W B}

lemma Regular.zip (hx : Regular p x) (hy : Regular q y) :
    Regular (p.zip q) (x ⊗ᵍ y) := by
  intro h ω; erw [F.forall_pack]
  intro r s; erw [F.forall_pack]
  intro r' s' a
  rw [Plot.zip_read, Plot.zip_read] at a
  obtain ⟨j,k,c,d,rfl⟩ := a.split
  obtain ⟨u,rfl,e,f⟩ := hx j ω r r' c
  obtain ⟨v,rfl,e',f'⟩ := hy k ω s s' d
  refine ⟨u ⊠ᵍ v, rfl, ?_, by simp [f, f']⟩
  simpa only [Frame.par_id] using e.par e'

/-- Travel from x to y. -/
def Travel [LooseData W] (p : Plot X R) (q : Plot Y S) (g : X ⟶ᵍ Y)
    (x : W R) (y : W S) : Prop :=
  ∃ w, Routes p q g w ∧ w.run x = y

variable [Lat W] [Loose W]

/-- Given an overlap between two routes' slots, the source rows are
related over logical identity. Regularity gives a source automorphism
fixing x, proving that the slots are aligned everywhere. -/
lemma Travel.unique {y' : W S} (h : Travel p q g x y) (hx : Regular p x)
    (h' : Travel p q g x y') : y = y' := by
  obtain ⟨w,e,rfl⟩ := h
  obtain ⟨v,f,rfl⟩ := h'
  apply Wire.align
  intro i
  obtain ⟨ω⟩ := F.axes
  obtain ⟨r⟩ := F.ne R.1 ω
  obtain ⟨j,s,hs⟩ := v.surj (w.send i r)
  have b := f j ω s
  rw [hs] at b
  have c := (e i ω r).trans b.symm
  rw [Frame.seq_inv] at c
  obtain ⟨a,ha,u,fx⟩ := hx _ _ _ _ c
  have l : a.2.trans (v.lay j) = w.lay i := by
    rw [ha, Hom.trans_assoc, Hom.symm_trans, Hom.trans_refl]
  refine ⟨j,a,fx,l,?_⟩
  intro ω' r'
  have d := (u ω' r').trans (f j ω' _)
  rw [Frame.id_seq, l] at d
  exact q.inj (d.uniq (e i ω' r'))

lemma Fits.travel [Full F] (e : Fits p q g a) (x : W R) :
    Travel p q g x (a ▷ᵍ x) :=
  ⟨_, e.one, Wire.one_run a x⟩

lemma Routes.travel (e : Routes p q g w) (x : W R) :
    Travel p q g x (w.run x) :=
  ⟨_, e, rfl⟩

namespace Travel

lemma trans (h : Travel p q g x y) (h' : Travel q t j y z) :
    Travel p t (g ≫ᵍ j) x z := by
  obtain ⟨_,e,rfl⟩ := h
  obtain ⟨_,f,rfl⟩ := h'
  exact ⟨_, e.trans f, Wire.trans_run ..⟩

lemma post {t : Plot Y T} (h : Travel p q g x y) (h' : Travel q t ((𝓔).id Y) y z) :
    Travel p t g x z := by
  simpa only [Frame.seq_id] using h.trans h'

lemma thenGate {q : Plot X S} {j : X ⟶ᵍ Z}
    (h : Travel p q ((𝓔).id X) x y) (h' : Travel q t j y z) :
    Travel p t j x z := by
  simpa only [Frame.id_seq] using h.trans h'

lemma fst (h : Travel p q g x y) (t : Plot Z T) (z : W T) :
    Travel (p.zip t) (q.zip t) (g ⊠ᵍ (𝓔).id Z) (x ⊗ᵍ z) (y ⊗ᵍ z) := by
  obtain ⟨_,e,rfl⟩ := h
  exact ⟨_, e.fst _, Wire.fst_run ..⟩

variable [Full F]

lemma refl (p : Plot X R) (x : W R) : Travel p p ((𝓔).id _) x x := by
  simpa using (Fits.refl p).travel x

lemma swap (p : Plot X R) (q : Plot Y S) (x : W R) (y : W S) :
    Travel (p.zip q) (q.zip p) ((𝓔).swap ..) (x ⊗ᵍ y) (y ⊗ᵍ x) := by
  simpa using (Fits.swap p q).travel (x ⊗ᵍ y)

lemma assoc (p : Plot X R) (q : Plot Y S) (t : Plot Z T)
    (x : W R) (y : W S) (z : W T) :
    Travel ((p.zip q).zip t) (p.zip (q.zip t)) ((𝓔).assoc ..)
      ((x ⊗ᵍ y) ⊗ᵍ z) (x ⊗ᵍ y ⊗ᵍ z) := by
  simpa using (Fits.assoc p q t).travel ((x ⊗ᵍ y) ⊗ᵍ z)

lemma par (h : Travel p q g x y) (h' : Travel t u k z b) :
    Travel (p.zip t) (q.zip u) (g ⊠ᵍ k) (x ⊗ᵍ z) (y ⊗ᵍ b) := by
  have e := (h.fst t z).trans ((swap q t y z).trans ((h'.fst q y).trans (swap u q b y)))
  have eqn :
      g ⊠ᵍ k = g ⊠ᵍ (𝓔).id Z ≫ᵍ (𝓔).swap Y Z ≫ᵍ k ⊠ᵍ (𝓔).id Y ≫ᵍ (𝓔).swap U Y := by
    chase_gate
  rw [eqn]; exact e

lemma par_id {q : Plot X S} {u : Plot Z B}
    (h : Travel p q ((𝓔).id _) x y) (h' : Travel t u ((𝓔).id _) z b) :
    Travel (p.zip t) (q.zip u) ((𝓔).id _) (x ⊗ᵍ z) (y ⊗ᵍ b) := by
  simpa only [Frame.par_id] using h.par h'

end Travel
end OAI.NumberTheory.BSD.RADCOM.Enlarge
