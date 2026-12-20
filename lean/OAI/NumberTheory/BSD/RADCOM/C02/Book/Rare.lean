module
public import OAI.NumberTheory.HeckeWeil.EN.Tag
import Mathlib.Logic.Equiv.Fintype

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.BookData
open OAI.NumberTheory.HeckeWeil Ent AR
open scoped Real Classical

@[expose] public def kick (G : Geo .single) (A B : Reg .single)
    (f : A () → B ()) : ℝ :=
  disp (0 : G A) (fun _ => f) (anch G B 1)

variable {G : Geo .single} {A B C : Reg .single}

lemma control (x : G A) (w : A () → C ()) (read : C () → B ())
    {f : A () → B ()} (h : ∀ a, read (w a) = f a) :
    disp x (fun _ => f) (anch G B 1) ≤ 4 * disp x (fun _ => w) (anch G C 1) := by
  rw [← funext h]
  exact OneTable.control x (fun _ => w) (fun _ c => Equiv.addRight (read c)) 1

lemma temper (x : G A) {t : ℝ} (hx : Lower x t) (f : Value A B) :
    disp x f (anchor 1) ≤ 2 * (√(Real.log (Nat.card (B ()))) * |1-t|) := by
  have h := disp_le x f (anchor 1) x (anchor t)
  rwa [(hx.emit_anchor f).disp, dist_self, zero_add, zero_add,
    dist_anchor, Geo.rate_eq, Reg.rate_single] at h

/-- Crude bound via code range. -/
public lemma kick_le (G : Geo .single) (A B C : Reg .single)
    {f : A () → B ()} (w : A () → C ()) (read : C () → B ())
    (h : ∀ a, read (w a) = f a) :
    kick G A B f ≤ 8 * √(Real.log (Nat.card (C ()))) := by
  refine (control (0 : G A) w read h).trans ?_
  refine (mul_le_mul_of_nonneg_left (temper _ lower_zero _)
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [sub_zero, abs_one, mul_one]
  exact le_of_eq (by ring)

lemma withBit (x : G A) (hx : Lower x (-1))
    (w : Value A C) (hw : disp x w (anchor 1) = 0)
    {f : A () → B ()} (read : C () → B ())
    (h : ∀ a, f a ≠ 0 → read (w () a) = f a) :
    disp x (fun _ => f) (anch G B 1) ≤ 16 * √(Real.log 2) := by
  let D := Reg.make Bool
  let bit : Value A D := fun _ a => if f a = 0 then false else true
  let r : (C ×ₑ D) () → B () := fun p => if p.2 = true then read p.1 else 0
  have hr (a) : r ((w.pair bit) () a) = f a := by
    by_cases he : f a = 0
    · simp [r, bit, he]
    · simpa [r, bit, he] using h a he
  refine (control (C := C ×ₑ D) x _ r hr).trans ?_
  have hh := disp_pair x w (anchor 1) (anchor 1) bit
  rw [tensor_anchor, hw, zero_add] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (temper x hx _))
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [show Nat.card (D ()) = 2 by change Nat.card Bool = _; simp]
  norm_num
  exact le_of_eq (by ring)

lemma intersection (G : Geo .single) (A C B : Reg .single)
    (f : (A ×ₑ C) () → B ()) (r : A () → B ()) (s : C () → B ())
    (h : ∀ a, f a ≠ 0 → r a.1 = f a ∧ s a.2 = f a) :
    kick G (A ×ₑ C) B f ≤ 16 * √(Real.log 2) := by
  let x := anch G A 1 ⊗ₑ anch G C (-1)
  let y := anch G A (-1) ⊗ₑ anch G C 1
  have hx : disp x (fun _ => f) (anch G B 1) ≤ 16 * √(Real.log 2) := by
    refine withBit x ((lower_anchor (by norm_num)).tensor (lower_anchor le_rfl))
      (Value.id A ∘ₑ Value.fst A C) ?_ r (fun a ha => (h a ha).1)
    unfold x; rw [disp_fst]
    exact ((lower_anchor le_rfl).emit_anchor _).disp
  have hy : disp y (fun _ => f) (anch G B 1) ≤ 16 * √(Real.log 2) := by
    refine withBit y ((lower_anchor le_rfl).tensor (lower_anchor (by norm_num)))
      (Value.id C ∘ₑ Value.snd A C) ?_ s (fun a ha => (h a ha).2)
    unfold y; rw [disp_snd]
    exact ((lower_anchor le_rfl).emit_anchor _).disp
  let t : unitInterval := ⟨1/2, by norm_num⟩
  have hh := disp_chord x (fun _ => f) (anch G B 1) y (anch G B 1) t
  have hc : chord x y t = 0 := by
    unfold x y anch; rw [chord_tensor, chord_anchor, chord_anchor]
    norm_num [t, anchor_zero]
  rw [hc, show chord (anch G B 1) (anch G B 1) t = anch G B 1 from by simp] at hh
  refine hh.trans ?_
  dsimp [t]
  linarith only [hx, hy]

public lemma kick_pad (G : Geo .single) (A B C : Reg .single) (f : A () → B ()) :
    kick G (A ×ₑ C) B (fun a => f a.1) = kick G A B f := by
  have h := disp_fst (0 : G A) (fun _ => f) (anch G B 1) (0 : G C)
  rw [tensor_zero] at h
  exact h

public lemma kick_equiv (G : Geo .single) (A B C : Reg .single)
    (e : C () ≃ A ()) (f : A () → B ()) :
    kick G C B (fun c => f (e c)) = kick G A B f := by
  have h := disp_act (B := A) (fun _ => e) (0 : G C) (fun _ => f) (anch G B 1)
  rw [Gate.act_zero] at h
  exact h.symm

/-- Pack a rare value into the intersection of a row and column reading.
We allow an exceptional set `q` larger than the support. -/
public lemma kick_rare (G : Geo .single) (A B C : Reg .single)
    (f : A () → B ()) (w : A () → C ()) (r : C () → B ())
    (q : A () → Prop)
    (rare : Nat.card {a // q a} * Nat.card (C ()) ^ 2 ≤ Nat.card (A ()))
    (read : ∀ a, f a ≠ 0 → q a ∧ r (w a) = f a) :
    kick G A B f ≤ 16 * √(Real.log 2) := by
  let D := (A ×ₑ C) ×ₑ C
  let S := ({a // q a} × C ()) × C ()
  obtain ⟨key⟩ : Nonempty (S ↪ A ()) := by
    let := Fintype.ofFinite S
    let := Fintype.ofFinite (A ())
    apply Function.Embedding.nonempty_of_card_le
    simp only [← Nat.card_eq_fintype_card]
    unfold S; rwa [Nat.card_prod, Nat.card_prod, mul_assoc, ← sq]
  let i : S → D () := fun a => ((a.1.1.1, a.1.2), a.2)
  let j : S → D () := fun a => ((key a, w a.1.1.1), w a.1.1.1)
  have hi : Function.Injective i := by
    intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨h3,h4⟩ := Prod.mk.inj h1
    exact Prod.ext (Prod.ext (Subtype.ext h3) h4) h2
  have hj : Function.Injective j := fun _ _ h =>
    key.injective (Prod.mk.inj (Prod.mk.inj h).1).1
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair i j hi hj
  rw [← kick_pad G A B C, ← kick_pad G _ B C, ← kick_equiv G D B D (Equiv.symm e)]
  apply intersection G (A ×ₑ C) C B _ (fun row => r row.2) r
  intro a
  obtain ⟨x,rfl⟩ := e.surjective a
  simp only [Equiv.symm_apply_apply]
  intro hx
  obtain ⟨hq,hr⟩ := read _ hx
  let s : S := ((⟨x.1.1,hq⟩, x.1.2),x.2)
  rw [show e x = j s from he s]
  exact ⟨hr,hr⟩

variable (G)

public lemma kick_add (A B : Reg .single) (f g : A () → B ()) :
    kick G A B (f + g) ≤ kick G A B f + kick G A B g :=
  disp_add (0 : G A) (fun _ => f) (fun _ => g) (anch G B 1)

lemma kick_zero (A B : Reg .single) : kick G A B 0 = 0 :=
  disp_zero (0 : G A) (anch G B 1)

public lemma kick_sum (A B : Reg .single) {ι : Type} (s : Finset ι)
    (f : ι → A () → B ()) :
    kick G A B (∑ i ∈ s, f i) ≤ ∑ i ∈ s, kick G A B (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [kick_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (kick_add ..).trans (add_le_add le_rfl ih)

lemma kick_iso (A B C D : Reg .single) (f : A () → B ()) (g : C () → D ())
    (e : A () ≃ C ()) (p : B () ≃ D ()) (hp : ∀ a b, p (a+b) = p a + p b)
    (h : ∀ a, p (f a) = g (e a)) :
    kick G A B f = kick G C D g := by
  rw [← kick_equiv G C D A e, ← funext h]
  let q : RIso B D := fun _ => ⟨p,hp⟩
  have hx := disp_iso q (0 : G A) (fun _ => f) (anchor 1)
  rw [Gate.act_anchor] at hx
  exact hx.symm

lemma kick_prod (A B C D : Reg .single) (f : A () → B ()) (g : C () → D ()) :
    kick G (A ×ₑ C) (B ×ₑ D) (fun a => (f a.1,g a.2)) ^ 2 =
      kick G A B f ^ 2 + kick G C D g ^ 2 := by
  let vf : Value A B := fun _ => f
  let vg : Value C D := fun _ => g
  let p := (Gate.shear vf).prod (Gate.shear vg)
  unfold kick disp anch
  rw [← tensor_zero (G := G) (A := A) (B := C), ← tensor_anchor]
  rw [Gate.disp_congr _ _ (Gate.inter A C B D) p (by rfl) _ (Gate.act_inter ..)]
  unfold Gate.disp p
  rw [Gate.act_prod, dist_sq_tensor]

public abbrev RegPi (ι : Type) [Finite ι] (A : Reg .single) :=
  Reg.of (ι → A ())

public lemma kick_pi (A B : Reg .single) (f : A () → B ()) (ι : Type) [Fintype ι] :
    kick G (RegPi ι A) (RegPi ι B) (fun a i => f (a i)) ^ 2 =
      Fintype.card ι * kick G A B f ^ 2 := by
  revert ι; apply Fintype.induction_empty_option
  · intro α β _ e ih
    let := Fintype.ofEquiv β e.symm
    rw [kick_iso G _ _ (RegPi α A) (RegPi α B) _ (fun a i => f (a i))
      (e.symm.arrowCongr (Equiv.refl _)) (e.symm.arrowCongr (Equiv.refl _))
      (fun _ _ => rfl) (fun _ => rfl)]
    rw [ih, Fintype.card_congr e]
  · rw [show (fun a i => f (a i) : (PEmpty → A ()) → PEmpty → B ()) = 0
        from funext fun _ => funext fun i => i.elim, kick_zero]
    simp
  · intro α _ ih
    rw [kick_iso G _ _ (A ×ₑ RegPi α A) (B ×ₑ RegPi α B)
        _ (fun a => (f a.1,fun i => f (a.2 i)))
        Equiv.piOptionEquivProd Equiv.piOptionEquivProd
        (fun _ _ => rfl) (fun _ => rfl),
      kick_prod G A B (RegPi α A) (RegPi α B) f (fun a i => f (a i)),
      ih, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    ring

end OAI.NumberTheory.BSD.RADCOM.BookData
