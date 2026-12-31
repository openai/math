module

public import OAI.NumberTheory.Langlands.ED.EDWalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Module.Injective

/-!
# Existence of transport

Over an algebraically closed field any two points on a space with only
constant global functions admit a walk. Use the Picard group with two
framings, and split off the group of units of the field.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG QC Line

public lemma baer_pid {R : Type*} {M : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]
    (h : ∀ (r : R), r ≠ 0 → ∀ m : M, ∃ y, r • y = m) :
    Module.Baer R M := by
  intro I g
  obtain ⟨r, rfl⟩ := Submodule.IsPrincipal.principal I
  let a : (R ∙ r) := ⟨r, Submodule.mem_span_singleton_self _⟩
  obtain ⟨m, hm⟩ : ∃ m, r • m = g a := by
    by_cases hr : r = 0
    · exact ⟨0, by rw [smul_zero, show a = 0 from Subtype.ext hr, map_zero]⟩
    · exact h _ hr _
  refine ⟨LinearMap.toSpanSingleton _ _ m, ?_⟩
  intro x hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx
  change (b * r) • m = g (b • a)
  rw [mul_smul, hm, map_smul]

variable {k : Type} [Field k]

lemma root_nat [IsAlgClosed k] {n : ℕ} (hn : 0 < n) (x : kˣ) : ∃ y : kˣ, y ^ n = x := by
  obtain ⟨y, h⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) hn
  have hy : y ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at h; exact x.ne_zero h.symm
  exact ⟨Units.mk0 y hy, Units.ext h⟩

lemma split_units [IsAlgClosed k] {G : Type*} [CommGroup G]
    (f : kˣ →* G) (hf : Function.Injective f) :
    ∃ g : G →* kˣ, ∀ a, g (f a) = a := by
  have h : Module.Baer ℤ (Additive kˣ) := by
    apply baer_pid
    intro r hr m
    change ∃ a : kˣ, a ^ r = m.toMul
    cases r with
    | ofNat n => exact root_nat (Nat.pos_of_ne_zero (fun h : n = 0 => hr (congrArg Int.ofNat h))) _
    | negSucc n =>
      obtain ⟨y, hy⟩ := root_nat (Nat.succ_pos n) m.toMul⁻¹
      exact ⟨y, by rw [zpow_negSucc, hy, inv_inv]⟩
  obtain ⟨g, hg⟩ := h.extension_property_addMonoidHom (MonoidHom.toAdditive f) hf
    (AddMonoidHom.id _)
  exact ⟨MonoidHom.toAdditive.symm g, fun a => DFunLike.congr_fun hg (Additive.ofMul a)⟩

namespace PairFrames

variable {X : Space k} (x y : X (Base k))

structure Obj where
  line : Line X
  e : line.Frame x
  d : line.Frame y

variable {x y}

def Eqv (a b : Obj x y) : Prop :=
  ∃ i : a.line.sheaf ≅ b.line.sheaf, a.e.To b.e i.hom ∧ a.d.To b.d i.hom

def setoid : Setoid (Obj x y) where
  r := Eqv
  iseqv := ⟨fun _ => ⟨Iso.refl _, rfl, rfl⟩, fun ⟨i, h, g⟩ => ⟨i.symm, h.inv, g.inv⟩,
    fun ⟨i, h, g⟩ ⟨j, a, b⟩ => ⟨i ≪≫ j, h.comp a, g.comp b⟩⟩

def G (x y : X (Base k)) := Quotient (setoid (x := x) (y := y))

def cls (a : Obj x y) : G x y := Quotient.mk _ a

lemma cls_eq {a b : Obj x y} : cls a = cls b ↔ Eqv a b :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

instance : One (G x y) := ⟨cls ⟨Line.one _, Frame.one x, Frame.one y⟩⟩

def mul (a b : Obj x y) : Obj x y :=
  ⟨_, a.e.mul b.e, a.d.mul b.d⟩

instance : Mul (G x y) :=
  ⟨Quotient.map₂ mul (fun _ _ ⟨i, h, k⟩ _ _ ⟨j, g, l⟩ =>
    ⟨tensorIso i j, h.mul g, k.mul l⟩)⟩

lemma exists_inv (a : G x y) : ∃ b, b * a = 1 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    exact ⟨cls ⟨_, a.e.dual, a.d.dual⟩,
      Quotient.sound ⟨a.line.evalIso, Frame.To.eval _, Frame.To.eval _⟩⟩

instance : CommGroup (G x y) where
  one_mul := fun a => Quotient.inductionOn a (fun _ =>
    Quotient.sound ⟨tensorLid _, Frame.To.lid _, Frame.To.lid _⟩)
  mul_one := fun a => Quotient.inductionOn a (fun _ =>
    Quotient.sound ⟨tensorRid _, Frame.To.rid _, Frame.To.rid _⟩)

  mul_comm a b := Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound ⟨tensorComm .., Frame.To.comm .., Frame.To.comm ..⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    Quotient.sound ⟨tensorAssoc .., Frame.To.assoc .., Frame.To.assoc ..⟩
  inv a := (exists_inv a).choose
  inv_mul_cancel a := (exists_inv a).choose_spec

def val {L : Line X} (e : L.Frame x) (d : L.Frame y) : G x y := cls ⟨_, e, d⟩

lemma injective_val (h : Constants X) {L : Line X} (e : L.Frame x) :
    Function.Injective (val (y := y) e) := by
  intro d d' he
  obtain ⟨i, hi, hd⟩ := cls_eq.mp he
  have hi' := h.id_of_to hi
  rw [hi'] at hd
  exact Frame.ext _ _ hd.vec

def unit (a : kˣ) : G x y := val (Frame.one x) ((Frame.one y).scale a)

lemma unit_mul {L : Line X} (e : L.Frame x) (d : L.Frame y) (a : kˣ) :
    unit a * val e d = val e (d.scale a) := by
  refine Quotient.sound ⟨tensorLid _, Frame.To.lid _, ?_⟩
  change (((Frame.one y).scale a).mul d).To (d.scale a) _
  rw [Frame.To, Frame.vec_mul, Frame.vec_scale, Frame.vec_one,
    tensorLid_hom_tmul, Frame.vec_scale]
  simp

def inclusion (x y : X (Base k)) : kˣ →* G x y where
  toFun := unit
  map_one' := by unfold unit; rw [Frame.scale_one]; rfl
  map_mul' a b := by
    change val _ _ = unit _ * val _ _
    rw [unit_mul]
    congr 1
    exact Frame.ext _ _ (by simp)

lemma injective_inclusion (h : Constants X) : Function.Injective (inclusion x y) := by
  intro a b he
  change val _ _ = val _ _ at he
  have hh := congrArg ((Frame.one y).ratio) (injective_val h _ he)
  simpa using hh

end PairFrames

public theorem exists_walk [IsAlgClosed k] {X : Space k} (h : Constants X)
    (x y : X (Base k)) : ∃ p : Walk x, p.pt = y := by
  obtain ⟨g, hg⟩ := split_units (PairFrames.inclusion x y) (PairFrames.injective_inclusion h)
  change ∀ a, g (PairFrames.unit a) = a at hg
  have aux (L : Line X) (e : L.Frame x) : ∃! d, g (PairFrames.val e d) = 1 := by
    obtain ⟨d⟩ := Frame.nonempty L y
    refine ⟨d.scale (g (PairFrames.val e d))⁻¹, ?_, ?_⟩
    · dsimp only; rw [← PairFrames.unit_mul, map_mul, hg, inv_mul_cancel]
    · intro c hc
      rw [← Frame.scale_ratio d c] at hc ⊢
      rw [← PairFrames.unit_mul, map_mul, hg] at hc
      rw [eq_inv_of_mul_eq_one_left hc]
  choose go hg1 hg2 using aux
  refine ⟨⟨y, @go, ?_, ?_, ?_⟩, rfl⟩
  · exact (hg2 _ _ _ (map_one g)).symm
  · intro L M e d
    symm
    apply hg2
    change g (PairFrames.val e _ * PairFrames.val d _) = _
    rw [map_mul, hg1, hg1, one_mul]
  · intro L M e d i hi
    have he : (go L e).transport i = go M d := by
      apply hg2
      rw [← hg1 L e]
      symm
      apply congrArg g
      exact Quotient.sound ⟨i, hi, Frame.To.transport ..⟩
    rw [← he]; exact Frame.To.transport ..

end OAI.NumberTheory.Langlands.ED
