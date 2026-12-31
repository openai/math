module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Coffee
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Apron
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PlayChord
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TraceWeft

/-!
# A patch transfer criterion for a coffee
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Studio DC Fabric

section
variable {R : Type} [Ring R]

private lemma zero_inj {A B : DC R} (f : A ⟶d B)
    (h : Injective f.f) (p : B.Nonneg) : Injective (f.H 0) := by
  rintro x y eq
  obtain ⟨x,rfl⟩ := A.mkH_surjective _ x
  obtain ⟨y,rfl⟩ := A.mkH_surjective _ y
  rw [Hom.H_mkH,Hom.H_mkH] at eq
  exact congrArg _ (Subtype.ext (h (congrArg Subtype.val (p.inj eq))))

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {A B C : Fabric R D} {s t : D}

private lemma via_peek {f : A.Op B ∅ 0} {g : B.Op C ∅ s} {i : A.Op C ∅ t}
    (h : (g.putR f).Matches i) (le : t ≤ s) (d)
    (inj : Injective (i.map (le_refl (d+t))).f) : Injective (f.diag d).f := by
  have w : d+t ≤ d+s := add_le_add le_rfl le
  have m := C.monic_empty (sub_nonneg.mpr w)
  intro x y eq
  refine inj (m.inj_of w (by apply le_of_eq; abel) ?_)
  rw [Op.post_apply,Op.post_apply, ← h.map le_rfl, Op.putR_map,
    Hom.comp_f, LinearMap.comp_apply,LinearMap.comp_apply,eq]

end

open Studio ENV Filter Function
open Real (log exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}
variable {p : ℕ} [Fact p.Prime] {X : Warp E.R (Paint K)} {T : ENV.Staff X Unit}
    {L : Shader p Unit} (O : Coat L T)

variable {O} {S : Finset (Place ℚ)} {k : ℝ}
variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {q : Floor K}

lemma plum (receipt : Pixel.ReceiptAPI K) [HaveSpray]
    (b : Budget O k) (crew : O.Crew (Shader.square ℚ p 1) S)
    (sf : Armor.Safe p S)
    (base : Clad p q 0 X)
    (bulb : ∀ x c, 0 ≤ c → Clad p q (hem x (k*c)) (T.patch x c 0)) :
    Coffee O q S k where
  safe := sf
  crew := crew
  chord m := (base.weft m).chord receipt
  silk x _ n m := ((bulb x _ n).weft m).chord receipt
  budget := b
  prime := Fact.out (p:=p.Prime)
  pos := b.pos
  base := base
  bulb x _ n := bulb x _ n
  climb x a c n le d m := by
    refine zero_inj ((((⟨p,X,T⟩ : Day K E).ascend x a c ∅).op m).diag d) ?_
      (((bulb x _ (n.trans le)).woven m).pos.slot _ d)
    rw [Day.ascend,Warp.CoOp.cut_op,Op.cut,Op.restrict_refl]
    exact via_peek (crew.raise x (shift_plus le) m) (due_mono_plus b.active crew.pos x n le _) _
      (((crew.ok x a 0).good m).peek_inj d)

lemma pot (receipt : Pixel.ReceiptAPI K)
    (b : Budget O k) (base : Clad p q 0 X)
    (x c) (n : 0 ≤ c)
    (m : (T.patch x c 0).Merit p (((q.P.bed q.b).bump x
      (max 0 ((q.P.bed q.b).shift (O.due x c 0 1) x)))))
    (tr : X.Traces (T.patch x c 0))
    (pol : ∀ m, ((T.patch x c 0).F m).Polished) :
    Clad p q (hem x (k*c)) (T.patch x c 0) := by
  refine apron m (fun i => (tr i).weft receipt (base.weft i)) pol ?_
  refine max_le (mul_nonneg b.pos.le n) ?_
  rw [Coat.due, Packets.bed_timer_shift]
  exact b.single n

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
