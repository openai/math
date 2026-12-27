module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Draft.Ready.Receipt

/-! # Uniformizing archimedean starts; ordinary concentration -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory P2 P3 P4 BSD.Bound Log SharedCat

variable {α : Type} {b : Budget α}
open P3.Odd Twist

namespace Uniform

variable {d : OTb b Unit}

lemma zero : Uniform (0 : OTb b Unit) := by
  refine fun _ => ⟨0,0,?_⟩
  change (0 : Pole) = Backdrop.atDepth 0 0
  simp [Backdrop.atDepth, Backdrop.pole, show Backdrop.vals 0 = 0 from rfl]

lemma add_arch (h : Uniform d) (n : Ctrl b.u ℝ) :
    Uniform (d + heft _ () n) := by
  intro i
  obtain ⟨a,s,w⟩ := h i
  refine ⟨a,s-n i,?_⟩
  simp only [heft_eq, pole_add, Pi.add_apply, pole_unary_eq,
    Ctrl.add_apply, w, heftPole_apply, Backdrop.atDepth, sub_smul]
  abel

lemma add_prime (h : Uniform d) (p : Nat.Primes) (n : Ctrl b.u ℝ) :
    Uniform (d + unary () (heftPole _ (.finite p) n)) := by
  intro i
  obtain ⟨a,s,w⟩ := h i
  refine ⟨a.pin p (n i),s,?_⟩
  simp only [pole_add, Pi.add_apply, pole_unary_eq, Ctrl.add_apply, w, heftPole_apply,
    Backdrop.atDepth, Backdrop.pin_pole]
  abel


private lemma alter (a : Backdrop) (s : ℝ) (p : PinBatch b.u) (i : α)
    (t : Finset (Fin (p.n i))) (r : ℝ) :
    ∃ a' : Backdrop, a.atDepth s - r • p.mask i t = a'.atDepth s := by
  induction t using Finset.induction_on with
  | empty => exact ⟨a,by simp [PinBatch.mask]⟩
  | @insert j t e ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨g.pin (p.prime _ j) (-r),?_⟩
    rw [PinBatch.mask, Finset.sum_insert e, add_comm, smul_add, ← sub_sub,
      ← PinBatch.mask, hg]
    simp only [Backdrop.atDepth, Backdrop.pin_pole, PinBatch.place, neg_smul]
    abel

lemma fan {f : Fringe b} {A N} (F : f.Fan () A N d) (h : Uniform d) :
    Uniform N := by
  intro i
  obtain ⟨a,s,w⟩ := h (f.drop i)
  obtain ⟨g,k⟩ := alter a s f.pins i.1 {i.2}ᶜ (f.depth i.1)
  refine ⟨g,s,?_⟩
  rw [show N = f.up d - unary () f.rest from eq_sub_of_add_eq F.up_eq.symm,
    pole_sub, Pi.sub_apply, pole_unary_eq]
  change d.pole () _ - _ = _
  rw [w]
  exact k
end Uniform

namespace Porch

private lemma unary_pole (d : OTb b Unit) :
    unary () (d.pole ()) = d := by ext <;> simp

theorem two_soff (p : Nat.Primes) (n : Ctrl b.u ℝ) (s : Cut (Ctrl b.u ℝ)) :
    apart (heftPole _ (.infinite ratInf) s.val) (heftPole _ (.finite p) n) := by
  intro i x
  simp only [heftPole_apply, Pole.smul_apply]
  cases x with
  | inr => left; simp
  | inl =>
    rw [Pole.atBase_inl]
    split
    · right
      rw [Pole.atBase_inl, ite_eq_right, mul_zero]
      grind
    · left; rw [mul_zero]

/-- Raise the twist to start at a uniform depth at infinity; use a longer
uniform window there. Can further move off infinity to a uniform-places
twist at prescribed width. -/
theorem roof (d : OTb b Unit) (s : Cut (Ctrl b.u ℝ)) :
    ∃ t : Cut (Ctrl b.u ℝ), s ≤ t ∧
    ∃ j : Cut (Ctrl b.u Pole),
      iarch () s + unaryCut () j ≤ iarch () t ∧
      ∀ w : Ctrl b.u ℝ,
        ∃ y : OTb b Unit, Uniform y ∧ y.width () = w ∧
        ∃ g h : Cut (Ctrl b.u Pole),
          d + (unaryCut () j).val + (unaryCut () g).val = y + (unaryCut () h).val ∧
          apart (heftPole _ (.infinite ratInf) t.val) g.val ∧
          apart (heftPole _ (.infinite ratInf) t.val) h.val := by
  obtain ⟨a₀, ha, bd⟩ := (d.pole ()).controlled.pole_bound
  let a : Ctrl b.u ℝ := ⟨a₀,ha⟩
  have n : 0 ≤ a := fun i => (bd i).nonneg
  let u : Cut (Ctrl b.u ℝ) := ⟨_,add_nonneg n n⟩
  let e := heftPole b.u (.infinite ratInf)
  let j : Cut (Ctrl b.u Pole) := ⟨e u.val ⊓ (e a - d.pole ())⁺,
    le_inf (map_nonneg _ u.2) (posPart_nonneg _)⟩
  refine ⟨s+u, le_add_of_nonneg_right u.2, j,?_,fun w => ?_⟩
  · rw [iarch_add]
    gcongr
    rw [iarch_eq]
    exact (unaryHom ()).monotone' inf_le_left
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let y := 0 + heft _ () a + unary () (heftPole _ (.finite p) (w-a))
  let δ := y - (d + (unaryCut () j).val)
  have ap : apart (e (s+u).val) (δ.pole ()) := by
    intro i x
    refine or_iff_not_imp_left.mpr fun nz => ?_
    have hv : Pole.atBase (.infinite ratInf) x = 1 := by
      simp only [e,heftPole_apply,Pole.smul_apply] at nz
      rw [Pole.atBase_apply] at *
      split <;> simp_all
    have hy := (two_soff p (w-a) (s+u) i x).resolve_left nz
    unfold δ y
    simp only [zero_add, pole_sub, pole_add, heft_eq, Pi.sub_apply, Pi.add_apply,
      unaryCut, pole_unary_eq, Ctrl.sub_apply, Ctrl.add_apply,
      Pole.sub_apply, Pole.add_apply,hy]
    have hz : - a i ≤ d.pole () i x ∧ d.pole () i x ≤ a i := abs_le.mp ((bd i).depth x)
    simp only [j,u,e,heftPole_apply,Pole.smul_apply,hv,mul_one,
      Ctrl.inf_apply,Pole.inf_apply,posPart_def,Ctrl.sup_apply,Ctrl.sub_apply,
      Ctrl.add_apply,Ctrl.zero_apply,Pole.sup_apply,Pole.sub_apply,Pole.zero_apply]
    rw [max_eq_left (sub_nonneg.mpr hz.2), min_eq_right (by linarith [hz.1])]
    abel
  refine ⟨y,(Uniform.zero.add_arch a).add_prime p _,by simp [y],
    ⟨_,posPart_nonneg (δ.pole ())⟩,⟨_,negPart_nonneg (δ.pole ())⟩,?_,?_,?_⟩
  · rw [← eq_sub_iff_add_eq]
    simp only [unaryCut]
    rw [add_sub_assoc,← neg_sub, ← unary_sub,posPart_sub_negPart, unary_pole]
    unfold δ
    abel
  · intro i x
    exact (ap i x).imp_right fun h => by simp [posPart_def,h]
  · intro i x
    exact (ap i x).imp_right fun h => by simp [negPart_def,h]

/-- For the short-width prefix test. -/
theorem shed (d : OTb b Unit) (hw : 0 ≤ d.width ()) (h : Uniform d)
    (s : Cut (Ctrl b.u ℝ)) :
    ∃ y : OTb b Unit, Uniform y ∧ y.width () = s.val ∧
      ∃ g : Cut (Ctrl b.u Pole), d + (iarch () s).val = y + (unaryCut () g).val ∧
      apart (heftPole _ (.infinite ratInf) s.val) g.val := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine ⟨_,(h.add_arch s).add_prime p (-d.width ()),by simp,
    ⟨_,map_nonneg _ hw⟩, ?_,two_soff p _ s⟩
  simp [iarch_eq,unaryCut]

end BSD.P5.Windfall.Porch
end

/-! # Concentration in the ordinary model -/

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory P2 P3 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log SharedCat

variable {α : Type} {b : Budget α} {C : Context} {P : Primary}
variable {c c' : α → ℝ} {B : α → AxBlock ℝ Unit}
variable {d : OTb b.loose Unit} {s : Cut (Ctrl b.loose.u ℝ)}

open QSlot Limits
open scoped Cut

namespace Lamp

variable {D : Type 1} [Category.{0} D] [Preadditive D] {X : Sh Unit (OTb b Unit) (Obj D)}
variable {r : Cut (Ctrl b.u ℝ)} (l : Lamp b X r.val) {d : OTb b Unit}
include l

lemma uniform (h : Uniform d) (hw : 0 ≤ d.width ())
    (short : ∀ y : OTb b Unit, Uniform y → y.width () = r.val →
      Epi ((Γmap (π X [iarch () r])).app y)) : Concentrated X d := by
  obtain ⟨y,hy,wy,g,eq,a⟩ := Porch.shed d hw h r
  let e := d + (iarch () r).val
  have k : y ≤ e := (le_add_of_nonneg_right (unaryCut () g).prop).trans eq.ge
  have i : IsIso ((Γ (QSlot X [iarch () r])).map (homOfLE k)) := by
    rw [iarch_eq,archMark_eq]
    exact l.rise_disjoint _ g a eq.symm
  have := short y hy wy
  have ce : Concentrated X e := l.conc (by simp [e,iarch_eq]; exact hw)
  have ee : Epi ((Γmap (π X [iarch () r])).app e) := by
    have : Epi ((Γ X).map (homOfLE k) ≫ (Γmap (π X [iarch () r])).app e) := by
      rw [NatTrans.naturality]; infer_instance
    exact epi_of_epi ((Γ X).map (homOfLE k)) _
  simpa [e] using l.focuses ce ee

end Lamp


lemma slate_poly {s : Cut (Ctrl b.loose.u ℝ)} (h : Slate c s.val) :
    Poly b.loose.u (fun i => s.val i / Real.exp (c i)) := by
  obtain ⟨r,h⟩ := h
  exact (Poly.const _ r).of_le' fun i => by
    rw [abs_of_nonneg (div_nonneg (s.2 i) (Real.exp_pos _).le)]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (h i)

namespace Draft

variable (u : Draft C P b B () c)

lemma margin_rent : u.margin = fun _ => u.rent := funext fun _ => u.margin_x

lemma wide : u.Wide d ↔ u.rent ≤ d.width () := by
  rw [Wide, margin_rent]
  exact Lamp.wide

lemma lamp_X : Lamp b.loose u.X u.rent :=
  ⟨C.model.isPMat u.valid, by rw [← margin_rent]; exact u.frameX⟩

lemma lamp_blank : Lamp b.loose u.blank 0 :=
  ⟨C.model.isPMat u.blankValid,u.frameBlank⟩

lemma lamp_ink : Lamp b.loose u.ink.Y 0 :=
  ⟨u.ink_pmat,u.ink_frame⟩

abbrev ticket : Cut (Ctrl b.loose.u ℝ) := ⟨u.rent,u.rent_nonneg⟩

lemma slate : Slate c u.rent := .mult ..

lemma ready_ticket (room : ∀ i, Roomy C (B i) 1)
    (h : Uniform d) (w : d.width () = u.rent) :
    u.Ready d (u.ticket + u.ticket) :=
  ⟨room,h,u.lamp_X.conc w.ge,u.rent_nonneg.trans w.ge,add_le_add w.le u.charge_le_rent⟩

theorem focus (room : ∀ i, Roomy C (B i) 1)
    (h : Uniform d) (hw : 0 ≤ d.width ()) : Concentrated u.X d := by
  refine Lamp.uniform (r := u.ticket) u.lamp_X h hw (fun y hy wy => ?_)
  obtain ⟨r,hr⟩ := (u.ready_ticket room hy wy).plain wy
  have pre := r.pre u.ticket le_self_add wy.ge
  have ep : IsSplitEpi (u.tear y (show u.ticket ≤ u.ticket+u.ticket from le_self_add)) :=
    u.lamp_blank.snip (iarch_mono () le_self_add) y _
  have : Epi (r.get ≫ u.post y u.ticket) := by
    rw [pre,hr]
    rw [map_one,map_one]
    exact inferInstanceAs (Epi (𝟙 _ ≫ u.tear y _))
  have : Epi (u.post y u.ticket) := epi_of_epi r.get _
  let e := (Γiso (u.exitIso u.ticket (slate_poly u.slate))).app y
  rw [← Category.comp_id ((Γmap _).app y), ← e.hom_inv_id, ← Category.assoc]
  exact inferInstanceAs (Epi (u.post _ _ ≫ e.inv))

end BSD.P5.Windfall.Draft
end
end OAI.NumberTheory.BirchSwinnertonDyer
