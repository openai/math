module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Comparisons for interpolation

Compare a leg cut with an inner (resp. outer) seam dividing it (resp.
divisible by it). The seam approximation diagnoses whether restriction
is injective or surjective.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sep
open P2 SharedCat QSlot

variable {I T C : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C] [Abelian C]
  {X : Sh I T C} {p q : Cut T} {d : T}


private theorem slide_zero₁ {F : T ⥤ C}
    (h : Sat.Slides F ((p:T)-q) q) (hz : IsZero (F.obj (d-q))) :
    inc F p d = 0 := by
  have e : d - p + ((p:T)-q) ≤ d - q := by rw [← add_sub_assoc, sub_add_cancel]
  exact (h.inverted.right_app e (sub_add_cancel ..).le).symm.trans
    (by rw [hz.eq_of_tgt (h.sat.app _ _ e) 0, zero_comp])

private theorem slide_zero₂ {F : T ⥤ C}
    (h : Sat.Slides F ((q:T)-p) p) (hz : IsZero (F.obj (d-q))) :
    inc F q (d-p) = 0 := by
  have e : d-p-q+p ≤ d-q := by apply le_of_eq; abel
  have e' : d-q + ((q:T)-p) ≤ d-p := by rw [← add_sub_assoc, sub_add_cancel]
  exact (h.inverted.left_app e e').symm.trans (by rw [hz.eq_of_src (h.sat.app _ _ e') 0, Limits.comp_zero])


/-- Lower comparison with a divisor. -/
theorem mono_test (rp : Reg X p)
    (h : Sat.Slides X ((p:T)-q) q) (lower : ((RΓ X).obj (d-q)).IsGE 1) :
    Mono ((Γmap (π X [p])).app d) :=
  (rp.exact_sections d).mono_iff.mpr
    (slide_zero₁ (F := Γ X) (h.map _) (Γ_zero_iff.mpr lower))

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Upper comparison with a multiple with concentrated slot. -/
theorem concentrated_test (rq : Reg X q)
    (h : Sat.Slides X ((q:T)-p) p) (upper : Concentrated X (d-q))
    (conc : Concentrated (QSlot X [q]) (d-p)) :
    Concentrated X (d-p) := by
  rw [concentrated_iff, Kle_iff]
  intro i hi
  -- LES at d-p: incoming q factors through d-q;
  -- outgoing has zero target.
  have z := slide_zero₂ (h.map
    ((cech I).cochainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ i))
    (upper.isZero i hi.ne')
  exact ((rq.ses.mapRΓ.app (d-p)).exact₂ i).isZero_iff.mpr
    ⟨z, (conc.isZero i hi.ne').eq_of_tgt _ _⟩



/-! ## Detecting the doubled-slot kernel -/

open scoped Cut
variable {r : Cut T}

omit [LinearOrder I] in
private theorem correct
    (hr : UnitCut (QSlot X [p]) r)
    (hq : UnitCut (QSlot X [r]) q)
    (surj : IsSplitEpi ((Γmap (π X [p])).app (d-r)))
    (det : Mono ((Γmap (π X [r])).app (d-q))) :
    ∃ t : (Γ X).obj (d-q) ⟶ (Γ X).obj d, Mono t ∧
      t ≫ (Γmap (π X [p])).app d = 0 := by
  let u := Γmap (π X [p])
  let v := Γmap (π X [r])
  let U := Γ (QSlot X [p])
  let V := Γ (QSlot X [r])
  have : IsIso (inc U r d) := (hr.map _).inc_iso d
  obtain ⟨⟨⟨s, hs⟩⟩⟩ := surj
  let f := inc (Γ X) q d
  let c := f ≫ u.app d ≫ inv (inc U r d) ≫ s
  refine ⟨f - c ≫ inc (Γ X) r d, ?_, ?_⟩

  · have ez : inc (Γ X) r d ≫ v.app d = 0 :=
      Γmap_π_kills X [r] d r (by simp)
    have e : f ≫ v.app d = v.app _ ≫ inc V q d := v.naturality _
    have : IsIso (inc V q d) := (hq.map _).inc_iso d
    change Mono (v.app _) at det
    have : Mono ((f - c ≫ inc (Γ X) r d) ≫ v.app d) := by
      rw [Preadditive.sub_comp, Category.assoc, ez, comp_zero, sub_zero, e]
      infer_instance
    exact mono_of_mono _ (v.app d)
  · have e : inc (Γ X) r d ≫ u.app d = u.app _ ≫ inc U r d := u.naturality _
    change _ ≫ u.app d = 0
    change s ≫ u.app _ = _ at hs
    rw [Preadditive.sub_comp, Category.assoc, e]
    dsimp only [c]
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc s, hs,
      Category.id_comp, IsIso.inv_hom_id, Category.comp_id, sub_self]


/-- Embed sections into a leg's doubled-slot kernel.
Here `p` will be the leg cut; `q`,`r` disjoint pins. We shift by `q` and
correct the incoming sections by multiples of `r` so their restrictions to
`p` vanish. They remain detected on the doubled leg. -/
theorem kernel_embed
    (reg : Reg X p)
    (hr : UnitCut (QSlot X [p]) r)
    (hu : UnitCut (QSlot X [p]) q)
    (hq : UnitCut (QSlot X [r]) q)
    (surj : IsSplitEpi ((Γmap (π X [p])).app (d-r)))
    (det : Mono ((Γmap (π X [r])).app (d-q)))
    (inj : Mono ((Γmap (π X [p+p])).app d)) :
    ∃ a : (Γ X).obj (d-q) ⟶ (Γ (QSlot X [p])).obj (d-q-p), Mono a := by
  obtain ⟨t,ht,tz⟩ := correct hr hq surj det
  let f := (tail X p p).asNat'
  let g := shrink X (show p ≤ p+p from le_add_self)
  have ses : IsSES f g := reg.ses_tail_shrink p
  have := ses.mono
  have ex := ses.exact_Γ d
  have ez : (t ≫ (Γmap (π X [p+p])).app d) ≫ (Γmap g).app d = 0 := by
    rw [Category.assoc, ← NatTrans.comp_app, ← Γmap_comp]
    dsimp only [g,shrink]
    rw [π_res,tz]
  have : Mono ((ex.lift _ ez) ≫ (Γmap f).app d) := by
    rw [ExactPair.lift_f]; infer_instance
  have : Mono (ex.lift _ ez) := mono_of_mono _ ((Γmap f).app d)

  rw [sub_right_comm d]
  let a : (Γ X).obj (d-q) ⟶ (Γ (QSlot X [p])).obj (d-p) := ex.lift _ ez
  have : Mono a := this
  have : IsIso (inc (Γ (QSlot X [p])) q (d-p)) :=
    (hu.map _).inc_iso _
  exact ⟨a ≫ inv (inc (Γ (QSlot X [p])) q (d-p)), inferInstance⟩


end BSD.P4.Sep

/-! ## Two disjoint archimedean pins -/

namespace BSD.P4.Sep
open P2


open Module NumberField NumberField.InfinitePlace


open Polynomial in
private theorem two_arch : ∃ (F : Level) (a b : IPlace F), a ≠ b := by
  let p := cyclotomic 5 ℚ
  have hp : Irreducible p := cyclotomic.irreducible_rat (by norm_num)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero Qbar p hp.degree_pos.ne'
  obtain ⟨F,hF⟩ := Level.exists_mem x
  let y : F := ⟨x,hF⟩
  have hy : aeval y p = 0 := by
    apply_fun F.toIntermediateField.val
    · rw [map_zero, ← aeval_algHom_apply]
      exact hx
    · exact F.toIntermediateField.val.injective
  have l := minpoly.natDegree_le (A := ℚ) y
  rw [← minpoly.eq_of_irreducible_of_monic hp hy (cyclotomic.monic ..)] at l
  unfold p at l
  rw [natDegree_cyclotomic, Nat.totient_prime (by decide)] at l
  suffices 1 < Fintype.card (InfinitePlace F) by
    obtain ⟨a,b,h⟩ := Fintype.one_lt_card_iff.mp this
    exact ⟨F, _, _, Places.arch.symm.injective.ne h⟩
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
  have := card_add_two_mul_card_eq_rank F
  omega

private theorem arch_place (F : Level) (v : IPlace F)
    (x : Label) (h : Pole.H x = 0) :
    (Cell.place F (.infinite v)).pole x = 0 := by
  cases x with
  | inr y => simp
  | inl y =>
    rw [Cell.place_pole_inl, _root_.ite_eq_right]
    intro he
    rw [Pole.H, Pole.atBase_inl, _root_.ite_eq_left] at h
    · exact one_ne_zero h
    rw [← y.below F, he]
    rfl


open SharedCat

@[expose] def ArchPin (p : Cut Pole) (d : ℝ) : Prop :=
  p.val.width = d ∧ ∀ x, Pole.H x = 0 → p.val x = 0

private theorem rescale (F : Level) (v : IPlace F) {d : ℝ} (hd : 0 ≤ d) :
    ∃ p, ArchPin p d ∧ ∀ x, (Cell.place F (.infinite v)).pole x = 0 → p.val x = 0 := by
  let e := Cell.place F (.infinite v)
  have hp := Pole.width_pos e.pole_pos
  let p : Cut Pole := ⟨(d / e.pole.width) • e.pole,
    smul_nonneg (div_nonneg hd hp.le) e.pole_pos.le⟩
  have hx x (h : e.pole x = 0) : p.val x = 0 := by
    change _ * e.pole x = _
    rw [h, mul_zero]
  exact ⟨p, ⟨(Pole.width_smul ..).trans (div_mul_cancel₀ _ hp.ne'),
    fun x h => hx x (arch_place F v x h)⟩, hx⟩

theorem arch_pins {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ p q, ArchPin p d ∧ ArchPin q e ∧ ∀ x, p.val x = 0 ∨ q.val x = 0 := by
  obtain ⟨F,a,b,h⟩ := two_arch
  obtain ⟨p,hp,hap⟩ := rescale F a hd
  obtain ⟨q,hq,hbq⟩ := rescale F b he
  refine ⟨p,q,hp,hq,fun x => Or.imp (hap x) (hbq x) ?_⟩
  cases x with
  | inr x => simp
  | inl x =>
    rw [Cell.place_pole_inl, Cell.place_pole_inl]
    grind

end BSD.P4.Sep

end OAI.NumberTheory.BirchSwinnertonDyer
