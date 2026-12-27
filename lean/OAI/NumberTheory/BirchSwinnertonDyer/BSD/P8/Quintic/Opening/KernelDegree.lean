module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate

/-!
# Degree using the geometric kernel
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory AV

variable {K : Type} [Field K]

local notation "o" => AlgebraicClosure K

abbrev deg {X Y : GS K} (f : X ⟶ Y) := Nat.card (f.onPts o).ker
abbrev up {X Y : GS K} (f : X ⟶ Y) := Function.Surjective (f.onPts o)

lemma divide {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : AddSubgroup G) (f : G →+ H) (h : f.ker ≤ T) :
    Nat.card T = Nat.card f.ker * Nat.card (T.map f) := by
  simpa [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker] using
    (AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le h).symm

lemma chain {X Y Z : GS K} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : up f) :
    deg (f ≫ g) = deg f * deg g := by
  change Nat.card ((g.onPts o).ker.comap (f.onPts o)) = _
  rw [divide _ (f.onPts o), AddSubgroup.map_comap_eq_self_of_surjective hf]
  intro x hx
  change g.onPts o (f.onPts o x) = 0
  rw [show f.onPts o x = 0 from hx,map_zero]

lemma tail_iso {X Y Z : GS K} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    deg (f ≫ g) = deg f := by
  unfold deg
  have eq : ((f ≫ g).onPts o).ker = (f.onPts o).ker := by
    ext
    apply map_eq_zero_iff (g.onPts o)
    apply Function.LeftInverse.injective (g := (inv g).onPts o)
    intro x
    change (g ≫ inv g).onPts o x = _
    rw [IsIso.hom_inv_id]
    rfl
  rw [eq]

variable [CharZero K] {A B : AV K}

lemma rises {f : A.Hom B} (h : f.IsIsogeny) : up f := by
  obtain ⟨n,hn,g,_,e⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  intro x
  obtain ⟨y,rfl⟩ := B.surjective_nsmul _ n x
  refine ⟨g.onPts o y,?_⟩
  change (g ≫ f).onPts o y = _
  rw [e]
  rfl

omit [CharZero K] in
private lemma killed {n : ℕ} {f : A.Hom B} {g : B.Hom A} (e : f ≫ g = n • 𝟙 _)
    (x : (f.onPts o).ker) : n • x.val = 0 := by
  change (n • 𝟙 A.toGS).onPts o _ = 0
  rw [←e]
  change g.onPts o (f.onPts o x.val) = 0
  rw [show f.onPts o x.val = 0 from x.2,map_zero]

lemma small {f : A.Hom B} (h : f.IsIsogeny) : Finite (f.onPts o).ker := by
  obtain ⟨n,hn,g,e,_⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  exact Finite.of_injective (fun x => (⟨_,killed e x⟩ : ntors _ n))
    fun _ _ t => Subtype.ext (congrArg (fun z : ntors _ n => z.val) t)

local notation "q" => algebraMap K o

lemma flip_degree {f : A.Hom B} (h : f.IsIsogeny) : deg (dualHom f) = deg f := by
  have := small h
  have sur := rises h
  obtain ⟨n,hn,g,e,e'⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  -- A[n] → B[n] → ker f → 0.
  let r : ntors (B.pts o) n →+ (f.onPts o).ker :=
    ((g.onPts o).comp (ntors _ n).subtype).codRestrict _ fun y => by
      change (g ≫ f).onPts o y = 0
      rw [e']
      exact y.2
  let l := ntors.map n (f.onPts o)
  have ex : Function.Exact l r := by
    intro y
    rw [Subtype.ext_iff]
    change g.onPts o y.val = 0 ↔ _
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := sur y
      rw [←hx] at hy
      change (f ≫ g).onPts o x = 0 at hy
      rw [e] at hy
      exact ⟨⟨x,hy⟩,Subtype.ext hx⟩
    · rintro ⟨x,rfl⟩
      change (f ≫ g).onPts o x = 0
      rw [e]
      exact x.2
  have onto : Function.Surjective r := by
    intro x
    obtain ⟨y,hy⟩ := rises (f := g) ⟨n,hn,f,e',e⟩ x
    have h0 : f.onPts o (g.onPts o y) = 0 := hy.symm ▸ x.2
    change (g ≫ f).onPts o y = 0 at h0
    rw [e'] at h0
    exact ⟨⟨y,h0⟩,Subtype.ext hy⟩
  -- Dual kernel = kernel on torsion = characters trivial on ker r.
  let d := ntors.map n ((dualHom f).onPts o)
  have de : dualHom f ≫ dualHom g = n • 𝟙 _ := by
    rw [←dualHom_comp,e',dualHom_nsmul,dualHom_id]
  let first : ((dualHom f).onPts o).ker ≃ d.ker := {
    toFun y := ⟨⟨_,killed de y⟩,Subtype.ext y.2⟩
    invFun z := ⟨z.val.val, congrArg (fun t : ntors _ n => t.val) z.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  obtain ⟨s,hs⟩ := onto.hasRightInverse
  obtain ⟨last⟩ := GS.Gm.nonempty_char_equiv (X := (f.onPts o).ker) q n
    (fun x => Subtype.ext (killed e x))
  refine Nat.card_congr (first.trans (Equiv.trans ?_
    ((r.liftOfRightInverse s hs).trans last)))
  let a := A.weilCharEquiv q n
  let b := B.weilCharEquiv q n
  have adj y x : b y (l x) = a (d y) x := weil_adj f x.2 y.2
  refine b.toEquiv.subtypeEquiv fun y => ?_
  change d y = 0 ↔ r.ker ≤ (b y).ker
  rw [←map_eq_zero_iff a a.injective]
  constructor
  · rintro hy z hz
    obtain ⟨x,rfl⟩ := (ex z).mp hz
    rw [AddMonoidHom.mem_ker,adj,hy]
    rfl
  · intro hy
    ext x
    rw [←adj]
    exact hy ((ex _).mpr ⟨_,rfl⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
