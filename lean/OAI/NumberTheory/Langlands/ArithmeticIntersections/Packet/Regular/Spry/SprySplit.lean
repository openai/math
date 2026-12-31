module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Spry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.PaletteOps

/-!
# Generic graphs

Applying generic position in a product array gives generic sections
and simultaneous rank choice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

namespace Spry

variable {S : Space} {P : Palette S} {a b c : Shape} {I J : Ivl S} {X Y R : Cut S}

variable {ι : Type} [Finite ι]

/-- A generic graph inside any total relation. -/
theorem graph (h : Spry P (a ⋈ b))
    (i : Obj P a I) (j : Obj P b J)
    (g : Gen P (a ⋈ b) R) (rel : R.Rel I J) (dom : R.dom = I.hi)
    (W : ι → Cut S) (w : ∀ k, Gen P (a ⋈ b) (W k) ∧ (I.prod J).lo ≤ W k ∧ W k ≤ R) :
    ∃ f, Gen P (a ⋈ b) f ∧ f.Hom I J ∧ f ≤ R ∧
      ∀ k, (I.prod J).size (W k ⊓ f) = max 0 ((I.prod J).size (W k) - J.size R.mulVal) := by
  let K : Ivl S := ⟨(I.prod J).lo, R, rel.1⟩
  have o : Obj P (a ⋈ b) K := ⟨(i.prod j).lo,g⟩
  have d : J.size R.mulVal + I.rk = K.rk := calc
    _ = J.size R.mulVal + I.size R.dom := by rw [dom, Ivl.size_hi]
    _ = _ := I.size_mulVal_add_size_dom J R
  have le := (le_add_of_nonneg_left rel.has_mulVal.size_nonneg).trans_eq d
  let v := I.lo.prod R.mulVal
  let W' := Option.elim' v W
  have w' : ∀ k, Gen P (a ⋈ b) (W' k) ∧ K.Has (W' k)
    | some k => w k
    | none =>
      ⟨i.lo.prod g.mulVal,prod_mono le_rfl rel.lo_le_mulVal,prod_le.mpr ⟨rel.lo_le_ker,le_rfl⟩⟩

  obtain ⟨f,gf,kf,sf,m⟩ := h.generic o W' w' I.rk_nonneg le
  have relf : f.Rel I J := ⟨kf.1,kf.2.trans rel.2⟩
  have meet (k) :
      (I.prod J).size (W' k ⊓ f) = max 0 ((I.prod J).size (W' k) - J.size R.mulVal) := by
    refine (m k).trans ?_
    rw [← d,add_sub_add_right_eq_sub]
    rfl
  have eq : v ⊓ f = K.lo := by
    apply ((w' none).2.inf kf).size_eq_zero.mp
    refine (meet none).trans ?_
    change max _ ((I.prod J).size (I.lo.prod _) - _) = _
    rw [Ivl.size_prod,Ivl.size_lo,zero_add,sub_self,max_self]
  have val : f.mulVal = J.lo := by
    have e := congrArg mulVal eq
    change (I.lo.prod _ ⊓ f).mulVal = (I.lo.prod J.lo).mulVal at e
    rwa [mulVal_inf, mulVal_prod,mulVal_prod, inf_of_le_right (mulVal_mono kf.2)] at e
  have fd : f.dom = I.hi := by
    apply relf.has_dom.size_eq_rk.mp
    have e := I.size_mulVal_add_size_dom J f
    rw [val,Ivl.size_lo,zero_add] at e
    exact e.trans sf
  exact ⟨f,gf,⟨relf,fd,val⟩,kf.2,fun k => meet (some k)⟩

/-- Choose simultaneous maximal rank. -/
theorem choice (h : Spry P (a ⋈ b)) (i : Obj P a I) (j : Obj P b J)
    (x : ι → Cut S) (hx : ∀ k, Gen P a (x k) ∧ I.Has (x k)) :
    ∃ f, Gen P (a ⋈ b) f ∧ f.Hom I J ∧
      ∀ k, J.size (f.image (x k)) = min (I.size (x k)) J.rk := by
  obtain ⟨f,g,hf,-,meet⟩ :=
    h.graph i j (i.hi.prod j.hi) (I.prod J).has_hi (dom_prod ..)
      (fun k => (x k).prod J.lo)
      (fun k => ⟨(hx k).1.prod j.lo,(hx k).2.prod J.has_lo⟩)
  refine ⟨f,g,hf,fun k => ?_⟩
  have e : I.size (x k ⊓ f.ker) = max 0 (I.size (x k) - J.rk) := by
    have m := meet k
    have t := (hx k).2.prod J.has_lo
    have ran : ((x k).prod J.lo ⊓ f).ran = J.lo :=
      le_antisymm ((le_prod.mp inf_le_left).2)
        (Rel.has_ran (t.inf hf.rel)).1
    rwa [← Ivl.size_ker_add_size_ran, ker_inf, ker_prod, ran,
      mulVal_prod, Ivl.size_prod, Ivl.size_lo, add_zero, add_zero, Ivl.size_hi] at m
  rw [hf.size_image (hx k).2,e]
  rcases le_total (I.size (x k)) J.rk with l | l
  · rw [min_eq_left l,max_eq_left (sub_nonpos.mpr l),sub_zero]
  · rw [min_eq_right l,max_eq_right (sub_nonneg.mpr l),sub_sub_cancel]

theorem simultaneous (h : ∀ a, Spry P a) : Simultaneous P := by
  intro a b I J i j Z gz hz κ _ x hx
  let K : Ivl S := ⟨Z,I.hi,hz.2⟩
  have k : Obj P a K := ⟨gz,i.hi⟩
  obtain ⟨f,g,hf,e⟩ := choice (h _) k j (fun u => x u ⊔ Z)
    (fun u => ⟨(hx u).1.sup gz, le_sup_right, ((hx u).2.sup hz).2⟩)
  have hk : Z ≤ f.ker := hf.rel.lo_le_ker
  have hom : f.Hom I J :=
    ⟨⟨(prod_mono hz.1 le_rfl).trans hf.rel.1,hf.rel.2⟩,hf.dom,hf.mulVal⟩
  refine ⟨f,g,hom,hk,fun u => ?_⟩
  have image : f.image (x u ⊔ Z) = f.image (x u) := by
    rw [hom.image_sup (hx u).2, image_eq_mulVal hk,
      sup_of_le_left (mulVal_le_image ..)]
  have size : K.size Z = 0 := K.size_lo
  rw [← image, e, K.size_sup, size,add_zero]

theorem splitting (h : ∀ a, Spry P a) : Splitting P where
  fill i hr hr' := by
    obtain ⟨x,g,m,e,-⟩ := generic (h _) i Empty.elim (fun t => t.elim) hr hr'
    exact ⟨x,g,m,e⟩
  lift {a b I J f} i j gf hf epi := by
    obtain ⟨g,gg,hg,le,-⟩ := graph (h _) j i gf.rev hf.rel.rev ((dom_rev f).trans epi)
      Empty.elim (fun t => t.elim)
    exact ⟨g,gg,hg,(hg.seq hf).eq_of_le J.hom_ident
      ((seq_mono le le_rfl).trans_eq (rev_seq_self epi hf.mulVal))⟩
  embedding {a b I J} i j := by
    constructor
    · rintro ⟨f,-,hf,k⟩
      exact (hf.size_image_of_mono k I.has_hi).ge.trans
        (hf.rel.has_image _).size_le
    · intro le
      obtain ⟨f,g,hf,e⟩ := choice (h _) i j (fun _ : Unit => I.hi) (fun _ => ⟨i.hi,I.has_hi⟩)
      have t := e ()
      rw [hf.size_image I.has_hi, Ivl.size_hi, min_eq_left le,
        inf_of_le_right hf.rel.has_ker.2] at t
      exact ⟨f,g,hf,hf.rel.has_ker.size_eq_zero.mp (by linarith only [t])⟩

end Spry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
