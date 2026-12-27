module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.RasterSense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Char

/-!
# Pane reads on a unary sensor

The finite-place analogue of reading the arch gauge via Breeze:
if a slotted scalar endomorphism shows a given label function, its action
can be compared to raw maps by congruence on masks with locally
constant labels. Cf. `RasterSense`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open _root_.CategoryTheory CategoryTheory Category Preadditive
open P2 P3 SharedCat Seed Columns TopologicalSpace
variable {R : Realization} [R.World] {q : Nat.Primes}
variable (S : Sense R q Unit)

abbrev lens := Obj.toReps S.breezeOver

abbrev pad {v} (A : Pane v) : Page S := ⟨[mark q A]⟩

abbrev paneZone {v} (A : Pane v) : WZone Unit := .pin () v A.cut

abbrev flash {v} (A : Pane v) (D : Pole) :
    (lens S).obj (A.obj (wire S)) ⟶ (pad S A).sec (τ q D) 1 :=
  S.breeze.flash A D _

lemma flash_iso {v} {A : Pane v} {D} (h : File q A D) : IsIso (flash S A D) :=
  S.breeze.isIso_flash h


variable {v : Place ℚ} {A B : Pane v} {D : Pole}

/-- Shrinking to a sector. -/
abbrev trimEdge (A : Pane v) (U) : (pad S A).Edge (pad S (A.trim U)) :=
  S.restr_zone (.pin (v := v) (A.trim_depth_le U))

lemma trim_file (h : File q A D) (U) : File q (A.trim U) D :=
  file _ _ _ (fun x hx => h.aligned x hx.1)

@[reassoc]
lemma flash_trim (h : File q A D) (U) :
    (lens S).map (A.proj (wire S) U) ≫ flash S (A.trim U) D =
      flash S A D ≫ ((trimEdge S A U).turn _).hom 1 := by
  simp only [Page.Turn.hom,QSlot.Step.hom_eq_res]
  exact S.breeze.move_flash_shrink h (trim_file h U)
    ((STw.ordPin q ()).monotone' (A.trim_depth_le U)) (fun _ hx => hx.1)

lemma proj_congruent (A : Pane v) (U) (f : A.obj (wire S) ⟶ A.obj (wire S))
    (z : ℤ) (h : Congruent (q.val ^ S.n)
      (f ≫ A.mask _ U) (z • A.mask _ U)) :
    (lens S).map f ≫ (lens S).map (A.proj _ U) =
      z • (lens S).map (A.proj _ U) := by
  obtain ⟨a,h⟩ := h
  rw [← Functor.map_zsmul, ← Functor.map_comp, ← sub_eq_zero,
    ← Functor.map_sub, ← A.mask_proj (R.binary_sWire S.dir) U,
    ← zsmul_comp, ← assoc, ← sub_comp,h,nsmul_comp,Functor.map_nsmul,
    S.charBoundObj.nsmul]


lemma trim_ext (h : File q A D)
    {K : Type} [Fintype K] (ink : LocallyConstant (PlaceOver v) K)
    {X} {f g : X ⟶ (pad S A).sec (τ q D) 1}
    (e : ∀ k, f ≫ ((trimEdge S A (LC.fiber ink k)).turn _).hom 1 =
      g ≫ ((trimEdge S A (LC.fiber ink k)).turn _).hom 1) :
    f = g := by
  classical
  have top : Finset.univ.sup (LC.fiber ink) = ⊤ := top_unique fun x _ =>
    Finset.le_sup (f := LC.fiber ink) (Finset.mem_univ (ink x)) rfl
  have mask : ∑ k, A.mask (wire S) (LC.fiber ink k) = 𝟙 _ := by
    change ∑ k, (A.measure (R.binary_sWire S.dir)).val (LC.fiber ink k) = 1
    rw [← LC.Measure.finset_sup, top, A.measure_one]
    exact fun _ _ _ _ n => LC.disjoint_fiber _ n
  have := flash_iso S h
  rw [← cancel_mono (inv (flash S A D)), ← comp_id (inv _),
      ← (lens S).map_id, ← mask]
  simp only [Functor.map_sum, comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pane.mask, Functor.map_comp, ← assoc (inv _), ← assoc, ← assoc g]
  congr 1
  have := flash_iso S (trim_file h (LC.fiber ink k))
  rw [← cancel_mono (flash S _ D), assoc,assoc,assoc,assoc,flash_trim S h,IsIso.inv_hom_id_assoc,e]


lemma flash_mask (h : File q A D)
    (ink : LocallyConstant (PlaceOver v) (Msg.Z S))
    (f : A.obj (wire S) ⟶ A.obj (wire S))
    (g : (pad S A).sec (τ q D) 1 ⟶ (pad S A).sec (τ q D) 1)
    (hf : ∀ U (z : ℤ), (∀ x ∈ U, ink x = z) → Congruent (q.val ^ S.n)
      (f ≫ A.mask _ U) (z • A.mask _ U))
    (hg : ∀ U (z : ℤ), (∀ x ∈ U, ink x = z) →
      g ≫ ((trimEdge S A U).turn _).hom 1 = z • ((trimEdge S A U).turn _).hom 1) :
    (lens S).map f ≫ flash S A D = flash S A D ≫ g := by
  refine trim_ext S h ink fun k => ?_
  let z : ℤ := k.val
  have label : ∀ x ∈ LC.fiber ink k, ink x = z :=
    fun x hx => (show ink x = k from hx).trans (by simp [z])
  rw [assoc,assoc,hg _ _ label,comp_zsmul,
      ← flash_trim S h,← assoc,proj_congruent S _ _ _ _ (hf _ _ label),zsmul_comp]

lemma Page.read_zsmul {x y} {p : Page S} (f : p.slot x ⟶ p.slot y) (z : ℤ) (t) :
    p.read t (z • f) = z • p.read t f := by
  simp [read]

namespace Msg
variable {m : Msg} {d : ℕ}
  {P : Pane (.finite m.p)}
  (a : m.Ear (pad S P) ())
  (wf : (paneZone P).WFAt q)
  (b : m.Paid d) (j : m.shape)

include a wf b


lemma loupe_trim (U) (z : ℤ) (e : ∀ x ∈ U, m.facet d j q S.n x = z) (t) :
    (pad S P).read t (m.loupe (pad S P) () d j) ≫ ((trimEdge S P U).turn t).hom 1 =
      z • ((trimEdge S P U).turn t).hom 1 := by
  let w := pad S (P.trim U)
  obtain ⟨hz,s,l⟩ := wf
  have hw : (paneZone (P.trim U)).WFAt q :=
    ⟨hz,s,(show (P.trim U).cut ≤ P.cut from P.trim_depth_le U).trans l⟩
  have fits : (paneZone (P.trim U)).Fits (m.key () 0) := by
    obtain ⟨-,s,l⟩ := hw
    exact ⟨s,.pin l⟩
  have v : m.loupe w () d j = z • 𝟙 _ := by
    refine Visible.eq (S.accurate_self hw)
      (loupe_visible j b (a.edge (trimEdge S P U)) fits)
      (Visible.zsmul (v := w) .id _) ?_
    intro g hg
    ext ⟨⟩ ⟨⟩
    have mem : g () • PlaceOver.origin (.finite m.p) ∈ U :=
      ((P.trim U).mem_region _ (sub_pos.mp hg)).2
    simpa [pixel,b.facet j a.ne] using e _ mem
  have k := a.res_tone (x := 1) (y := 1) (by simp) (by simp) (b.note j a.ne S.n)
    (trimEdge S P U)
  unfold loupe at v
  rw [← (trimEdge S P U).turn_read t k,v,Page.read_zsmul,Page.read_id,comp_zsmul,comp_id]


@[reassoc]
lemma flash_loupe (h : File q P D) (f : P.obj (wire S) ⟶ P.obj (wire S))
    (hf : ∀ U (z : ℤ), (∀ x ∈ U, m.facet d j q S.n x = z) →
      Congruent (q.val ^ S.n) (f ≫ P.mask _ U) (z • P.mask _ U)) :
    (lens S).map f ≫ flash S P D =
      flash S P D ≫ (pad S P).read (τ q D) (m.loupe (pad S P) () d j) :=
  flash_mask S h _ _ _ hf fun U z e => loupe_trim S a wf b j U z e _

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
