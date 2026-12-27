module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.EchoPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber

/-!
# Bounds for chart fibers

Separated étale fiber cardinalities only increase with generalization.
Indeed a finite tuple of pairwise distinct lifts spreads to an étale
neighborhood.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Function

namespace BSD.Moon

open Land

variable {X Y : Land} {f : X ⟶ Y}

private theorem tuple (hf : Et f) (y : Y.Pt) (n : ℕ) (x : Fin n → X.Pt)
    (hx : ∀ i, f (x i) = y) :
    ∃ (Z : Land) (g : Z ⟶ Y) (z : Z.Pt) (a : Fin n → (Z ⟶ X)),
      Et g ∧ g z = y ∧ (∀ i, a i ≫ f = g) ∧ (∀ i, a i z = x i) := by
  induction n with
  | zero => exact ⟨Y,𝟙 Y,y,Fin.elim0,.id _,Land.id_apply _,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Z,g,z,a,hg,hz,w,e⟩ := ih (fun i => x i.succ) (fun _ => hx _)
    obtain ⟨W,p,q,u,hq,v,hp,d⟩ := hf.common g ((hx 0).trans hz.symm)
    refine ⟨W,q ≫ g,u,Fin.cons p (fun i => q ≫ a i),hq.comp hg,by rw [Land.comp_apply,d,hz], ?_, ?_⟩
    · exact Fin.cases v (fun i => by rw [Fin.cons_succ, Category.assoc,w])
    · exact Fin.cases hp (fun i => by rw [Fin.cons_succ, Land.comp_apply,d,e])

/-- Fiber cardinalities are lower semicontinuous. -/
theorem Et.fiber_lower (hf : Et f) (hs : SepMap f) (y : Y.Pt) :
    ∃ U : Y.scm.Opens, y.top ∈ U ∧ ∀ y' : Y.Pt, y'.top ∈ U →
      Nat.card {x // f x = y} ≤ Nat.card {x // f x = y'} := by
  classical
  have fin (v : Y.Pt) : Finite {x // f x = v} := (hf.fiber_finite v).to_subtype
  let n := Nat.card {x // f x = y}
  let e : Fin n ≃ {x // f x = y} := (Finite.equivFin _).symm
  obtain ⟨Z,g,z,a,hg,hz,ha,w⟩ := tuple hf y n (fun i => e i) (fun i => (e i).2)
  choose V hV using fun i j => hs.eq_locus ((ha i).trans (ha j).symm)
  let W : Z.scm.Opens := ⟨⋂ i, ⋂ j : {j // j ≠ i}, (V i j : Set Z.scm)ᶜ,
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (V i j).isClosed.isOpen_compl⟩
  have hw : z.top ∈ W :=
    Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j h =>
      j.2 (e.injective (Subtype.ext ((w _).symm.trans (((hV i j z).mpr h).symm.trans (w i)))))
  obtain ⟨U,hu⟩ := ((Z.op_ι W).et.comp hg).locus
  refine ⟨U, ?_, fun y' hy' => ?_⟩
  · suffices y ∈ Set.range (Z.ι W ≫ g) by rwa [hu] at this
    have : z ∈ Set.range (Z.ι W) := by rwa [range_ι]
    obtain ⟨u,hu⟩ := this
    exact ⟨u,by rw [Land.comp_apply,hu,hz]⟩
  · have : y' ∈ Set.range (Z.ι W ≫ g) := by rwa [hu]
    obtain ⟨u,hu⟩ := this
    let t := Z.ι W u
    have ht : t.top ∈ W := by
      have : t ∈ Set.range (Z.ι W) := ⟨u,rfl⟩
      rwa [range_ι] at this
    change n ≤ _
    refine (Nat.card_fin n).symm.le.trans (Nat.card_le_card_of_injective
      (fun i => ⟨a i t, by rw [← Land.comp_apply,ha]; exact hu⟩) ?_)
    intro i j eq
    by_contra h
    exact Set.mem_iInter.mp (Set.mem_iInter.mp ht i) ⟨j,Ne.symm h⟩
      ((hV i j t).mp (congrArg Subtype.val eq))

theorem Et.fiber_bound (hf : Et f) (hs : SepMap f) :
    ∃ c, ∀ y, Nat.card {x // f x = y} ≤ c := by
  let I := irreducibleComponents Y.scm
  let : Fintype I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.fintype
  choose g hg using fun i : I => Y.top_surjective i.2.1.genericPoint
  let N (i) := Nat.card {x // f x = g i}
  refine ⟨Finset.univ.sup N, fun y => ?_⟩
  obtain ⟨U,hU,h⟩ := hf.fiber_lower hs y
  obtain ⟨s,hs,hy⟩ : y.top ∈ ⋃₀ I := by rw [sUnion_irreducibleComponents]; trivial
  apply le_trans _ (Finset.le_sup (f:=N) (Finset.mem_univ (⟨s,hs⟩ : I)))
  apply h
  rw [hg]
  exact ((hs.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hs)).specializes
    hy).mem_open U.isOpen hU

variable {F : Type} [Field F] [Countable F]

theorem Et.samples_le (hf : Et f) (v : spec F ⟶ Y) (z : (spec F).Pt) :
    Nat.card (Samples f v) ≤ Nat.card {x // f x = v z} := by
  have : Finite {x // f x = v z} := (hf.fiber_finite _).to_subtype
  apply Nat.card_le_card_of_injective
    (fun a => ⟨a.1 z,by rw [← Land.comp_apply,a.2]⟩)
  intro a b h
  obtain ⟨_,j,hj,w,d⟩ := hf.equalizer (a.2.trans b.2.symm)
  obtain ⟨t,ht⟩ : z ∈ Set.range j := d.symm ▸ (congrArg Subtype.val h)
  have : Subsingleton (spec F).scm := inferInstanceAs (Subsingleton (Spec (.of F)))
  have : IsIso j := hj.isIso fun x => (hj.ft.mem_range x).mpr ⟨t.top,Subsingleton.elim ..⟩
  exact Subtype.ext ((cancel_epi j).mp w)

namespace Weights

variable {I : Type}

def readout (s : I → X.Sec) {u : spec F ⟶ Y} (a : Samples f u) : I → F :=
  fun i => a.1.eval (s i)

def Cost (f : X ⟶ Y) (s : I → X.Sec) (c : ℕ) : Prop :=
  ∀ {L : Type} [Field L] [Finite L] (u : spec L ⟶ Y) (z : I → L),
    Nat.card {a : Samples f u // readout s a = z} ≤ c

theorem exists_cost [Finite I] {s : I → X.Sec} (hf : Frame f s) :
    ∃ c, Cost f s c := by
  obtain ⟨c,h⟩ := hf.2.fiber_bound hf.sepMap_coord
  refine ⟨c, ?_⟩
  intro L _ _ u z
  obtain ⟨v,hv,hz⟩ := affine_exists_eval u z
  obtain ⟨t,_⟩ := (spec L).top_surjective (IsLocalRing.closedPoint L)
  apply le_trans _ ((hf.2.samples_le v t).trans (h _))
  have := hf.2.ft.finite_samples v
  refine Nat.card_le_card_of_injective (fun a => ⟨a.1.1, ?_⟩)
    (fun _ _ e => by have k := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext k))
  refine affine_ext_eval (by rw [Category.assoc,coord_axis,hv,a.1.2]) (fun i => ?_)
  rw [comp_eval,coord_res,hz]
  exact congrFun a.2 i

private theorem basic (x : X.Pt) (s : X.Sec) :
    x.top ∈ X.scm.basicOpen s ↔ x.eval s ≠ 0 := by
  change IsLocalRing.closedPoint _ ∈ x.asArrow.scm ⁻¹ᵁ X.scm.basicOpen s ↔ _
  rw [Scheme.preimage_basicOpen]
  change _ ∈ (spec _).scm.basicOpen (x.asArrow.res s) ↔
    specEquiv _ (x.asArrow.res s) ≠ 0
  constructor
  · intro h hz
    rw [(specEquiv _).injective (hz.trans (map_zero _).symm),Scheme.basicOpen_zero] at h
    exact h
  · intro hz
    apply ((spec _).scm.mem_basicOpen (x.asArrow.res s) _ trivial).mpr
    have h := (isUnit_iff_ne_zero.mpr hz).map (specEquiv _).symm
    rw [RingEquiv.symm_apply_apply] at h
    exact h.map _

/-- Punctured line, with its open-closed decomposition. -/
theorem puncture [IsAffine Y.scm] :
    ∃ (T S : Land) (g : S ⟶ Y) (j : T ⟶ S) (i : Y ⟶ S) (s : Unit → S.Sec),
      Frame g s ∧ Op j ∧ Cl i ∧ Set.range i = (Set.range j)ᶜ ∧
      i ≫ g = 𝟙 Y ∧ IsAffine S.scm ∧ IsAffine T.scm ∧
      ∀ {L : Type} [Field L] [Finite L] (u : spec L ⟶ Y),
        Nat.card (Samples (j ≫ g) u) ≤ Nat.card L := by
  let S := affine Unit Y
  let s := spot Unit Y ()
  let U := S.scm.basicOpen s
  let g := axis Unit Y
  let j := S.ι U
  let i := coord (𝟙 Y) (fun _ : Unit => 0)
  have w : i ≫ g = 𝟙 Y := coord_axis ..
  have : IsAffine S.scm := by rw [affine_scm]; infer_instance
  refine ⟨_,_,g,j,i,_,frame_axis _ _, S.op_ι U, .of_comp ?_ (axis_sepMap Unit Y), ?_,w,this,
    (isAffineOpen_top _).basicOpen s, ?_⟩
  · rw [w]; exact .id _
  · ext x
    rw [range_ι]
    change _ ↔ x.top ∉ S.scm.basicOpen s
    rw [basic,not_not]
    constructor
    · rintro ⟨y,rfl⟩
      rw [Land.eval_apply,coord_res,map_zero]
    · intro hx
      have h : (x.asArrow ≫ g) ≫ i = x.asArrow :=
        affine_ext_eval (by rw [Category.assoc,w,Category.comp_id]) (by
          rintro _; rw [comp_eval,coord_res,map_zero]; exact hx.symm)
      exact ⟨g x, congrArg (Pt.mk _) h⟩
  · intro L _ _ u
    have : Mono j := (S.op_ι U).mono
    refine Nat.card_le_card_of_injective (fun a => (a.1 ≫ j).eval s) (fun a b e => ?_)
    apply Subtype.ext
    exact (cancel_mono j).mp <|
      affine_ext_eval (a.2.trans b.2.symm) (fun _ => e)

end Weights

variable {P Z : Land} {g : Z ⟶ Y} {a : P ⟶ X} {b : P ⟶ Z}

def PB.productSamples (h : PB a b f g) {S : Land} (u : S ⟶ Y) :
    Samples (a ≫ f) u ≃ Samples g u × Samples f u := by
  refine Equiv.ofBijective (fun z =>
    (⟨z.1 ≫ b, ?_⟩, ⟨z.1 ≫ a,z.2⟩)) ?_
  · rw [Category.assoc,← h.w,z.2]
  · constructor
    · intro x y e
      exact Subtype.ext (h.hom_ext (congrArg (fun v => v.2.1) e)
        (congrArg (fun v => v.1.1) e))
    · rintro ⟨y,x⟩
      obtain ⟨p,hp,hq⟩ := h.exists_lift _ _ (x.2.trans y.2.symm)
      exact ⟨⟨p,by rw [← Category.assoc,hp,x.2]⟩,Prod.ext (Subtype.ext hq) (Subtype.ext hp)⟩

theorem PB.productAffine (h : PB a b f g) [IsAffine Y.scm]
    (hx : IsAffine X.scm) (hz : IsAffine Z.scm) : IsAffine P.scm := by
  have : IsAffineHom b.scm :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) h.scm (isAffineHom_of_isAffine _)
  exact isAffine_of_isAffineHom b.scm

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
