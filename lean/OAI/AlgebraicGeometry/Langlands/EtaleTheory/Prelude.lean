module
public import OAI.NumberTheory.Langlands.AG.IntegralChart
public import OAI.NumberTheory.Langlands.AG.Immersion
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Border

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Inputs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Foliage
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GoodSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GoodTensor

/-! Basic push and equation rules on P¹. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open NumberTheory.Langlands.Extensions

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {n : ℕ} {x : spec Ω ⟶ X}


abbrev row (A : Adic ℓ etale (Lyn X)) (i : ℕ) := A.image (Lyn.π X) i

lemma _root_.OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Good.tight {A : Adic ℓ etale X} (a : A.Good)
    (v) : Tight A v := ⟨a.finite v, a.fg v⟩

private lemma tone_conj (h : GFFixed p n x) {A B : Adic ℓ etale X}
    (f : A.Hom A) (g : B.Hom B) (a : A.Hom B) (s : a.Bijective)
    (e : a.comp f = g.comp a) : tone f h = tone g h := by
  let t := LinearEquiv.ofBijective _ (s.pt (geoPt x)).Q
  have comm : t.conj ((f.pt (geoPt x)).Q.comp (A.gf h).Q) =
      (g.pt (geoPt x)).Q.comp (B.gf h).Q := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := t.surjective y
    simp only [LinearEquiv.conj_apply, t.symm_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]

    change (a.pt _).Q _ = (g.pt _).Q ((B.gf h).Q ((a.pt _).Q v))
    rw [← gf_natural h a, ← LinearMap.comp_apply, ← Tower.Hom.comp_Q]
    change ((a.comp f).pt _).Q _ = _
    rw [e]
    change ((g.pt _).comp (a.pt _)).Q _ = _
    rw [Tower.Hom.comp_Q, LinearMap.comp_apply]
  rw [tone, tone, ← comm, LinearMap.trace_conj']

section Equation
variable [Inputs] [IsScheme X]

lemma _root_.OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Good.row
    {A : Adic ℓ etale (Lyn X)} (a : A.Good) (inv : InvertibleOn X ℓ) (i) :
    (row A i).Good := a.image (Lyn.facts X).proper inv i

lemma base [IsScheme Y] (inv : InvertibleOn X ℓ) (A : Adic ℓ etale (Lyn X))
    (u : Y ⟶ X) (i) :
    ((row A i).pull u).Iso (row (A.pull (Lyn.map u)) i) :=
  ⟨_,ProperBC.base_adic (Lyn.facts X).proper (inv.pull u) A (Lyn.pullback u) i⟩


lemma formula (inv : InvertibleOn X ℓ) (h : GFFixed p n x) (hn : 0 < n)
    {A : Adic ℓ etale (Lyn X)} (a : A.Good) (f : A.Hom A) :
    h.clock.Equation (Lyn.π X) A f := by
  obtain ⟨u,e⟩ := h.descend
  let s : Disk := { Ω, p, d := n, pos := hn }
  have ne : ℓ ≠ p := fun eq => inv.atField x (by rw [eq, CharP.cast_eq_zero])
  let v := Lyn.map u
  have he := LynFormula.formula s ne _ (a.pull v) (f.pull v)
  let k : GFFixed p n s.x := s.x_fixed
  have im (i) :
      h.clock.trace _ (f.image (Lyn.π X) i) =
        k.clock.trace _ ((f.pull v).image s.proj i) := by
    rw [← tone_clock, ← tone_clock, ← tone_pull (f.image _ i) h k u e]
    exact tone_conj k _ _ _
      (ProperBC.base_adic (Lyn.facts X).proper (inv.pull u) A (Lyn.pullback u) i)
      (f.base _ _ _ _ _ i)
  let map (y : k.clock.Fixed s.proj) : h.clock.Fixed (Lyn.π X) :=
    ⟨y.val ≫ v, by
      erw [Category.assoc, show v ≫ _ = s.proj ≫ u from (Lyn.pullback u).w,
        ← Category.assoc]
      exact (congrArg (· ≫ u) y.property.1).trans e,
      GFFixed.comp (p := p) (n := n) y.property.2 v⟩
  have bij : Function.Bijective map := by
    constructor
    · intro y z eq
      exact Subtype.ext ((Lyn.pullback u).hom_ext (congrArg Subtype.val eq)
        (y.property.1.trans z.property.1.symm))

    · intro y
      let z := (Lyn.pullback u).lift y.val s.x (y.property.1.trans e.symm)
      have l : z ≫ v = y.val := (Lyn.pullback u).lift_fst ..
      have r : z ≫ s.proj = s.x := (Lyn.pullback u).lift_snd ..
      refine ⟨⟨z,r,?_⟩,Subtype.ext l⟩
      exact (Lyn.pullback u).hom_ext
        (by change (_ ≫ z) ≫ v = z ≫ v; erw [Category.assoc,l]; exact y.property.2)
        (by change (_ ≫ z) ≫ s.proj = z ≫ s.proj; erw [Category.assoc,r]; exact k)
  unfold TrCurve.Clock.Equation at he ⊢
  rw [im, im, im, he, ← finsum_comp_equiv (Equiv.ofBijective map bij)]
  apply finsum_congr
  intro y
  have hy : GFFixed (Ω := Ω) p n y.val := y.property.2
  exact ((tone_clock (f.pull v) hy).symm.trans
    (tone_pull f (hy.comp v) hy v rfl)).trans (tone_clock f _)


end Equation

variable {A B : Adic ℓ etale X} (ι : ℚ_[ℓ] →+* ℂ) (h : GFFixed p n x)

lemma color_tensor (a : A.Good) (b : B.Good) :
    color ι (A.tensor B) h = (color ι A h).tensor (color ι B h) := by
  have := a.Q (geoPt x)
  have := b.Q (geoPt x)
  have := (a.tensor b).Q (geoPt x)
  unfold color
  rw [← spectrum_tensor]
  refine (spectrum_congr ι (LinearEquiv.ofBijective _ (a.tensor_Q b (geoPt x))) ?_).symm
  intro v
  induction v with
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    simp only [LinearEquiv.ofBijective_apply, TensorProduct.lift.tmul]
    exact ((A.tmul B).pass h.step).Q x y |>.symm

lemma color_prod (a : A.Good) (b : B.Good) :
    color ι (A.prod B) h = color ι A h + color ι B h :=
  color_ses ι h (A.prod_ses B) (a.tight _) (b.tight _)

section Location
omit [Fact ℓ.Prime]
open Set

def NullAt (A : Adic ℓ etale X) (v : etale.Pt X) :=
  ∀ n, Subsingleton ((A.obj n).pt v)

def Held (A : Adic ℓ etale X) (U : Set X.Pt) : Prop :=
  ∀ v : etale.Pt X, v.loc ∉ U → NullAt A v

def ClearOn (A : Adic ℓ etale X) (U : Set X.Pt) : Prop :=
  ∀ ⦃Y : Spc⦄ (j : Y ⟶ X), range (ptMap j) ⊆ U → (A.pull j).Lisse

abbrev gate (U : Set X.Pt) := (X.onSet U).ι

variable {U V : Set X.Pt} {v : etale.Pt X} {j : Y ⟶ X}

lemma range_gate (U : Set X.Pt) : range (ptMap (gate U)) = U :=
  range_ptMap_onSet _

lemma gate_open (o : IsOpen U) : OpenImm (gate U) := openImm_onSet o

lemma _root_.OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Lisse.byIso
    (a : A.Lisse) (e : A.Iso B) : B.Lisse :=
  fun i => (a i).iso (e.obj i)

lemma clear (hj : OpenImm j) (a : (A.pull j).Lisse) :
    ClearOn A (range (ptMap j)) := by
  intro Z u k
  obtain ⟨w,rfl⟩ := hj.exists_lift u k
  exact a.pull w

lemma ClearOn.mono (a : ClearOn A U) (k : V ⊆ U) : ClearOn A V :=
  fun _ u h => a u (h.trans k)


lemma ClearOn.gate (a : ClearOn A U) : (A.pull (gate U)).Lisse :=
  a _ (range_gate U).subset

lemma ClearOn.pull (a : ClearOn A U) (j : Y ⟶ X) :
    ClearOn (A.pull j) (ptMap j ⁻¹' U) := by
  intro _ v h
  refine a (v ≫ j) ?_
  rw [ptMap_comp']
  rintro _ ⟨x,rfl⟩
  exact h (mem_range_self _)

lemma ClearOn.tensor (a : ClearOn A U) (b : ClearOn B U) :
    ClearOn (A.tensor B) U :=
  fun _ u h => by rw [Adic.pull_tensor]; exact (a u h).tensor (b u h)

lemma Held.mono (a : Held A U) (k : U ⊆ V) : Held A V :=
  fun v h => a v (mt (@k _) h)

lemma Held.pull (a : Held A U) (j : Y ⟶ X) :
    Held (A.pull j) (ptMap j ⁻¹' U) :=
  fun v h => a (v.map j) (by rw [Pt.loc_map]; exact h)

lemma NullAt.tensor (a : NullAt A v) (B : Adic ℓ etale X) : NullAt (A.tensor B) v := by
  intro n
  have := a n
  exact inferInstanceAs (Subsingleton (TensorProduct ℤ ((A.obj n).pt v) ((B.obj n).pt v)))

lemma NullAt.tensor' (b : NullAt B v) (A : Adic ℓ etale X) : NullAt (A.tensor B) v := by
  intro n
  have := b n
  exact inferInstanceAs (Subsingleton (TensorProduct ℤ ((A.obj n).pt v) ((B.obj n).pt v)))


lemma Held.tensor (a : Held A U) (B : Adic ℓ etale X) : Held (A.tensor B) U :=
  fun v h => (a v h).tensor B

lemma held (a : A.Supported j) : Held A (range (ptMap j)) :=
  fun v h n => a n v fun k => h k.loc

lemma Held.support (a : Held A (range (ptMap j))) (hj : OpenImm j) : A.Supported j :=
  fun n v h => a v (mt (Pt.hit_open hj).mpr h) n

lemma Held.gate (a : Held A U) (o : IsOpen U) : A.Supported (gate U) :=
  (a.mono (range_gate U).symm.subset).support (gate_open o)

lemma loc_geo {K : Type} [Field K] [IsAlgClosed K] (x : spec K ⟶ X) :
    (geoPt x).loc = spot x := by
  let t := spot (𝟙 (spec K))
  exact ((geoPt x).loc_eq t).trans (spot_eq x t).symm

end Location
variable {U : Set X.Pt}

lemma Held.color (a : Held A U) (hx : spot x ∉ U) : color ι A h = 0 :=
  by apply color_zero; apply Tower.subsingleton_Q; exact a (geoPt x) (by rw [loc_geo]; exact hx)


open Set


/-- Localization SES on an open. -/
structure Break (A : Adic ℓ etale X) (U : Set X.Pt) where
  inner : Adic ℓ etale X
  outer : Adic ℓ etale X
  i : inner.Hom A
  p : A.Hom outer
  ses : Adic.SES i p
  west : Held inner U
  east : Held outer Uᶜ

  goodW : inner.Good
  goodE : outer.Good

lemma break_open (a : A.Good) (o : IsOpen U) : Nonempty (Break A U) := by
  let c := open_etChart (gate_open o)
  let i := A.uncut c
  have g := a.cut (gate_open o).immersion c
  have ses : Adic.SES i i.range.π := fun n v =>
    ⟨A.injective_uncut c n v, i.exact_quot n v, i.range.surjective n v⟩
  refine ⟨⟨_,_,_,_,ses,(held (A.supported_cut c)).mono (range_gate U).subset,
    ?_, g, g.coker a i⟩⟩
  intro v hv n
  have : v.Hit (gate U) := (Pt.hit_open (gate_open o)).mpr
    (by rw [range_gate]; exact not_not.mp hv)
  obtain ⟨p,rfl⟩ := this
  let t := ses n (p.map (gate U))
  refine (subsingleton_iff_forall_eq (0 : _)).mpr ?_
  intro x
  obtain ⟨y,rfl⟩ := t.surj x
  exact (t.exact y).mpr ((A.pull_uncut c n p).2 y)

namespace Break
variable (b : Break A U)

lemma ibij {v : etale.Pt X} (hv : v.loc ∈ U) : (b.i.pt v).Bijective := by
  intro n
  refine ⟨(b.ses n v).inj, fun y => ((b.ses n v).exact y).mp ?_⟩
  exact (b.east v (not_not_intro hv) n).allEq _ _

lemma pbij {v : etale.Pt X} (hv : v.loc ∉ U) : (b.p.pt v).Bijective := by
  intro n
  refine ⟨?_,(b.ses n v).surj⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := ((b.ses n v).exact y).mp hy
  rw [(b.west v hv n).allEq x 0, map_zero]

lemma inside (hx : spot x ∈ U) : color ι b.inner h = color ι A h :=
  color_bij ι h (b.ibij (by rw [loc_geo]; exact hx)).Q

lemma outside (hx : spot x ∉ U) : color ι b.outer h = color ι A h :=
  (color_bij ι h (b.pbij (by rw [loc_geo]; exact hx)).Q).symm

lemma ipull (j : Y ⟶ X) (k : range (ptMap j) ⊆ U) : (b.i.pull j).Bijective :=
  fun n v => b.ibij (v := v.map j) (by rw [Pt.loc_map]; exact k (mem_range_self _)) n

lemma clear (a : ClearOn A U) : ClearOn b.inner U :=
  fun _ j k => (a j k).byIso (Adic.Iso.symm ⟨_,b.ipull j k⟩)

end Break
variable [LynFacts]

scoped instance lyn_noetherian [NoetherianScheme X] : NoetherianScheme (Lyn X) :=
  (Lyn.facts X).proper.finiteType.noetherian

scoped instance lyn_irred [IsScheme X] [IrreducibleSpace X.Pt] :
    IrreducibleSpace (Lyn X).Pt := (Lyn.facts X).irreducible inferInstance inferInstance

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
