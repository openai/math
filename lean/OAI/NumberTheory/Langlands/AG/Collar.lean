module

public import OAI.NumberTheory.Langlands.AG.Latticed

/-!
# Closed-set control close to a cut
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace Collar

open Langlands

open ThinPatch Filter

variable {ι : Type} (t : Param X) (u : ι → Param X)

/-- Tube condition for an arrow, here used with high enough depth. -/
def Near (m : ℕ) (a : Y ⟶ X) : Prop :=
  ∀ ⦃A⦄ (y : Y A) (j : ι), t.val (a.app y) ^ m ∣ (u j).val (a.app y)

def Constraint (s : Set X.Pt) : Prop :=
  ∀ (A : CommAlgCat.{0} k), IsField A → ∀ x : X A, IsUnit (t.val x) →
    (∀ i, (u i).val x = 0) → ∀ p, point x p ∈ s

def ideal (x : X A) : Ideal A := Ideal.span (range fun i => (u i).val x)

variable {t u}

private lemma power {s} (h : Constraint t u s) (x : X A)
    (hx : ∀ q, point x q ∉ s) :
    ∃ m : ℕ, t.val x ^ m ∈ ideal u x := by
  change t.val x ∈ (ideal u x).radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨le,p⟩
  let q : PrimeSpectrum A := ⟨J,p⟩
  have qi (v : A) : (toResidue q) v = 0 ↔ v ∈ J := by
    change v ∈ (primeMap (toResidue q) ⊥).asIdeal ↔ _
    rw [primeMap_toResidue]
  by_contra nv
  apply hx q
  rw [← point_toResidue]
  refine h _ (Field.toIsField _) _ ?_ ?_ _
  · rw [← t.map,isUnit_iff_ne_zero]
    exact (qi _).not.mpr nv
  intro i
  rw [← (u i).map]
  exact (qi _).mpr (le (Ideal.subset_span (mem_range_self i)))

private lemma van_power (a : Spec A ⟶ X) {n}
    (h : t.val (a.app (𝟙 A)) ^ n ∈ ideal u (a.app (𝟙 A))) (φ : A ⟶ B)
    (d : ∀ j, t.val (a.app φ) ^ (n+1) ∣ (u j).val (a.app φ)) :
    t.val (a.app φ) ^ (n+1) ∣ t.val (a.app φ) ^ n := by
  have e : X.map φ (a.app (𝟙 A)) = a.app φ :=
    (a.naturality ..).symm.trans (congrArg a.app (Category.id_comp _))
  have h₀ : ideal u (a.app (𝟙 A)) ≤ Ideal.comap φ.hom
      (Ideal.span {t.val (a.app φ) ^ (n+1)}) := by
    rw [ideal,Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_comap,(u j).map,e]
    exact Ideal.mem_span_singleton.mpr (d j)
  have w := h₀ h
  rwa [Ideal.mem_comap,map_pow,t.map,e,Ideal.mem_span_singleton] at w

private lemma closes {n} (h : ∀ ⦃A⦄ (x : X A), t.val x ^ (n+1) ∣ t.val x ^ n) :
    IsClosed (locus t) := by
  refine (pt_isClosed _).mpr fun A x => ?_
  obtain ⟨b,hb⟩ := h x
  let c := 1 - t.val x * b
  refine Eq.mp (congrArg IsClosed ?_) (PrimeSpectrum.isClosed_zeroLocus ({c} : Set A))
  ext p
  rw [PrimeSpectrum.mem_zeroLocus,singleton_subset_iff,mem_preimage,point_locus]
  change c ∈ p.asIdeal ↔ _
  constructor
  · intro hc hx
    apply p.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    exact (sub_add_cancel _ _ : c + t.val x * b = 1) ▸
      p.asIdeal.add_mem hc (Ideal.mul_mem_right _ _ hx)
  intro hx
  have e : t.val x ^ n * c = 0 := by
    rw [show c = _ from rfl,mul_sub,mul_one,← mul_assoc,← pow_succ,← hb,sub_self]
  exact (p.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left
    (fun h => hx (p.isPrime.mem_of_pow_mem n h))

/-- Uniformly on arbitrary test spaces near enough to the constraint,
specializations to the zero fiber must land in s. -/
theorem bound (hx : Latticed X) {s} (hs : IsClosed s)
    (h : Constraint t u s) (c : IsCompact (locus t ∪ s)ᶜ) :
    ∀ᶠ m in atTop, ∀ ⦃Y⦄ (f : Y ⟶ X), Near t u m f →
      IsClosed (ptMap f ⁻¹' (locus t ∪ s)) := by
  let I := (locus t ∪ s)ᶜ
  choose A a e r l using fun i : I =>
    hx.smaller hs.isOpen_compl (show i.val ∈ sᶜ from fun w => i.property (Or.inr w))
  obtain ⟨S,hS⟩ := c.elim_finite_subcover (fun i => range (ptMap (a i)))
    (fun i => ((e i).smooth.flat.isOpenMap (e i).smooth.locallyFinitePresentation).isOpen_range)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,r _⟩)
  choose n hn using fun i => power h ((a i).app (𝟙 _)) (fun q =>
    l i ⟨point (𝟙 _) q,ptMap_point ..⟩)
  have ev : ∀ᶠ m : ℕ in atTop, ∀ i : S, n i + 1 ≤ m :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [ev] with m hm
  intro Y f d
  apply isClosed_of_closure_subset
  rw [preimage_union,closure_union,(hs.preimage (continuous_ptMap _)).closure_eq]
  apply union_subset _ subset_union_right
  intro y hy
  by_contra hbad
  obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (hS (show ptMap f y ∈ I from hbad))
  have sq := pb.isPullback f (a i)
  have g := (e i).smooth.base sq.flip
  obtain ⟨z,rfl⟩ := sq.range_ptMap.symm.subset hyi
  have hy' := (g.flat.isOpenMap g.locallyFinitePresentation)
    |>.preimage_closure_subset_closure_preimage (mem_preimage.mpr hy)
  have cl : IsClosed (locus ((t.over f).over (pb.fst f (a i)))) := by
    apply closes (n := n i)
    intro B x
    change t.val (f.app x.val.1) ^ _ ∣ t.val (f.app x.val.1) ^ _
    rw [x.property]
    apply van_power _ (hn i)
    intro j
    rw [← x.property]
    exact dvd_trans (pow_dvd_pow _ (hm ⟨i,hi⟩)) (d _ j)
  rw [locus_over,locus_over] at cl
  exact hbad (Or.inl (cl.closure_eq.subset hy'))



/-- Along the cut u=0 one has a section. Set-theoretic form with closed graph.
-/
structure Cut (u : ι → Param X) (p : Y ⟶ X) where
  s : Set Y.Pt
  closed : IsClosed s
  fiber : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ x : X A, (∀ i, (u i).val x = 0) →
    ∃! y, p.app y = x ∧ ∀ q, point y q ∈ s

variable {p : Y ⟶ X}

lemma Cut.constraint (c : Cut u p) (g : IsoUnit t p) :
    Constraint (t.over p) (fun i => (u i).over p) c.s := by
  intro A ha y hy e
  obtain ⟨y',eq,r⟩ := (c.fiber ha (p.app y) e).exists
  obtain rfl := (g (p.app y) hy).unique eq rfl
  exact r

lemma Cut.branch (c : Cut u p) (g : IsoUnit t p) {m : ℕ} (hm : m ≠ 0)
    {a : Z ⟶ X} (d : Near t u m a)
    (cl : IsClosed (ptMap (pb.fst p a) ⁻¹' (locus (t.over p) ∪ c.s))) :
    ClosedBranch (pb.snd p a) (ptMap (pb.fst p a) ⁻¹' (locus (t.over p) ∪ c.s)) := by
  refine ⟨cl,?_⟩
  intro A ha z
  by_cases e : t.val (a.app z) = 0
  · have ex := c.fiber ha (a.app z) fun i => by
      have h := d z i
      rwa [e,zero_pow hm,zero_dvd_iff] at h
    obtain ⟨y,eq,r⟩ := ex.exists
    refine ⟨⟨(y,z),eq⟩,⟨rfl,fun q => Or.inr (r q)⟩,?_⟩
    rintro ⟨⟨y',z⟩,eq'⟩ ⟨rfl,r'⟩
    refine Subtype.ext (Prod.ext (ex.unique ⟨eq',?_⟩ ⟨eq,r⟩) rfl)
    intro q
    refine (r' q).resolve_left ?_
    erw [ptMap_point,point_locus]
    change ¬t.val (p.app y') ∉ q.asIdeal
    rw [(congrArg t.val eq').trans e]
    simp
  · have hy := isUnit_iff_exists_inv.mpr (ha.mul_inv_cancel e)
    have ex := g _ hy
    obtain ⟨y,eq⟩ := ex.exists
    refine ⟨⟨(y,z),eq⟩,⟨rfl,fun q => Or.inl ((in_locus _ _).mpr ?_ q)⟩,?_⟩
    · change IsUnit (t.val (p.app y))
      rwa [eq]
    rintro ⟨⟨y',z⟩,eq'⟩ ⟨rfl,-⟩
    exact Subtype.ext (Prod.ext (ex.unique eq' eq) rfl)

variable (l : ℕ) [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]

theorem lift (api : HasSchemeRed k) [IsPerfect l X] [IsPerfect l Y]
    (rep : Representable p) (sep : Separated p) (uc : UniversallyClosed p)
    (hy : Latticed Y) (g : IsoUnit t p) (c : Cut u p)
    (small : ∀ s, s ⊆ (locus (t.over p))ᶜ → IsCompact s) :
    ∀ᶠ m in atTop, ∀ ⦃Z : Space k⦄ [FpqcSheaf Z], PlotPerfect l Z →
      ∀ a : Z ⟶ X, Near t u m a → ∃ b, b ≫ p = a := by
  have h := bound hy c.closed (c.constraint g) (small _ (compl_subset_compl.mpr subset_union_left))
  filter_upwards [h, eventually_gt_atTop 0] with m hm m0
  intro Z _ z a d
  have sq := pb.isPullback p a
  have branch := c.branch g m0.ne' d (hm _ (by
    intro A x j
    change t.val (p.app x.1.1) ^ _ ∣ (u j).val (p.app x.1.1)
    rw [x.2]; exact d _ _))
  have := z.perfect
  have := sq.isPerfect l
  obtain ⟨i,e,-⟩ := branch.section_exists api (rep.base sq) (uc.base sq) (sep.base sq) z
  exact ⟨i ≫ pb.fst ..,by rw [Category.assoc,sq.w,← Category.assoc,e,Category.id_comp]⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Typical source of a Cut: a lift over a closed subspace. -/
def cutOfLift (p : Y ⟶ X) (sep : Separated p)
    (i : Z ⟶ X) (hi : ClosedImm i)
    (contains : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ x : X A,
      (∀ j, (u j).val x = 0) → ∃ z, i.app z = x)
    (s : Z ⟶ Y) (e : s ≫ p = i) : Cut u p := by
  subst i
  have b := hi.of_comp sep
  have := hi.mono
  refine ⟨range (ptMap s),b.pt.isClosed_range,?_⟩
  intro A ha x h
  obtain ⟨z,rfl⟩ := contains ha x h
  refine ⟨s.app z, ⟨rfl,fun q => ⟨point z q,rfl⟩⟩,?_⟩
  rintro y ⟨e,r⟩
  let := ha.toField
  have ar : Reduced (Spec A) := by
    intro B z
    exact (mem_red _).mpr <| FLocal.of_forall (fun f =>
      ⟨A,inferInstance,𝟙 A,fun _ => trivial,z ≫ f,by simp⟩)
  obtain ⟨w,hw⟩ := b.exists_lift ar (ofPoint y) (by rw [range_ptMap_ofPoint]; exact range_subset_iff.mpr r)
  have ey : s.app (w.app (𝟙 A)) = y :=
    show (w ≫ s).app (𝟙 A) = y from by rw [hw,ofPoint_app]; exact Y.map_id _
  have ez := app_injective (s ≫ p) ((congrArg p.app ey).trans e)
  rwa [← ez,eq_comm]

end Collar
end OAI.NumberTheory.Langlands.AG
