module
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Deck

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Rows
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Stratum

/-! Real envelopes for curve pushforwards. -/

set_option autoImplicit false

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory NumberTheory.Langlands.AG Space Site Set Filter

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc}
  (Ω : Type) [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
  (ι : ℚ_[ℓ] →+* ℂ)

@[expose] public def phase {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (ι : ℚ_[ℓ] →+* ℂ)
    (A : Adic ℓ etale X) {n} {x : spec Ω ⟶ X} (h : GFFixed p n x) : ℝ :=
  (color ι A h).sum.im

/-- Existence of a companion making traces real off a finite set of Ω-points. -/
@[expose] public def Envelope (A : Adic ℓ etale X) : Prop :=
  ∃ B : Adic ℓ etale X, B.Good ∧
    ∀ᶠ x : spec Ω ⟶ X in cofinite, ∀ n, 0 < n → ∀ h : GFFixed p n x,
      phase ι A h + phase ι B h = 0

@[expose] public def Clean (A : Adic ℓ etale X) : Prop :=
  ∀ᶠ x : spec Ω ⟶ X in cofinite, ∀ n, 0 < n → ∀ h : GFFixed p n x, phase ι A h = 0

open TopologicalSpace

variable {Ω p} {A B C : Adic ℓ etale X} {n : ℕ} {x : spec Ω ⟶ X}

lemma phase_prod (a : A.Good) (b : B.Good) (h : GFFixed p n x) :
    phase ι (A.prod B) h = phase ι A h + phase ι B h := by
  simp [phase,color_prod _ _ a b]

lemma phase_pull (D : Adic ℓ etale Y) (u : X ⟶ Y) (h : GFFixed p n x) :
    phase ι (D.pull u) h = phase ι D (h.comp u) := by
  rw [phase,color_pull]; rfl

lemma phase_iso (e : A.Iso B) (h : GFFixed p n x) : phase ι A h = phase ι B h := by
  rw [phase,color_iso _ _ e]; rfl

lemma phase_unit (h : GFFixed p n x) : phase ι (Adic.unit ℓ etale X) h = 0 := by
  simp [phase,color_unit]

variable {ι}

public lemma Clean.envelope (r : Clean Ω p ι A) : Envelope Ω p ι A := by
  refine ⟨_, Adic.good_unit .., r.mono (fun x e n hn h => ?_)⟩
  rw [phase_unit, add_zero, e n hn]

lemma Envelope.iso (r : Envelope Ω p ι A) (e : A.Iso B) : Envelope Ω p ι B := by
  obtain ⟨_,g,r⟩ := r
  refine ⟨_,g,r.mono (fun x k n hn h => ?_)⟩
  rw [← phase_iso _ e]; exact k n hn h


lemma Clean.pull (r : Clean Ω p ι A) (u : Y ⟶ X) [Mono u] :
    Clean Ω p ι (A.pull u) := by
  have i : Function.Injective (fun y : spec Ω ⟶ Y => y ≫ u) :=
    fun _ _ => (cancel_mono u).mp
  exact (i.tendsto_cofinite.eventually r).mono fun y e n hn h => by
    rw [phase_pull]; exact e n hn _

public lemma over_cofinite {α β : Type*} {P : α → Prop} (f : α → β) (h : ∀ᶠ x in cofinite, P x) :
    ∀ᶠ y in cofinite, ∀ x, f x = y → P x := by
  have k : ({x | P x}ᶜ).Finite := h
  exact mem_of_superset (k.image f).compl_mem_cofinite
    (fun y e x w => by_contra fun t => e ⟨x,t,w⟩)

public lemma back {j : Y ⟶ X} (hj : Immersion j) (x : spec Ω ⟶ X)
    (h : GFFixed p n x) (hx : spot x ∈ range (ptMap j)) :
    ∃ y, ∃ _ : GFFixed p n y, y ≫ j = x := by
  obtain ⟨y,rfl⟩ := (spot_lift hj x).mp hx
  have := hj.mono
  exact ⟨_, GFFixed.of_comp j h,rfl⟩

variable (Ω p ι) in
def Patch (A : Adic ℓ etale X) (Z : Set X.Pt) :=
  ∃ B : Adic ℓ etale X, B.Good ∧
    ∀ᶠ x : spec Ω ⟶ X in cofinite, ∀ n, 0 < n → ∀ h : GFFixed p n x,
      (spot x ∈ Z → phase ι A h + phase ι B h = 0) ∧ (spot x ∉ Z → phase ι B h = 0)
lemma Patch.join {Z W : Set X.Pt} (a : Patch Ω p ι A Z) (b : Patch Ω p ι A W)
    (d : Disjoint Z W) : Patch Ω p ι A (Z ∪ W) := by
  obtain ⟨_,g,a⟩ := a
  obtain ⟨_,k,b⟩ := b
  refine ⟨_,g.prod k,(a.and b).mono (fun x e n hn h => ?_)⟩
  rw [phase_prod _ g k]
  have f := e.1 n hn h
  have t := e.2 n hn h
  constructor
  · rintro (y|y)
    · rw [t.2 (disjoint_left.mp d y), add_zero,f.1 y]
    · rw [f.2 (disjoint_left.mp d.symm y), zero_add,t.1 y]
  · intro y
    rw [f.2 (fun z => y (.inl z)), t.2 (fun z => y (.inr z)),add_zero]

lemma patch_immersion [Inputs] [IsScheme X] {j : Y ⟶ X} (hj : Immersion j)
    (a : Envelope Ω p ι (A.pull j)) : Patch Ω p ι A (range (ptMap j)) := by
  obtain ⟨B,g,a⟩ := a
  have e := B.extension (embedded hj)
  refine ⟨_,e.good hj g,(over_cofinite (· ≫ j) a).mono (fun x w n hn h => ?_)⟩
  constructor
  · intro hx
    obtain ⟨y,k,rfl⟩ := back hj x h hx
    rw [← phase_pull _ _ _ k, ← phase_pull _ _ _ k, phase_iso _ e.iso k]
    exact w y rfl n hn k
  · intro hx
    rw [phase, (held e.support).color _ _ hx]
    simp


/-- Noetherian induction, peeling off an integral affine. -/
public lemma peel [NoetherianScheme X] (P : Set X.Pt → Prop) (base : P ∅)
    (step : ∀ Z, IsClosed Z → (∀ V, V ⊂ Z → IsClosed V → P V) →
      ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (j : spec R ⟶ X),
        Immersion j → ∀ U, IsOpen U → range (ptMap j) = Z ∩ U → P Z) :
    P univ := by
  suffices h : ∀ z : Closeds X.Pt, P z from h ⊤
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rcases (z : Set X.Pt).eq_empty_or_nonempty with e | e
    · rwa [e]
    have t : Stratified (fun _ (_ : _ ⟶ X) => True) :=
      .of_forall (fun _ _ => trivial)
    obtain ⟨R,_,_,j,k,-,_,u,g⟩ := t.peel z.isClosed e
    rcases R with @⟨R,r,alg⟩
    obtain rfl : alg = (Ring.toIntAlgebra R) := Subsingleton.elim ..
    exact step _ z.isClosed (fun V h c => ih ⟨_,c⟩ h) R j k _ u g

lemma localize [Inputs] [NoetherianScheme X]
    (h : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (j : spec R ⟶ X),
      Immersion j → ∃ (Y : Spc) (u : Y ⟶ spec R), OpenImm u ∧ Nonempty Y.Pt ∧
        Envelope Ω p ι (A.pull (u ≫ j))) : Envelope Ω p ι A := by
  suffices q : Patch Ω p ι A univ by
    obtain ⟨_,g,t⟩ := q
    exact ⟨_,g,t.mono fun _ y _ hn hx => (y _ hn hx).1 trivial⟩

  refine peel _ ?_ ?_
  · refine ⟨_,Adic.good_unit .., Eventually.of_forall ?_⟩
    intro _ _ _ _
    simp [phase_unit]
  · intro Z c ih R _ _ _ j hj U o e
    obtain ⟨Y,u,k,ne,r⟩ := h R j hj
    obtain ⟨V,v,g⟩ := hj.pt.isInducing.isOpen_iff.mp k.isOpen
    have eq : range (ptMap (u ≫ j)) = Z ∩ (U ∩ V) := by
      rw [ptMap_comp', range_comp, ← g,image_preimage_eq_inter_range,
        e,inter_comm,inter_assoc]
    have w := patch_immersion (k.immersion.comp hj) r
    rw [eq] at w
    have n : (Z ∩ (U ∩ V)).Nonempty := by rw [← eq]; exact range_nonempty _
    obtain ⟨_,z,m⟩ := n
    have d := ih _ ⟨sdiff_subset, fun f => (f z).2 m⟩ (c.sdiff (o.inter v))
    have both := d.join w (disjoint_left.mpr (fun _ l r => l.2 r.2))
    rwa [sdiff_union_inter] at both


lemma phase_ses (a : A.Good) (c : C.Good) {i : A.Hom B} {f : B.Hom C}
    (e : Adic.SES i f) (h : GFFixed p n x) :
    phase ι B h = phase ι A h + phase ι C h := by
  simp [phase,color_ses _ _ e (a.tight _) (c.tight _)]

lemma Envelope.sub (r : Envelope Ω p ι B) (a : A.Good) (b : B.Good)
    {i : A.Hom B} (f : i.Injective) : Envelope Ω p ι A := by
  have k := a.coker b i
  have e : Adic.SES i i.range.π := fun m v =>
    ⟨f m v, i.exact_quot m v, i.range.surjective m v⟩
  obtain ⟨_,g,r⟩ := r
  refine ⟨_, k.prod g, r.mono fun y h m hm hx => ?_⟩
  rw [phase_prod _ k g, ← add_assoc, ← phase_ses a k e hx]
  exact h m hm hx

lemma Clean.quotient (r : Clean Ω p ι A) (a : A.Good) (b : B.Good)
    {f : A.Hom B} (s : f.Surjective) : Envelope Ω p ι B := by
  have k := a.ker b f
  have e : Adic.SES f.ker.ι f := fun m v =>
    ⟨f.ker.injective m v, f.exact_ker m v, s m v⟩
  refine ⟨_, k,r.mono fun y h m hm hx => ?_⟩
  rw [add_comm, ← phase_ses k b e hx]; exact h m hm hx

variable [Inputs] {F : Adic ℓ etale (Lyn X)} [IsScheme X]
    (inv : InvertibleOn X ℓ)
include inv

lemma alternating (a : F.Good) (r : Clean Ω p ι F) :
    ∀ᶠ x : spec Ω ⟶ X in cofinite, ∀ n, 0 < n → ∀ h : GFFixed p n x,
      phase ι (row F 1) h = phase ι (row F 0) h + phase ι (row F 2) h := by
  refine (over_cofinite (· ≫ Lyn.π X) r).mono fun x v n hn h => ?_
  have := finiteGF Ω p n hn.ne'
  let := Fintype.ofFinite (GFSubfield Ω p n)
  have e := congrArg Complex.im (color_refrain ι h F (formula inv h hn a _))
  have rhs (y) (w : y ≫ Lyn.π X = x) (k : GFFixed p n y) :
      (color ι F k).sum.im = 0 := v y w n hn k
  rw [Complex.add_im,Complex.sub_im,Complex.add_im,
    rhs _ (by rw [Category.assoc,Lyn.top_π,Category.comp_id]),
    Complex.im_sum,Finset.sum_eq_zero (fun _ _ => rhs _ (zeta_proj ..) _),add_zero] at e
  unfold phase row
  linarith

lemma odd (a : F.Good) (r : Clean Ω p ι F)
    (h : Envelope Ω p ι (row F 0)) (k : Envelope Ω p ι (row F 2)) :
    Envelope Ω p ι (row F 1) := by
  obtain ⟨_,g,h⟩ := h
  obtain ⟨_,j,k⟩ := k
  refine ⟨_,g.prod j,?_⟩
  filter_upwards [alternating inv a r, h,k] with x e h k
  intro n hn hx
  rw [e n hn hx, phase_prod _ g j, add_add_add_comm, h n hn hx,k n hn hx,add_zero]

lemma even (a : F.Good) (r : Clean Ω p ι F)
    {U} (o : IsOpen U) (k : U ⊆ pane X) (l : ClearOn F U)
    (j : X ⟶ Lyn X) (e : j ≫ Lyn.π X = 𝟙 _) (sec : range (ptMap j) ⊆ U) :
    Envelope Ω p ι (row F 0) ∧ Envelope Ω p ι (row F 2) := by
  constructor
  · have wide : ptMap (Lyn.π X) '' U = univ := by
      refine eq_univ_of_forall fun x => ⟨_,sec (mem_range_self x),?_⟩
      rw [← ptMap_comp, e, ptMap_id]
    obtain ⟨b⟩ := break_open a o
    have ro : Clean Ω p ι b.outer := by
      refine r.mono fun y v n hn h => ?_
      by_cases hy : spot y ∈ U
      · rw [phase,b.east.color _ _ (not_not_intro hy)]; simp
      · rw [phase,b.outside _ _ hy]; exact v n hn h
    have rz : Clean Ω p ι (row b.outer 0) := by
      refine (alternating inv b.goodE ro).mono fun x v n hn h => ?_
      have z (i) : phase ι (row b.outer (i+1)) h = 0 := by
        rw [phase,zero_color _ _ (fun m => margin inv b.east o wide i m _)]; simp
      have eq := v n hn h
      rw [z 0,z 1,add_zero] at eq
      exact eq.symm
    refine rz.envelope.sub (a.row inv _) (b.goodE.row inv _) (i := b.p.image _ _) ?_
    intro m v
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (b.ses.image_exact_middle _ _ m v x).mp hx
    rw [((b.strip o k l).zero inv m v).allEq y 0,map_zero]
  · have : Mono j := ⟨by
      intro _ u v h
      simpa only [Category.assoc,e,Category.comp_id] using congrArg (· ≫ Lyn.π X) h⟩
    have g : Clean Ω p ι (storm inv F) := by
      refine r.mono fun y v n hn h => ?_
      rw [phase,storm,gust_color _ _ a, Multiset.sum_map_mul_left,
        ← show ((↑((p:ℝ)^n)):ℂ) = (p:ℂ)^n by simp, Complex.mul_im,
        Complex.ofReal_im, zero_mul,add_zero]
      apply mul_eq_zero_of_right; simpa [phase] using v n hn h
    obtain ⟨f,s⟩ := gust_exists inv o l
    have eq := (g.pull j).quotient ((storm_good inv a).pull j)
      (((a.row inv 2).pull (Lyn.π X)).pull j)
      (f := f.pull j) (fun m v => s (v.map j) (by rw [Pt.loc_map]; exact sec (mem_range_self _)) m)
    change Envelope _ _ _ ((row F 2).pull (j ≫ Lyn.π X)) at eq
    rw [e] at eq; exact eq


omit inv [Inputs] [IsAlgClosed Ω] in
lemma field_finite (R : Type) [CommRing R] [Finite R] :
    Finite (spec Ω ⟶ spec R) := by
  have := (linearIndependent_monoidHom R Ω).finite
  have : Finite (R →+* Ω) := Finite.of_injective RingHom.toMonoidHom
    (by intro f g h; ext x; exact DFunLike.congr_fun h x)
  exact Finite.of_surjective sp (fun y => ⟨_,sp_ringOfSpec y⟩)


omit [IsScheme X] in
lemma gate_even [NoetherianScheme X] (a : F.Good) (r : Clean Ω p ι F)
    {i} (hi : i = 0 ∨ i = 2) : Envelope Ω p ι (row F i) := by
  apply localize
  intro R _ _ _ j hj
  cases finite_or_infinite R with
  | inl _ =>
    have := field_finite (Ω := Ω) R
    refine ⟨_, 𝟙 _, ?_, inferInstance, Clean.envelope ?_⟩
    · exact OpenImm.of_isIso _
    unfold Clean; rw [Filter.cofinite_eq_bot]; exact eventually_bot
  | inr _ =>
    obtain ⟨U,o,ne,k,l⟩ := fresh (a.pull (Lyn.map j))
    obtain ⟨b,hb⟩ := exists_section o ne
    let z := zeta (𝟙 (spec R)) b
    let u := gate (ptMap z ⁻¹' U)
    let Y := (spec R |>.onSet (ptMap z ⁻¹' U)).space
    have hu := gate_open (o.preimage (continuous_ptMap z))
    have : NoetherianScheme Y := hu.noetherian
    refine ⟨Y,u,hu,?_,?_⟩
    · rw [← range_gate (ptMap z ⁻¹' U)] at hb; obtain ⟨_,x,_⟩ := hb; exact ⟨x⟩
    let sec := (Lyn.pullback u).lift (u ≫ z) (𝟙 _) (by
      rw [Category.assoc,zeta_proj,Category.comp_id,Category.id_comp])
    have k' : ptMap (Lyn.map u) ⁻¹' U ⊆ pane Y :=
      (preimage_mono k).trans (pane_map u).subset
    have hz : range (ptMap sec) ⊆ ptMap (Lyn.map u) ⁻¹' U := by
      rintro _ ⟨x,rfl⟩
      have eq : sec ≫ Lyn.map u = u ≫ z := (Lyn.pullback u).lift_fst ..
      rw [mem_preimage, ← ptMap_comp, eq, ptMap_comp]
      exact (range_gate (ptMap z ⁻¹' U)).subset (mem_range_self x)
    have := (hj.base (Lyn.pullback j).flip).mono
    have := (hu.immersion.base (Lyn.pullback u).flip).mono
    have c := even ((inv.pull j).pull u)
      ((a.pull (Lyn.map j)).pull (Lyn.map u)) ((r.pull _).pull _)
      (o.preimage (continuous_ptMap (Lyn.map u))) k'
      (l.pull _) sec ((Lyn.pullback u).lift_snd ..) hz
    have iso := ((base inv F j i).pull u).trans (base (inv.pull j) _ u i)
    apply Envelope.iso _ iso.symm
    rcases hi with rfl | rfl
    · exact c.1
    · exact c.2

omit [IsScheme X]
variable [NoetherianScheme X]

lemma clean_rows (a : F.Good) (r : Clean Ω p ι F) (i) :
    Envelope Ω p ι (row F i) := by
  have h := gate_even inv a r (.inl rfl)
  have k := gate_even inv a r (.inr rfl)
  match i with
  | 0 => exact h
  | 1 => exact odd inv a r h k
  | 2 => exact k
  | i+3 =>
    apply Clean.envelope
    refine Eventually.of_forall (fun _ _ _ _ => ?_)
    rw [phase,zero_color _ _ (fun n => row_high inv a (by omega) n _)]; simp

public lemma Envelope.row (a : F.Good) (r : Envelope Ω p ι F) (i) :
    Envelope Ω p ι (row F i) := by
  obtain ⟨G,g,t⟩ := r
  have c : Clean Ω p ι (F.prod G) := t.mono fun _ e n hn h => by
    rw [phase_prod _ a g]; exact e n hn h
  have h := clean_rows inv (a.prod g) c i
  have b := a.row inv i
  have d := g.row inv i
  have m := h.iso ⟨_,((F.prod_sumOf G).image (Lyn.π X) i).bijective⟩
  exact m.sub b (b.prod d) (fun n v => (Adic.prod_ses _ _ n v).inj)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
