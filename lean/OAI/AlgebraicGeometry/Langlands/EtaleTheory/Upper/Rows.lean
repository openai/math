module
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LineDrop
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Prelude
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Wind
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Deck
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.LynMargin
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.OpenZero
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! Row vanishing and H² quotient. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open NumberTheory.Langlands Extensions

open _root_.CategoryTheory AG Space Site

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {n : ℕ} {x : spec Ω ⟶ X}


open Set
variable (ι : ℚ_[ℓ] →+* ℂ)

lemma zero_color {A : Adic ℓ etale X} (h : GFFixed p n x)
    (a : NullAt A (geoPt x)) : color ι A h = 0 := by
  apply color_zero
  apply Tower.subsingleton_Q
  exact a

abbrev pane (X : Spc) := range (ptMap (Lyn.chart X 0))

structure Strip (A : Adic ℓ etale (Lyn X)) (U : Set (Lyn X).Pt) : Prop where
  opens : IsOpen U
  inside : U ⊆ pane X
  clear : ClearOn A U
  held : Held A U

section Relative
variable [Inputs] {U : Set (Lyn X).Pt} {A : Adic ℓ etale (Lyn X)}

lemma pane_open (X : Spc) : IsOpen (pane X) :=
  ((Lyn.facts _).chart_open 0).isOpen

omit [Inputs] in
lemma pane_map (u : Y ⟶ X) : ptMap (Lyn.map u) ⁻¹' pane X = pane Y :=
  (Disk.lyn_affine u).symm


lemma top_not (x : X.Pt) : ptMap (Lyn.top X) x ∉ pane X := by
  rw [pane, (Lyn.facts X).chart_range]
  exact not_not_intro (mem_range_self _)

omit [Inputs] [Fact ℓ.Prime] in
lemma Strip.pull (s : Strip A U) (u : Y ⟶ X) :
    Strip (A.pull (Lyn.map u)) (ptMap (Lyn.map u) ⁻¹' U) :=
  ⟨s.opens.preimage (continuous_ptMap _), (preimage_mono s.inside).trans (pane_map u).subset,
    s.clear.pull _, s.held.pull _⟩

omit [Inputs] in
lemma Break.strip (b : Break A U) (o : IsOpen U) (k : U ⊆ pane X) (a : ClearOn A U) :
    Strip b.inner U := ⟨o,k,b.clear a,b.west⟩

omit [Fact ℓ.Prime] in
private lemma fieldzero
    {K : Type} [Field K] {A : Adic ℓ etale (Lyn (spec K))} {U}
    (s : Strip A U) (m) : Subsingleton ((A.obj m).H 0) := by
  refine (s.clear.gate m).open_zero (gate_open s.opens) ?_ (s.held.gate s.opens m)
  intro onto
  have k := s.inside
  have hx := onto (ptMap (Lyn.top (spec K)) (spot (𝟙 _)))
  exact top_not _ (k ((range_gate U).subset hx))

variable [IsScheme X] (inv : InvertibleOn X ℓ)
include inv

lemma row_high (a : A.Good) {i} (hi : 2 < i) : (row A i).Vanishes :=
  fun m => (LynBeam.line inv (A.killed m) (a.constructible m) i).vanish hi

private lemma row_zero (v : etale.Pt X) (i)
    (h : ∀ m, Subsingleton (((A.obj m).pull (Lyn.map v.x)).H i)) :
    NullAt (row A i) v :=
  fun m => ⟨fun _ _ =>
    ((ProperBC.adic (Lyn.facts X).proper inv A).to v _ _ (Lyn.pullback v.x) i m).1
      ((h m).allEq ..)⟩

lemma Strip.zero (s : Strip A U) : (row A 0).Vanishes :=
  fun m v => row_zero inv v 0 (fun _ => fieldzero (K := v.F) (s.pull v.x) _) m

lemma Held.row (a : Held A U) (i) : Held (row A i) (ptMap (Lyn.π X) '' U) := by
  intro v hv
  apply row_zero inv
  intro m
  apply Sh.Blank.H
  intro w
  refine (a.pull _ w ?_ m)
  intro k
  apply hv
  refine ⟨_,k,?_⟩
  rw [(Lyn.pullback v.x).pt_comm, ← v.loc_eq]

lemma margin (a : Held A Uᶜ) (o : IsOpen U)
    (wide : ptMap (Lyn.π X) '' U = univ) (i) : (row A (i+1)).Vanishes := by
  intro m v
  have ne : (ptMap (Lyn.map v.x) ⁻¹' U).Nonempty := by
    let y := spot (𝟙 (spec v.F))
    obtain ⟨x,hx,e⟩ := wide.symm.subset (mem_univ (ptMap v.x y))
    obtain ⟨z,hz,-⟩ := (Lyn.pullback v.x).exists_pt x y e
    exact ⟨z,by rw [mem_preimage,hz]; exact hx⟩
  refine row_zero inv v (i+1) (fun n => ?_) m
  exact (Sh.margin_closed (K := v.F)
    (o.preimage (continuous_ptMap _)).isClosed_compl
    (fun e => (e.symm.subset (mem_univ _)) ne.some_mem)
    (fun p hp => a.pull _ p hp n)).absolute (Lyn.facts _).proper.separated i

section
omit [Inputs] [IsScheme X]

lemma Wind.good : (Wind inv).Good :=
  Adic.Lisse.good (Wind.lisse inv) (Wind.sound inv)

lemma Wind.one (v : etale.Pt X) : Module.finrank ℚ_[ℓ] ((Wind inv).pt v).Q = 1 := by
  obtain ⟨f,b⟩ := Wind.rank inv v
  rw [(LinearEquiv.ofBijective _ b.Q).finrank_eq, scalar_rank]

lemma wind_color (h : GFFixed p n x) :
    color ι (Wind inv) h = {(p : ℂ)^n} := by
  have := (Wind.good inv).Q (geoPt x)
  have : ((Wind inv).gf h).Q = (p:ℚ_[ℓ]) ^ n • (1 : Module.End ℚ_[ℓ] _) := by
    ext; rw [Wind.gf, ← Nat.cast_pow, LinearMap.smul_apply,
      Nat.cast_smul_eq_nsmul]; rfl
  rw [color, this, spectrum_smul, spectrum_one, Wind.one]; simp

lemma gust_color {B : Adic ℓ etale X} (b : B.Good) (h : GFFixed p n x) :
    color ι ((Wind inv).tensor B) h = (color ι B h).map ((p:ℂ)^n * ·) := by
  rw [color_tensor _ _ (Wind.good inv) b, wind_color, Multiset.singleton_tensor]

end

abbrev storm (inv : InvertibleOn X ℓ) (A : Adic ℓ etale (Lyn X)) :=
  (Wind (inv.pull (Lyn.π X))).tensor A

omit [Inputs] [IsScheme X] in
lemma storm_good (a : A.Good) : (storm inv A).Good :=
  (Wind.good _).tensor a

lemma gust_exists (o : IsOpen U) (l : ClearOn A U) :
    ∃ f : (storm inv A).Hom ((row A 2).pull (Lyn.π X)),
      ∀ v : etale.Pt (Lyn X), v.loc ∈ U → (f.pt v).Surjective := by
  obtain ⟨c⟩ := UniversalCycle.get inv
  refine ⟨(Wind.gust A c).tensorLift, fun v hv => ?_⟩
  obtain ⟨w,rfl⟩ := (Pt.hit_open (p := v) (gate_open o)).mpr (by rw [range_gate]; exact hv)
  exact fun n => Wind.gust_onto A c (gate_open o) l.gate n w

lemma strike (a : A.Good) (o : IsOpen U) (l : ClearOn A U)
    (h : GFFixed p n x) {y : spec Ω ⟶ Lyn X} (g : GFFixed p n y)
    (e : y ≫ Lyn.π X = x) (hy : spot y ∈ U) :
    color ι (row A 2) h ≤ (color ι A g).map ((p:ℂ)^n * ·) := by
  obtain ⟨f,s⟩ := gust_exists inv o l
  subst x
  rw [← gust_color ι (inv.pull (Lyn.π X)) a g,
    ← color_pull ι (row A 2) (Lyn.π X) g]
  exact color_of_surj ι g ((s (geoPt y) (by rw [loc_geo]; exact hy)).Q
    ((storm_good inv a).finite _)) ((storm_good inv a).tight _)

end Relative

lemma fresh [LynFacts] {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {A : Adic ℓ etale (Lyn (spec R))} (a : A.Good) :
    ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ pane (spec R) ∧ ClearOn A U := by
  obtain ⟨B,_,_,j,hj,l,k⟩ := a.stratified.line
  refine ⟨_, hj.isOpen, range_nonempty _, ?_, clear hj l⟩
  rw [pane, (Lyn.facts _).chart_range]
  rintro _ ⟨x,rfl⟩
  exact k x

open Filter

variable {s : Disk} {U V : Set s.line.Pt} {A : Adic ℓ etale s.line}

structure Window (s : Disk) (U : Set s.line.Pt) : Prop where
  opens : IsOpen U
  ne : U.Nonempty
  sub : U ⊆ s.chart

lemma Window.wide (u : Window s U) : ptMap s.proj '' U = univ := by
  obtain ⟨x,hx⟩ := u.ne
  have : Subsingleton s.base.Pt := by
    refine ⟨fun a b => ?_⟩
    simpa using (spot_eq (𝟙 s.base) a).symm.trans (spot_eq (𝟙 s.base) b)
  exact eq_univ_of_forall fun _ => ⟨_,hx, Subsingleton.elim ..⟩

variable [Inputs]

lemma window (a : A.Good) : ∃ U, Window s U ∧ ClearOn A U := by
  obtain ⟨_,o,e,p,c⟩ := fresh a
  exact ⟨_,⟨o,e,p⟩,c⟩


namespace Window

lemma restrict (u : Window s U) (o : IsOpen V) (e : V.Nonempty) :
    Window s (U ∩ V) :=
  ⟨u.opens.inter o, (o.dense e).inter_open_nonempty U u.opens u.ne, inter_subset_left.trans u.sub⟩

lemma inter (u : Window s U) (v : Window s V) : Window s (U ∩ V) :=
  u.restrict v.opens v.ne

lemma avoid (u : Window s U) {S : Set s.Ω} (h : S ∈ cofinite) :
    ∃ V, Window s V ∧ V ⊆ U ∧ ∀ m (a : s.E m), a.val ∈ s.values V → a.val ∈ S := by
  obtain ⟨_,o,e,k⟩ := s.avoiding _ h
  exact ⟨_, u.restrict o e, inter_subset_left, fun _ _ hx => k _ _ hx.2⟩

lemma many (u : Window s U) : s.values U ∈ cofinite :=
  s.values_cofinite u.opens u.ne

lemma path (u : Window s U) : etale.PathBase (s.line.onSet U).space := by
  have : Nonempty (s.line.onSet U).space.Pt := by
    obtain ⟨_,z,_⟩ := (range_gate U).symm ▸ u.ne
    exact ⟨z⟩
  have := (gate_open u.opens).pt.irreducibleSpace
  have := (gate_open u.opens).noetherian
  exact etale.pathBase _

end Window

lemma regular (a : A.Good) : (leaf ι A).Regular := by
  obtain ⟨U,u,l⟩ := window a
  have := u.path.conn
  let q : etale.Pt (s.line.onSet U).space := Classical.ofNonempty
  refine ⟨Module.finrank ℚ_[ℓ] ((A.pull (gate U)).pt q).Q, _, u.many, fun m x hx => ?_⟩
  have : (geoPt (s.z x)).Hit (gate U) := (Pt.hit_open (gate_open u.opens)).mpr
    (by rw [loc_geo,range_gate]; exact hx)
  obtain ⟨p,e⟩ := this
  obtain ⟨g⟩ := u.path.journey p q
  rw [leaf, color_card, ← e]
  exact (LinearEquiv.ofBijective _ (l.gate.via_bijective g).Q).finrank_eq

variable {ι} (inv : InvertibleOn s.base ℓ)
include inv

lemma verse (a : A.Good) (m : ℕ+) :
    (crown ι A 0).powerSum m - (crown ι A 1).powerSum m + (crown ι A 2).powerSum m =
      (tip ι A).powerSum m + ∑ u, ((leaf ι A).pt m u).sum :=
  refrain_disk ι A m (formula inv _ (s.dpos m) a _)

lemma second {B : ℝ} (a : A.Good) (hB : 0 ≤ B) (b : (leaf ι A).Bound univ B) :
    ∀ z ∈ crown ι A 2, ‖z‖ ≤ B * s.q := by
  obtain ⟨_,u,l⟩ := window a
  obtain ⟨m,x,hx⟩ := s.many _ u.many
  have k := strike ι inv a u.opens l (s.x_fixed.mul m) (s.z_fixed x) (s.z_proj _) hx
  rw [color_pow ι s.x_fixed] at k
  intro z hz
  apply le_of_pow_le_pow_left₀ m.pos.ne' (mul_nonneg hB s.qpos.le)
  obtain ⟨w,hw,e⟩ := Multiset.mem_map.mp (Multiset.mem_of_le k
    (Multiset.mem_map.mpr ⟨_,hz,rfl⟩))
  rw [← norm_pow, ← e, norm_mul, norm_pow, Complex.norm_natCast, pow_mul,
    mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (b m x trivial w hw) (pow_nonneg s.qpos.le _)

omit inv in
lemma Strip.tip (t : Strip A U) : tip ι A = 0 :=
  t.held.color ι _ (mt (fun h => t.inside h) s.infy_not)

lemma Strip.nil (t : Strip A U) : crown ι A 0 = 0 :=
  zero_color ι _ (fun n => t.zero inv n _)

lemma crude {B : ℝ} (a : A.Good) (hB : 0 ≤ B) (b : (leaf ι A).Bound univ B)
    (t : Strip A U) :
    ∀ z ∈ crown ι A 1, ‖z‖ ≤ B * s.q :=
  Leaf.crude _ _ hB b (regular ι a) (second inv a hB b) (by
    intro m
    rw [sub_eq_add_neg,add_comm]
    simpa [t.tip, t.nil inv] using verse (ι := ι) inv a m)

lemma sparse {B : ℝ} (a : A.Good) (hB : 0 ≤ B) (b : (leaf ι A).Bound univ B)
    (bi : ∀ z ∈ tip ι A, ‖z‖ ≤ B)
    (u : Window s U) (h : Held A Uᶜ) :
    ∀ z ∈ crown ι A 0, ‖z‖ ≤ B := by
  have rare : (leaf ι A).Rare :=
    ⟨_,u.many,fun _ _ e => h.color ι _ (not_not_intro e)⟩
  have hi (i) : crown ι A (i+1) = 0 :=
    zero_color ι _ (fun n => margin inv h u.opens u.wide i n _)
  exact Leaf.sparse _ _ hB b (regular ι a) rare bi fun m => by
    simpa [hi 0,hi 1] using verse (ι := ι) inv a m

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
