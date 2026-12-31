module
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import Mathlib.RingTheory.Flat.Basic

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Rows
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Branch
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.LynMargin
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.WingImage
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! Specialization bound at the origin via tensor powers. -/

set_option autoImplicit false
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory NumberTheory.Langlands.AG Space Site Set Function

variable {s : Disk} {ℓ : ℕ} [Fact ℓ.Prime]

namespace Origin

open NumberTheory.Langlands Extensions

variable (s)

abbrev geo := Lyn (spec s.Ω)
abbrev π := Lyn.π (spec s.Ω)
abbrev y := zeta (𝟙 (spec s.Ω)) 0
abbrev v := Lyn.map s.x
abbrev p := (geoPt (y s)).map (v s)
abbrev openSet (U : Set s.line.Pt) := ptMap (v s) ⁻¹' U

lemma yz : y s ≫ v s = s.z 0 := zeta_map _ _ _

lemma base : (y s ≫ v s) ≫ s.proj = s.x := by rw [yz, Disk.z_proj]

lemma square : IsPullback (v s) (π s) s.proj ((y s ≫ v s) ≫ s.proj) := by
  rw [base]; exact Lyn.pullback _


variable [Inputs]

lemma review_eval (inv : InvertibleOn s.base ℓ) (A : Adic ℓ etale s.line) (m)
    (x : (A.obj m).pt (p s)) :
    x ∈ range (((A.review s.proj).pt (p s)).app m) ↔
    ∃ t : ((A.obj m).pull (v s)).Γ, t.val (geoPt (y s)) = x := by
  let P := p s
  let F := A.obj m
  let G := F.pull (v s)
  let L := F.fiberTo s.proj (P.map s.proj) (v s) (π s) (square s).w 0
  have onto : Surjective L :=
    ((ProperBC.adic (Lyn.facts _).proper inv A).to (P.map s.proj) _ _ (square s) 0 m).2

  have eq (z) (t : G.Γ) (e : L z = G.enter t) :
      (F.review s.proj).pt P z = t.val (geoPt (y s)) := by
    have h := F.pull_fiberWing s.proj (P.map s.proj) _ _ (square s).w (y s)
      (𝟙 _) rfl (zeta_proj ..) 0 z
    have g : F.probeSec P ((F.review s.proj).pt P z) = G.gammaPull (y s) t :=
      (F.pull P.x).enter_bijective.1 ((F.review_fiberTo s.proj P z).trans
        (h.symm.trans ((congrArg (G.pullH (y s) 0) e).trans (G.pullH_enter (y s) t))))
    exact (F.probeSec_id P _).symm.trans
      (congrArg (fun a => a.val (geoPt (𝟙 (spec s.Ω)))) g)
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨t,e⟩ := G.enter_bijective.2 (L z)
    exact ⟨_,(eq z t e.symm).symm⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨z,e⟩ := onto (G.enter t)
    exact ⟨z,eq z t e⟩

lemma branched : Branched (geo s) := by
  intro Y j hj t
  have n := ((NormalP.spec _).smooth (Lyn.facts (spec s.Ω)).smooth).etale (Concrete.et hj)
  obtain ⟨U,o,e,h⟩ := n.exists_preirreducible t.loc
  refine ⟨_,_, open_etChart (gate_open o), ?_,
    (Pt.hit_open (gate_open o)).mpr (by rwa [range_gate])⟩

  apply (preirreducibleSpace_iff _).mpr
  have w := ((range_gate U).symm ▸ h : IsPreirreducible (range (ptMap (gate U)))).preimage
    (gate_open o).pt
  rwa [preimage_range] at w

variable {s} {U : Set s.line.Pt}

omit [Inputs] in
lemma op (u : Window s U) : IsOpen (openSet s U) :=
  u.opens.preimage (continuous_ptMap _)

omit [Inputs] in
lemma ne (u : Window s U) : (openSet s U).Nonempty := by
  let z := spot (𝟙 (spec s.Ω))
  obtain ⟨x,hx,e⟩ := u.wide.symm.subset (mem_univ (ptMap s.x z))
  obtain ⟨w,h,-⟩ := (Lyn.pullback s.x).exists_pt x z e
  exact ⟨w,show ptMap (v s) w ∈ U by rwa [h]⟩

def b (u : Window s U) (q : etale.Pt (geo s)) :
    Branch (range (ptMap (gate (openSet s U)))) q := by
  apply Classical.choice
  rw [range_gate]
  exact Branch.acquire (op u) (isCompact_iff_compactSpace.mpr inferInstance)
    ((op u).dense (ne u)) q

lemma marginAbs {F : Sh etale (geo s)} (u : Window s U)
    (z : ∀ q : etale.Pt (geo s), q.loc ∈ openSet s U → Subsingleton (F.pt q)) :
    F.Margin (π s) :=
  Sh.margin_closed (op u).isClosed_compl
    (fun e => e.symm.subset (mem_univ _) (ne u).some_mem)
    (fun q h => z q (not_not.mp h))

abbrev t (u : Window s U) := b u (geoPt (y s))
abbrev q (u : Window s U) := (t u).q.map (v s)

def gen (A : Adic ℓ etale s.line) (u : Window s U) :
    (A.pt (p s)).Hom (A.pt (q u)) where
  app m := (t u).map ((A.obj m).pull (v s))
  comm m x := ((t u).hom ((A.step m).pull (v s)) x).symm

variable (inv : InvertibleOn s.base ℓ)
include inv

lemma review_exact {A : Adic ℓ etale s.line} (u : Window s U)
    (h : Held A s.chart) (l : ClearOn A U) :
    Tower.Exact ((A.review s.proj).pt (p s)) (gen A u) := by
  intro m x
  rw [review_eval s inv]
  let F := (A.obj m).pull (v s)
  have hj := open_etChart (gate_open (op u))
  have apart : (F.pull (gate (openSet s U))).Apart := ((l.pull _).gate m).apart
  constructor
  · intro z
    obtain ⟨M,e,w⟩ := Branch.punctual (branched s) hj apart (b u)
    have ma : M.obj.Margin (π s) :=
      marginAbs u (fun q h => w q (by rwa [range_gate]))

    obtain ⟨r,er⟩ := ma.eval (Lyn.facts _).proper.separated (geoPt (y s))
      ⟨x, by rw [e]; exact z⟩
    exact ⟨M.ι.gamma r, congrArg Subtype.val er⟩
  · rintro ⟨r,rfl⟩
    refine Branch.kill hj apart _ (t u) r.2 ?_
    have c : Held (A.pull (v s)) (pane _) :=
      (h.pull (v s)).mono (pane_map _).subset
    let z := (geoPt (𝟙 (spec s.Ω))).map (Lyn.top _)
    have vz := c z (by rw [Pt.loc_map]; exact top_not _) m
    exact ⟨z,vz.allEq ..⟩

lemma review_surj {A : Adic ℓ etale s.line} (u : Window s U) (h : Held A Uᶜ) :
    ((A.review s.proj).pt (p s)).Surjective := by
  intro m x
  apply (review_eval s inv A m x).mpr
  have ma : ((A.obj m).pull (v s)).Margin (π s) :=
    marginAbs u (fun q e => h.pull _ q (not_not_intro e) m)
  exact ma.eval (Lyn.facts _).proper.separated _ x

def Silent (A : Adic ℓ etale s.line) :=
  ∀ x, ((A.review s.proj).pt (p s)).Q x = 0

variable {A : Adic ℓ etale s.line}

lemma silent (a : A.Good) (u : Window s U)
    (h : Held A s.chart) (l : ClearOn A U) :
    Silent A ↔ Injective (gen A u).Q := by
  have e := (review_exact inv u h l).Q (((a.row inv 0).pull s.proj).finite _)
  rw [injective_iff_map_eq_zero]
  constructor
  · intro r x hx
    obtain ⟨y,rfl⟩ := (e x).mp hx
    exact r y
  · intro k x; exact k _ ((e _).mpr ⟨_,rfl⟩)

lemma Silent.dbl (d : Silent A) (a : A.Good) (u : Window s U)
    (h : Held A s.chart) (l : ClearOn A U) :
    Silent (A.tensor A) := by
  have inj := (silent inv a u h l).mp d
  apply (silent inv (a.tensor a) u (h.tensor A) (l.tensor l)).mpr
  have comm : ((A.tmul A).pt (p s)).Comm ((A.tmul A).pt (q u))
      (gen A u) (gen A u) (gen (A.tensor A) u) :=
    fun m => (t u).pair (((A.tmul A).app m).pull (v s))
  have eq : (gen (A.tensor A) u).Q.comp (TensorProduct.lift ((A.tmul A).pt (p s)).Q) =
      (TensorProduct.lift ((A.tmul A).pt (q u)).Q).comp
        (TensorProduct.map (gen A u).Q (gen A u).Q) := by
    apply LinearMap.ext; intro z; induction z with
    | add _ _ i j => rw [map_add,map_add,i,j]
    | tmul =>
      simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul]
      exact comm.Q _ _


  intro x y e
  obtain ⟨x,rfl⟩ := (a.tensor_Q a _).2 x
  obtain ⟨y,rfl⟩ := (a.tensor_Q a _).2 y
  rw [← LinearMap.comp_apply, eq, ← LinearMap.comp_apply (gen (A.tensor A) u).Q,
    eq, LinearMap.comp_apply, LinearMap.comp_apply] at e
  congr 1
  exact TensorProduct.map_injective_of_flat_flat _ _ inj inj ((a.tensor_Q a _).1 e)


omit inv [Inputs] in
public lemma zero_fixed (s : Disk) : GFFixed s.p s.d (s.z 0) :=
  (gfFixed_zeta s.x_fixed _).mpr (zero_mem _)

variable (ι : ℚ_[ℓ] →+* ℂ)

lemma boundary (d : Silent A) (a : A.Good) (u : Window s U)
    (x : spot (s.z 0) ∉ U) (m : Break A U) :
    color ι A (zero_fixed s) ≤ crown ι m.inner 1 := by
  have g : GFFixed s.p s.d (y s ≫ v s) := by rw [yz]; exact zero_fixed s
  rw [← m.outside ι (zero_fixed s) x, ← color_congr ι _ g (zero_fixed s) (yz s), crown,
    ← color_congr ι _ (g.comp s.proj) s.x_fixed (base s), ← color_pull ι _ s.proj g]
  let f := m.outer.review s.proj
  let i := (m.ses.δimage s.proj 0).pull s.proj
  let r := (m.p.image s.proj 0).pull s.proj
  have w := (m.goodE.row inv 0).pull s.proj
  have := ((m.goodW.row inv 1).pull s.proj).Q (geoPt (y s ≫ v s))
  apply spectrum_factor ι _ _ _ (gf_natural g i) (gf_natural g f)
    ((review_surj inv u m.east).Q (w.finite _))
  intro z hz
  obtain ⟨t,rfl⟩ :=
    (((((m.ses.image_exact_right s.proj 0).pull s.proj).pt (p s)).Q
      (((a.row inv 0).pull s.proj).finite _)) z).mp hz

  change (f.pt (p s)).Q ((r.pt (p s)).Q t) = 0
  rw [← LinearMap.comp_apply, ← Tower.Hom.comp_Q]
  change ((f.comp r).pt _).Q _ = 0
  rw [show f.comp r = _ from m.p.review s.proj]
  change ((m.p.pt _).comp ((A.review s.proj).pt _)).Q _ = 0
  rw [Tower.Hom.comp_Q, LinearMap.comp_apply, d, map_zero]

public lemma bound (a : A.Good) (h : Held A s.chart) (w : crown ι A 0 = 0)
    (u : Window s U) (l : ClearOn A U)
    {B : ℝ} (hB : 0 < B) (b : (leaf ι A).Bound (s.values U) B) :
    ∀ z ∈ color ι A (zero_fixed s), ‖z‖ ≤ B := by
  intro z hz
  by_cases x : spot (s.z 0) ∈ U
  · have e : color ι A (zero_fixed s) = (leaf ι A).pt 1 0 := by
      have eq : ∀ i (k : GFFixed s.p i (s.z 0)), i = s.d →
          color ι A (zero_fixed s) = color ι A k := by rintro _ _ rfl; rfl
      exact eq _ (s.z_fixed (n := 1) 0) (Nat.mul_one _)
    rw [e] at hz
    simpa using b 1 0 x z hz
  have d : Silent A := by
    have q := (color_zero_iff ι s.x_fixed ((a.row inv 0).tight _)).mp w
    have e : (p s).map s.proj = geoPt s.x := congrArg geoPt (base s)
    rw [← e] at q
    intro t
    rw [show t = 0 from q.allEq .., map_zero]
  let R (C : ℝ) (z : ℂ) :=
    0 < C ∧ ∃ A : Adic ℓ etale s.line, A.Good ∧ Held A s.chart ∧ Silent A ∧
      ClearOn A U ∧ (leaf ι A).Bound (s.values U) C ∧ z ∈ color ι A (zero_fixed s)
  refine double_bound (q := s.q) (R := R) ?_ ?_ hB ⟨hB, _, a, h, d, l, b, hz⟩
  · rintro C z ⟨c,A,g,h,d,l,b,hz⟩
    obtain ⟨m⟩ := break_open g u.opens
    refine crude inv m.goodW c.le ?_ (m.strip u.opens u.sub l) _
      (Multiset.mem_of_le (boundary inv ι d g u x m) hz)
    intro n w _ y hy
    change y ∈ color ι m.inner _ at hy
    by_cases v : spot (s.z w) ∈ U
    · rw [m.inside ι _ v] at hy; exact b n w v y hy
    · rw [m.west.color _ _ v] at hy; simp at hy
  · rintro C z ⟨c,A,g,h,d,l,b,hz⟩
    refine ⟨mul_pos c c, _, g.tensor g, h.tensor _, d.dbl inv g u h l,
      l.tensor l, ?_, ?_⟩
    · intro n w hw y hy
      change y ∈ color _ _ _ at hy
      rw [color_tensor _ _ g g, Multiset.mem_tensor] at hy
      obtain ⟨y,hy,y',hy',rfl⟩ := hy
      rw [norm_mul,mul_pow]
      gcongr
      · exact b _ _ hw _ hy
      · exact b _ _ hw _ hy'
    · rw [color_tensor _ _ g g, Multiset.mem_tensor]
      exact ⟨_,hz,_,hz,rfl⟩

end Origin
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
