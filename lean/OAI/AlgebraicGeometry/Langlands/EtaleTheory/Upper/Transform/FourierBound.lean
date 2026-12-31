module
import OAI.NumberTheory.Langlands.AG.Finite

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Rows
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Deck
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Meeting
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Origin.Specialize
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-! Sharp curve bound on a strip, via Fourier transform. -/

set_option autoImplicit false
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
open CategoryTheory NumberTheory.Langlands.AG Space Site Set

variable {ℓ : ℕ}

namespace Transform

open NumberTheory.Langlands.Extensions

section

open scoped TensorProduct

variable {X Y : Spc} {A B C : Adic ℓ etale X}

def Part (A B : Adic ℓ etale X) : Prop :=
  ∃ (i : A.Hom B) (r : B.Hom A), r.comp i = A.id

lemma Part.iso (e : A.Iso B) : Part A B := by
  obtain ⟨f,h⟩ := e
  exact ⟨f,_,h.symm_comp⟩

lemma Part.trans (p : Part A B) (q : Part B C) : Part A C := by
  obtain ⟨i,r,h⟩ := p
  obtain ⟨j,s,k⟩ := q
  refine ⟨j.comp i,r.comp s,?_⟩
  change (r.comp (s.comp j)).comp i = _
  rw [k]; exact h

lemma part_open {j : Y ⟶ X} (e : etale.Embedded j) (a : A.Supported j)
    (b : B.Supported j) (p : Part (A.pull j) (B.pull j)) : Part A B := by
  obtain ⟨i,r,h⟩ := p
  obtain ⟨i,rfl⟩ := e.full_adic a b i
  obtain ⟨r,rfl⟩ := e.full_adic b a r
  exact ⟨i,r,a.ext h⟩


lemma Part.tensor (p : Part A B) (C : Adic ℓ etale X) :
    Part (A.tensor C) (B.tensor C) := by
  obtain ⟨i,r,h⟩ := p
  refine ⟨i.tensor C.id, r.tensor C.id, Adic.tensor_ext ?_⟩
  intro m p x y
  have a := i.tensor_tmul C.id m p x y
  have b := r.tensor_tmul C.id m p ((i.app m).pt p x) y
  have eq : (r.app m).pt p ((i.app m).pt p x) = x :=
    congrArg (fun f => (f.app m).pt p x) h
  rw [eq] at b
  exact (congrArg _ a).trans b

lemma part_action : Part A ((Adic.unit ℓ etale X).tensor A) := by
  apply Part.iso
  apply Adic.Iso.symm
  refine ⟨A.action.tensorLift, fun m p => ?_⟩
  let R := Ab.residue (ℓ^(m+1))
  let V := (A.obj m).pt p
  let f : (R ⊗[ℤ] V) →+ V := (A.action.tensorLift.app m).pt p
  let g : V →ₗ[ℤ] (R ⊗[ℤ] V) := TensorProduct.mk ℤ _ _ 1
  have h (x) : f (g x) = x := (A.action.tensorLift_tmul m p (1:R) x).trans
    ((A.killed m).action_one p x)
  have k : Function.LeftInverse g f := by
    intro z
    induction z with
    | add _ _ i j => rw [map_add,map_add,i,j]
    | tmul x y =>
      obtain ⟨i,rfl⟩ : ∃ i : ℤ, i • (1 : R) = x := by
        obtain ⟨x⟩ := x
        obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
        refine ⟨i, ULift.ext _ _ ?_⟩
        exact zsmul_one i
      rw [TensorProduct.smul_tmul]
      change g (f (g _)) = _
      rw [h]; rfl
  exact ⟨k.injective, fun x => ⟨_,h x⟩⟩

lemma Part.inject {f : X ⟶ Y} (p : Part A B) (i) :
    ∃ g : (A.image f i).Hom (B.image f i), g.Injective := by
  obtain ⟨u,v,h⟩ := p
  have e : (v.image f i).comp (u.image f i) = (A.image f i).id := by
    rw [← Adic.Hom.comp_image,h,Adic.id_image]
  exact ⟨_,fun n p => Function.LeftInverse.injective
    (g := ((v.image f i).app n).pt p) (f := ((u.image f i).app n).pt p)
    (fun x => congrArg (fun g => (g.app n).pt p x) e)⟩

end

variable [Inputs] [Fact ℓ.Prime] (s : Disk)

def K (s : Disk) (ℓ : ℕ) : Adic ℓ etale s.square :=
  (s.song ℓ).extend (embedded s.inc_open.immersion)

omit [Fact ℓ.Prime] in
lemma K_iso : ((K s ℓ).pull s.inc).Iso (s.song ℓ) :=
  ((s.song ℓ).extension _).iso

omit [Fact ℓ.Prime] in
lemma K_held : Held (K s ℓ) (range (ptMap s.inc)) :=
  held ((s.song ℓ).extension _).support

omit [Inputs] in
lemma song_lisse : (s.song ℓ).Lisse := Chorus.lisse _ _ (Tower.finiteLevels_scalar _)

lemma K_clear : ClearOn (K s ℓ) (range (ptMap s.inc)) :=
  clear s.inc_open ((song_lisse s).byIso (K_iso s).symm)

lemma K_good : (K s ℓ).Good :=
  ((song_lisse s).good (fun _ => Chorus.sound _ (Tower.scalar_sound _))).extend
    s.inc_open.immersion _

omit [Fact ℓ.Prime] in
lemma K_split :
    Part (Adic.unit ℓ etale (Bar s.base)) (((K s ℓ).pull (Lyn.map s.bot)).pull
      (Lyn.chart s.base 0)) := by
  change Part _ ((K s ℓ).pull (Lyn.chart s.base 0 ≫ Lyn.map s.bot))
  rw [← s.lip_inc]
  have h := (K_iso (ℓ := ℓ) s).pull s.lip
  have b := Chorus.split_bij (Tower.scalar ℓ) s.blink s.lip_root
  refine Part.trans ?_ (Part.iso (Adic.Iso.trans ⟨_,b⟩ h.symm))
  let j : Chorus.Index s.p := ⟨1,one_ne_zero⟩
  refine ⟨Adic.constMap _ _ (Chorus.put _ j), Adic.constMap _ _ (Chorus.get _ j), ?_⟩
  ext n p x
  exact congrArg (fun f => f.app n x) (Chorus.get_put (Tower.scalar ℓ) j)
variable {s}

def M (A : Adic ℓ etale s.line) := (K s ℓ).tensor (A.pull s.fst)

variable {A : Adic ℓ etale s.line} {U : Set s.line.Pt}

lemma M_good (a : A.Good) : (M A).Good :=
  (K_good _).tensor (a.pull _)

omit [Fact ℓ.Prime] in
lemma part_zero (h : Held A s.chart) :
    Part A ((M A).pull (Lyn.map s.bot)) := by
  rw [M, Adic.pull_tensor,
    show (A.pull s.fst).pull (Lyn.map s.bot) = A from
      show A.pull (Lyn.map s.bot ≫ s.fst) = A by rw [s.bot_fst]; rfl]
  have k := (Lyn.facts s.base).chart_open 0
  apply part_open (embedded k.immersion) (h.support k)
  · apply Held.support _ k
    exact fun p e => (h p e).tensor' _
  rw [Adic.pull_tensor]
  exact part_action.trans ((K_split s).tensor _)

def area (s : Disk) (U : Set s.line.Pt) :=
  ptMap s.fst ⁻¹' U ∩ ptMap s.snd ⁻¹' s.chart

lemma M_strip (t : Strip A U) : Strip (M A) (area s U) := by
  have k : area s U ⊆ range (ptMap s.inc) := by
    rw [s.inc_range]
    exact fun _ h => ⟨h.2,t.inside h.1⟩
  refine ⟨(t.opens.preimage (continuous_ptMap _)).inter
      (s.chart_open.preimage (continuous_ptMap _)), ?_,
    ((K_clear s).mono k).tensor ((t.clear.pull _).mono inter_subset_left),
    ?_⟩
  · rw [← pane_map s.proj]
    exact fun _ h => t.inside h.1
  · intro v hv
    by_cases h : v.loc ∈ range (ptMap s.inc)
    · rw [s.inc_range] at h
      exact (t.held.pull s.fst v (fun e => hv ⟨e,h.1⟩)).tensor' _
    · exact (K_held s v h).tensor _

abbrev N (A : Adic ℓ etale s.line) := (M A).pull s.swap

lemma N_strip (t : Strip A U) : Strip (N A) (ptMap s.swap ⁻¹' area s U) := by
  refine ⟨(M_strip t).opens.preimage (continuous_ptMap _), ?_,
    (M_strip t).clear.pull _, (M_strip t).held.pull _⟩
  rw [← pane_map s.proj]
  intro x hx
  change ptMap s.fst x ∈ s.chart
  rw [← s.swap_snd, ptMap_comp']
  exact hx.2

variable (inv : InvertibleOn s.base ℓ)
include inv

lemma M_row (t : Strip A U) (i) : Held (row (M A) i) s.chart :=
  ((M_strip t).held.row (inv.pull s.proj) i).mono (by rintro _ ⟨_,h,rfl⟩; exact h.2)
lemma N_row (t : Strip A U) (i) : Held (row (N A) i) U := by
  refine ((N_strip t).held.row (inv.pull s.proj) i).mono ?_
  rintro _ ⟨x,h,rfl⟩
  change ptMap s.snd x ∈ U
  rw [← s.swap_fst, ptMap_comp']; exact h.1

variable (ι : ℚ_[ℓ] →+* ℂ) {n : ℕ+}

omit inv [Inputs] in
lemma fixed (u z : s.E n) : GFFixed s.p (s.d*n) (zeta (s.z z) u) :=
  (gfFixed_zeta (s.z_fixed z) _).mpr u.prop

lemma trace {F : Adic ℓ etale s.square} (a : F.Good)
    {S} (t : Strip F S) (z : s.E n) :
    ((leaf ι (row F 2)).pt n z).sum - ((leaf ι (row F 1)).pt n z).sum =
      ∑ u, (color ι F (fixed u z)).sum := by
  have e := color_refrain ι (s.z_fixed z) F
    (formula (inv.pull s.proj) _ (s.dpos n) a _)
  rw [show color ι (row F 0) (s.z_fixed z) = 0 from zero_color _ _
      (fun m => t.zero (inv.pull s.proj) m _),
    t.held.color _ (_ : GFFixed _ _ (_ ≫ Lyn.top _)) (by
      rw [spot_comp]
      exact mt (@t.inside _) (top_not _)),
    Multiset.sum_zero, zero_sub, zero_add, add_comm] at e
  exact e

def kernelSet (A : Adic ℓ etale s.line) (u z : s.E n) :=
  (color ι (s.song ℓ) (s.face_fixed u z)).tensor ((leaf ι A).pt n u)

section
omit inv

lemma M_color (a : A.Good) (u z : s.E n) :
    color ι (M A) (fixed u z) = kernelSet ι A u z := by
  rw [M, color_tensor _ _ (K_good _) (a.pull _), color_pull,
    color_congr ι A _ (s.z_fixed u) (s.zeta_fst ..),
    ← color_congr ι (K s ℓ) ((s.face_fixed u z).comp s.inc) _ (s.face_inc ..),
    ← color_pull _ _ _ (s.face_fixed u z),
    color_iso _ _ (K_iso s)]
  rfl

lemma N_color (a : A.Good) (u z : s.E n) :
    color ι (N A) (fixed z u) = kernelSet ι A u z := by
  rw [N, color_pull, color_congr _ _ _ (fixed u z) (s.zeta_swap ..), M_color ι a]

omit [Inputs] in
lemma kernelSum (u z : s.E n) :
    (kernelSet ι A u z).sum = ((leaf ι A).pt n u).sum * (kernel s.p (u*z) : ℂ) := by
  rw [kernelSet, Multiset.sum_tensor, (s.song_spectrum ι u z).1, mul_comm]

omit [Inputs] in
lemma test (u z : s.E n) {H : Multiset ℂ}
    (e : H ≤ (kernelSet ι A u z).map ((s.p:ℂ)^(s.d*n) * ·)) :
    (leaf ι A).Test u z H := by
  intro _ h
  obtain ⟨_,y,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le e h)
  obtain ⟨b,hb,w,hw,rfl⟩ := Multiset.mem_tensor.mp y
  refine ⟨_,hw,?_⟩
  obtain ⟨k,l⟩ := (s.song_spectrum ι u z).2 b hb

  rw [show (s.p:ℂ)^(s.d*n) = (s.q:ℂ)^n.val from by simp [Disk.q,pow_mul],
    mul_left_comm]
  constructor
  · rw [mul_pow,k,one_mul]
  · rw [← l]
    exact mul_eq_right₀ (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast s.qpos.ne'))
      ((leaf ι A).nz _ _ _ hw))

omit [Inputs] in
lemma mem (u z : s.Ω) (hx : spot (s.z u) ∈ U) :
    spot (zeta (s.z z) u) ∈ area s U := by
  simp only [area, mem_inter_iff,mem_preimage, ← spot_comp,s.zeta_fst,
    Disk.snd,zeta_proj]
  exact ⟨hx,s.z_mem z⟩

end

lemma direct (a : A.Good) (w : Window s U) (t : Strip A U) :
    Leaf.Row (leaf ι A) (leaf ι (row (M A) 1)) (leaf ι (row (M A) 2)) where
  trace n z := by
    refine (trace inv ι (M_good a) (M_strip t) z).trans ?_
    exact Finset.sum_congr rfl (fun u _ =>
      (congrArg Multiset.sum (M_color ι a u z)).trans (kernelSum ι _ _))
  test := by
    refine ⟨_,w.many,fun n u h z => test ι u z ?_⟩
    rw [← M_color ι a u z]
    exact strike ι (inv.pull s.proj) (M_good a) (M_strip t).opens (M_strip t).clear
      (s.z_fixed z) (fixed u z) (zeta_proj (s.z z) u) (mem (U := U) u.val z.val h)

lemma reverse (a : A.Good) (t : Strip A U) :
    Leaf.Opp (leaf ι A) (leaf ι (row (N A) 1)) (leaf ι (row (N A) 2)) where
  trace n u :=
    (trace inv ι ((M_good a).pull _) (N_strip t) u).trans (Finset.sum_congr rfl
      (fun z _ => (congrArg Multiset.sum (N_color ι a u z)).trans (kernelSum ι _ _)))
  test n u z := by
    apply test
    by_cases h : spot (s.z u) ∈ U
    · rw [← N_color ι a u z]
      refine strike ι (inv.pull s.proj) ((M_good a).pull _) (N_strip t).opens
        (N_strip t).clear (s.z_fixed u) (fixed z u) (zeta_proj (s.z u) z) ?_
      rw [mem_preimage, ← spot_comp, s.zeta_swap]
      exact mem (U := U) u.val z.val h
    · change color ι (row (N A) 2) (s.z_fixed u) ≤ _
      rw [(N_row inv t 2).color ι (s.z_fixed u) h]
      exact Multiset.zero_le _

omit [Inputs] inv in
lemma point_bound {R : ℝ} (b : Break A U)
    (h : (leaf ι A).Bound univ R) :
    (leaf ι b.inner).Bound univ R ∧ (leaf ι b.outer).Bound univ R := by
  have k (n) (u : s.E n) :
      (leaf ι A).pt n u =
        (leaf ι b.inner).pt n u + (leaf ι b.outer).pt n u :=
    color_ses ι (s.z_fixed _) b.ses (b.goodW.tight _) (b.goodE.tight _)
  constructor
  · intro n u e z hz; apply h n u e; rw [k]; exact Multiset.mem_add.mpr (.inl hz)
  · intro n u e z hz; apply h n u e; rw [k]; exact Multiset.mem_add.mpr (.inr hz)

lemma combine {R : ℝ} (w : Window s U) (b : Break A U) (i)
    (hR : 0 ≤ R) (h : (leaf ι A).Bound univ R)
    (hi : ∀ z ∈ tip ι A, ‖z‖ ≤ R)
    (inner : ∀ z ∈ crown ι b.inner i, ‖z‖ ≤ R * Real.sqrt s.q ^ i) :
    ∀ z ∈ crown ι A i, ‖z‖ ≤ R * Real.sqrt s.q ^ i := by
  have sub : crown ι A i ≤ crown ι b.inner i + crown ι b.outer i :=
    color_exact ι _ (b.ses.image_exact_middle s.proj i) ((b.goodW.row inv i).tight _)
      ((b.goodE.row inv i).tight _)
  intro z hz
  rcases Multiset.mem_add.mp (Multiset.mem_of_le sub hz) with h' | h'
  · exact inner z h'
  cases i with
  | zero =>
    rw [pow_zero,mul_one]
    refine sparse inv b.goodE hR (point_bound ι b h).2 ?_ w b.east z h'
    rw [tip,b.outside ι _ (mt (@w.sub _) s.infy_not)]
    exact hi
  | succ i =>
    rw [crown,zero_color ι _ (fun n => margin inv b.east w.opens w.wide i n _)] at h'
    simp at h'

lemma detect (a : A.Good) (h : (leaf ι A).Blank univ) (hi : tip ι A = 0) :
    crown ι A 0 = 0 := by
  obtain ⟨U,w,l⟩ := window a
  obtain ⟨b⟩ := break_open a w.opens
  by_contra ne
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero ne
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr (color_ne ι s.x_fixed hz)
  have eq : (0:ℝ) * Real.sqrt s.q ^ 0 = 0 := zero_mul _
  apply pos.not_ge
  rw [← eq]
  refine combine inv ι w b 0 le_rfl ?_ ?_ ?_ z hz
  · intro n u e; rw [h _ _ e]; simp
  · rw [hi]; simp
  · rw [(b.strip w.opens w.sub l).nil inv]; simp

lemma first_zero {F : Adic ℓ etale s.square} {S} (t : Strip F S) (i) :
    crown ι (row F 0) i = 0 := by
  have h : Held (row F 0) ∅ := fun v _ n => t.zero (inv.pull s.proj) n v
  apply (h.row inv i).color
  simp

lemma vanishing (a : A.Good) (t : Strip A U) (x : spot (s.z 0) ∉ U) :
    crown ι (row (M A) 1) 0 = 0 := by
  let f := s.snd ≫ s.proj
  have ng : (N A).Good := (M_good a).pull _
  have tight {F : Adic ℓ etale s.square} (g : F.Good) (i j) :=
    ((g.row (inv.pull s.proj) i).row inv j).tight (geoPt s.x)
  have e : ((M A).image f 1).Iso ((N A).image f 1) := by
    have pr : Proper f := (Lyn.facts _).proper.comp (Lyn.facts _).proper
    have sq : IsPullback s.swap f f (𝟙 _) := .of_horiz_isIso ⟨by
      unfold f
      rw [Category.comp_id, ← Category.assoc, s.swap_snd, s.pb.w]⟩
    exact ⟨_, ProperBC.base_adic pr inv (M A) sq 1⟩
  by_contra h
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
  have hm : z ∈ color ι ((M A).image f 1) s.x_fixed +
      crown ι (row (M A) 0) 2 :=
    Multiset.mem_of_le (color_edge ι _ s.snd s.proj _ (tight (M_good a))) hz
  rw [first_zero inv ι (M_strip t), add_zero, color_iso _ _ e] at hm
  refine color_comp ι _ s.snd s.proj _ (tight ng) 1 (fun _ => False) ?_ z hm
  intro i j ij
  change ∀ z ∈ crown ι (row (N A) i) j, _
  obtain (rfl|rfl) : i = 0 ∨ i = 1 := by omega
  · rw [first_zero inv ι (N_strip t)]; simp
  · obtain rfl : j = 0 := by omega
    have b := (reverse inv ι a t).blank (fun _ => t.held.color ι _ x)
    rw [detect inv ι (ng.row (inv.pull s.proj) _) b
      ((N_row inv t 1).color _ _ (mt (@t.inside _) s.infy_not))]
    simp

lemma at_zero (a : A.Good) (t : Strip A U) :
    crown ι A 1 ≤ color ι (row (M A) 1) (Origin.zero_fixed s) := by
  rw [← color_congr ι _ (s.x_fixed.comp s.bot) (Origin.zero_fixed s) s.x_bot,
    ← color_pull _ _ _ s.x_fixed, color_iso _ _ (base (inv.pull s.proj) _ s.bot 1)]
  obtain ⟨f,h⟩ := (part_zero (t.held.mono t.inside)).inject (f := s.proj) 1
  exact color_of_inj ι s.x_fixed (Tower.Hom.Injective.Q
    (f := f.pt (geoPt s.x)) (fun n => h n _))
    ((((M_good a).pull _).row inv 1).tight _)

variable {B : Adic ℓ etale s.line} {R : ℝ}

lemma sharp (a : A.Good) (b : B.Good) (w : Window s U)
    (t : Strip A U) (t' : Strip B U) (x : spot (s.z 0) ∉ U)
    (real : (leaf ι A).RealPair (leaf ι B) univ)
    (hR : 0 < R) (h : (leaf ι A).Bound univ R) :
    ∀ z ∈ crown ι A 1, ‖z‖ ≤ R * Real.sqrt s.q := by
  have f := direct inv ι a w t
  have g := direct inv ι b w t'
  have c := (M_good a).row (inv.pull s.proj)
  have d := (M_good b).row (inv.pull s.proj)
  obtain ⟨S,hS,p⟩ := f.rare (regular ι (c 2))
  obtain ⟨T,hT,q⟩ := g.rare (regular ι (d 2))
  obtain ⟨n,k⟩ := (regular ι a).bounded
  have pos := mul_pos hR (Real.sqrt_pos.mpr s.qpos)
  obtain ⟨V,v,l,m⟩ := meeting inv (c 1) (d 1) pos.le (Filter.inter_mem hS hT)
    (f.realPair g (fun _ _ y => p _ _ y.1) (fun _ _ y => q _ _ y.2) real)
    (f.mean (fun _ _ y => p _ _ y.1) hR.le h n k)
  intro z hz
  exact Origin.bound inv ι (c 1) (M_row inv t _) (vanishing inv ι a t x) v l pos m z
    (Multiset.mem_of_le (at_zero inv ι a t) hz)

/-- Cohomology bound for P¹ over the finite ground field. -/
public lemma curve (a : A.Good) (b : B.Good) {S : Set s.Ω} (c : S ∈ Filter.cofinite)
    (real : (leaf ι A).RealPair (leaf ι B) S)
    (hR : 0 < R) (h : (leaf ι A).Bound univ R) (hi : ∀ z ∈ tip ι A, ‖z‖ ≤ R) (i : ℕ) :
    ∀ z ∈ crown ι A i, ‖z‖ ≤ R * Real.sqrt s.q ^ i := by
  obtain ⟨_,v,l⟩ := window a
  obtain ⟨_,w,l'⟩ := window b
  have ne : {x : s.Ω | x ≠ 0} ∈ Filter.cofinite := by simp [Filter.mem_cofinite]
  obtain ⟨U,u,k,e⟩ := (v.inter w).avoid (Filter.inter_mem c ne)
  have x : spot (s.z 0) ∉ U := fun hx => (e 1 0 hx).2 rfl
  obtain ⟨m⟩ := break_open a u.opens
  obtain ⟨p⟩ := break_open b u.opens
  have t := m.strip u.opens u.sub (l.mono (k.trans inter_subset_left))
  have t' := p.strip u.opens u.sub (l'.mono (k.trans inter_subset_right))
  have g := (point_bound ι m h).1
  apply combine inv ι u m i hR.le h hi
  match i with
  | 0 => rw [t.nil inv]; simp
  | 1 =>
    rw [pow_one]
    refine sharp inv ι m.goodW p.goodW u t t' x ?_ hR g
    intro n z _
    change ((color ι _ (s.z_fixed z)).sum + (color ι _ (s.z_fixed z)).sum).im = 0
    by_cases h : spot (s.z z) ∈ U
    · rw [m.inside ι _ h,p.inside ι _ h]; exact real n z (e n z h).1
    · rw [m.west.color ι _ h,p.west.color ι _ h]; simp
  | 2 =>
    rw [Real.sq_sqrt s.qpos.le]
    exact second inv m.goodW hR.le g
  | r+3 =>
    rw [crown,zero_color ι _ (fun n => row_high inv m.goodW (by omega) n _)]
    simp

end Transform
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
