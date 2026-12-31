module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Polish

/-!
# Symbolic transport systems

We say a matrix-valued symbol is singing on a region if it admits a positive metric
with *strict* decay there for the corresponding linear transport problem. Costs are
measured against a budget: in particular neither positivity nor decay may be
negligible.

Here we develop some basic operations, including assembly of block-triangular
systems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

section

open Ultra RM Action Years _root_.Matrix WGeo.Ray
open _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Glyph (ι : Type) := Panel (Matrix ι ι ℝ)
abbrev Row (ι : Type) := Panel (ι → ℝ)

instance : Nonempty Spot :=
  ⟨⟨true,(0,1),0⟩⟩

lemma Ink.bounds [HPeriod] {f : Hy (Panel E)} {a : Hy ℝ} (hf : Ink b a 0 f)
    {x : Hy Spot} (hx : Ev x.valid) : ‖f x‖ ≲[b] a := by
  have e : Ev (f x.view = f x) := (hf.law.and hx).mono fun h => h.1.unit h.2
  vgrow [hf.val _ (hx.mono fun h => Spot.view_unit h),e]

def turnL : Matrix ι κ ℝ →L[ℝ] Matrix κ ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := transpose_add
      map_smul' := transpose_smul }

section
variable [StagePt]

lemma C1.rate {f : Panel E} {x : Spot} (hf : C1 f x) (s : Sense) :
    HasDerivAt (fun t => f (run x (drive s x) t)) (H s f x) 0 := by
  rw [H_eq_slope]; exact hf.line _

def loss (s : Sense) (A M : Glyph ι) : Glyph ι :=
  fun x => -(H s M x + M x * A x + (A x)ᵀ * M x)

lemma loss_symm (s : Sense) (A : Glyph ι) {M : Glyph ι}
    (h : ∀ x : Spot, x.valid → (M x).IsSymm)
    {x : Spot} (hx : x.valid) (r : C1 M x) :
    (loss s A M x).IsSymm := by
  have d := r.rate s
  have q := turnL.hasFDerivAt.comp_hasDerivAt 0 d
  have a : (H s M x)ᵀ = H s M x :=
    q.unique (d.congr_of_eventuallyEq ((valid_run hx (drive s x)).mono fun _ ht => h _ ht))
  unfold loss Matrix.IsSymm
  rw [transpose_neg,transpose_add,transpose_add,transpose_mul,transpose_mul,
    transpose_transpose,(h _ hx).eq,a,add_right_comm]

end

section
variable [HPeriod]

/-- A strict metric. -/
structure Lyre (b : Budget) (M : Hy (Glyph ι)) : Prop where
  ink : Ink b 1 0 M
  clear : Ev (Clear M)
  strong {x : Hy Spot} : Ev x.valid → Strong b (M x)

namespace Lyre
variable {M : Hy (Glyph ι)} (h : Lyre b M)
include h

lemma symm : Ev (∀ x : Spot, x.valid → (M x).IsSymm) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.strong hx).symm

lemma loss_symm [Stage] (s : Sense) (A : Hy (Glyph ι)) {x : Hy Spot} (hx : Ev x.valid) :
    Ev (loss s A M x).IsSymm := by
  filter_upwards [hx,h.symm,h.ink.reg] with _ hx e r
  exact Rays.loss_symm s A e hx (r _ hx)

lemma lower :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≐[b] 1 ∧ Ev (∀ x : Spot, x.valid → Lower δ (M x)) :=
  Strong.uniform _ _ fun _ => h.strong

lemma inverse [DecidableEq ι] :
    ∃ K : Hy (Glyph ι), Ink b 1 0 K ∧ Ev (∀ x : Spot, x.valid → M x * K x = 1) := by
  obtain ⟨_,p,d,l⟩ := h.lower
  obtain ⟨K,i,e⟩ := h.ink.inverse d p
  exact ⟨K,i,(l.and e).mono fun a x hx => a.2 x (a.1 x hx)⟩

lemma smul {f : Hy (Panel ℝ)} (i : Ink b 1 0 f) (c : Ev (Clear f))
    (p : ∀ x : Hy Spot, Ev x.valid → Heavy b (f x)) :
    Lyre b (fun x => f x • M x) where
  ink := i.smul h.ink
  clear := by
    filter_upwards [c,h.clear] with _ c e x u
    simp only [c _ u,e _ u]
  strong hx := (h.strong hx).smul (p _ hx)

omit h in
lemma one [DecidableEq ι] : Lyre b (fun _ => (1 : Matrix ι ι ℝ)) :=
  ⟨.fixed 1,.of_forall (fun _ _ => rfl),fun _ => .one⟩

end Lyre

variable [Stage]

def sings (b : Budget) (s : Sense) (zone : Hy (Spot → Prop)) (A M : Hy (Glyph ι)) : Prop :=
  ∀ ⦃x : Hy Spot⦄, Ev x.valid → Ev (zone x) → Strong b (loss s A M x)

structure Song (b : Budget) (s : Sense) (zone : Hy (Spot → Prop)) (A : Hy (Glyph ι)) : Prop where
  ink : Ink b 1 0 A
  metric : ∃ M : Hy (Glyph ι), Lyre b M ∧ sings b s zone A M

end

section
variable [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]
  {M : Hy (Glyph ι)}

lemma Lyre.transport (h : Lyre b M) (s : Sense) : Ink b 1 0 (H s M) :=
  h.ink.trans s h.clear

lemma Lyre.ink_loss (h : Lyre b M) (s : Sense) {A : Hy (Glyph ι)}
    (i : Ink b 1 0 A) : Ink b 1 0 (loss s A M) :=
  (((h.transport s).add (h.ink.mm i)).add (i.transpose.mm h.ink)).neg

end

/-! ## Strict metrics on a direct sum -/

/-- To find an affordable penalty parameter producing a coercive family,
verify that for each *huge* positive choice the resulting family is
coercive. -/
lemma penalize {X : Type} [Nonempty X] {p : Hy (X → Prop)}
    (M : Hy (ℝ → X → Matrix ι ι ℝ))
    (h : ∀ k : Hy ℝ, Ev (0 < k) → 1 ≺[b] k →
      ∀ x : Hy X, Ev (p x) → Strong b (M k x)) :
    ∃ k : Hy ℝ, Heavy b k ∧ k ≲[b] 1 ∧ ∀ x : Hy X, Ev (p x) → Strong b (M k x) := by
  obtain ⟨δ,hp,hd,u⟩ := finite_threshold (b := b)
    (fun r => ∀ x, p x → Lower r (M r⁻¹ x))
    (fun r hp hr => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (h r⁻¹ (by ugrow [hp]) (by ugrow [hp,hr]) x hx).lower hr)
  exact ⟨δ⁻¹,.inv hp hd.1,by ugrow [hd],fun x hx =>
    .of_lower (((u.and hp).and hx).mono fun ⟨⟨l,p⟩,h⟩ => l _ p le_rfl x h) ⟨hp,hd.2⟩⟩

lemma Heavy.penalty {k a r : Hy ℝ} (hp : Ev (0 < k)) (hk : 1 ≺[b] k)
    (ha : Ev (0 ≤ a)) (g : r ≲[b] 1) (h : a ≺[b] 1 → Heavy b r) :
    Heavy b (r + k * a) := by
  by_cases d : 1 ≲[b] a
  · constructor <;> ugrow [hp,hk,ha,g,d]
  exact (h d).mono ((hp.and ha).mono fun ⟨p,e⟩ =>
    le_add_of_nonneg_right (mul_nonneg p.le e))

lemma Strong.penalty {k a : Hy ℝ} (hp : Ev (0 < k)) (hk : 1 ≺[b] k) (ha : Ev (0 ≤ a))
    {M N : Hy (Matrix ι ι ℝ)} (n : Strong b N) (e : Ev M.IsSymm)
    (g : ‖M‖ ≲[b] 1) (h : a ≺[b] 1 → Strong b M) :
    Strong b (M + (k*a) • N) where
  symm := (e.and n.symm).mono fun ⟨e,d⟩ => e.add (d.smul _)
  bound {v} hv := by
    simp only [Q_add,Q_smul,mul_assoc]
    have q := n.bound hv
    exact .penalty hp hk (by ugrow [ha,q.pos]) (by ugrow [Q_bound M v,g,hv])
      (fun d => (h (by ugrow [q.low,d])).bound hv)

lemma Strong.detect {M : Hy (Matrix ι ι ℝ)} (h : Strong b M) {v : Hy (ι → ℝ)}
    (hv : ‖v‖ ≲[b] 1) (d : Q M v ≺[b] 1) : ‖v‖ ≺[b] 1 :=
  fun lo => d (h.bound ⟨hv,lo⟩).low

section
variable (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix ι κ ℝ)
  (x : ι ⊕ κ → ℝ)

def leftV : (ι ⊕ κ → ℝ) →L[ℝ] (ι → ℝ) :=
  .pi fun i => .proj (.inl i)

def rightV : (ι ⊕ κ → ℝ) →L[ℝ] (κ → ℝ) :=
  .pi fun i => .proj (.inr i)

lemma split_dot (a : ι → ℝ) (b : κ → ℝ) :
    x ⬝ᵥ Sum.elim a b = leftV x ⬝ᵥ a + rightV x ⬝ᵥ b := by
  rw [dotProduct,Fintype.sum_sum_type]; rfl

lemma split_Q : Q (fromBlocks A D C B) x =
    Q A (leftV x) + Q B (rightV x)
      + (rightV x ⬝ᵥ C *ᵥ leftV x + leftV x ⬝ᵥ D *ᵥ rightV x) := by
  rw [Q,fromBlocks_mulVec,split_dot,dotProduct_add,dotProduct_add]
  rw [show x ∘ Sum.inl = leftV x from rfl, show x ∘ Sum.inr = rightV x from rfl]
  unfold Q
  abel

lemma sum_norm : ‖x‖ ≤ max ‖leftV x‖ ‖rightV x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  rintro (i|i)
  · exact (norm_le_pi_norm (leftV x) i).trans (le_max_left ..)
  · exact (norm_le_pi_norm (rightV x) i).trans (le_max_right ..)
end

lemma large_right {x : Hy (ι ⊕ κ → ℝ)} (hx : ‖x‖ ≐[b] 1)
    (h : ‖leftV x‖ ≺[b] 1) : ‖rightV x‖ ≐[b] 1 := by
  have t : Ev (‖x‖ ≤ ‖leftV x‖ + ‖rightV x‖) := .of_forall ((sum_norm _).trans
    (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))))
  vgrow [t,hx,h]

namespace Strong
variable {A : Hy (Matrix ι ι ℝ)} {B : Hy (Matrix κ κ ℝ)}

lemma pair (ha : Strong b A) (hb : Strong b B) :
    Strong b (fromBlocks A 0 0 B) where
  symm := by
    filter_upwards [ha.symm,hb.symm] with _ ha hb
    rw [Matrix.IsSymm,fromBlocks_transpose,ha.eq,hb.eq,transpose_zero,transpose_zero]
  bound {x} hx := by
    simp only [split_Q,zero_mulVec,dotProduct_zero,add_zero]
    by_cases h : 1 ≲[b] ‖leftV x‖
    · exact (ha.bound ⟨by vgrow [hx],h⟩).mono (hb.nonneg.mono fun n =>
        le_add_of_nonneg_right (n _))
    · exact (hb.bound (large_right hx h)).mono (ha.nonneg.mono fun n =>
        le_add_of_nonneg_left (n _))

lemma pair_mixed {k : Hy ℝ} (hp : Ev (0 < k)) (hk : 1 ≺[b] k)
    (ha : Strong b A) (hb : Strong b B) (g : ‖B‖ ≲[b] 1)
    {C : Hy (Matrix κ ι ℝ)} {D : Hy (Matrix ι κ ℝ)} (e : Ev (Cᵀ = D))
    (c : ‖C‖ ≲[b] 1) (d : ‖D‖ ≲[b] 1) :
    Strong b (fromBlocks (k • A) D C B) where
  symm := by
    filter_upwards [ha.symm,hb.symm,e] with _ ha hb e
    rw [Matrix.IsSymm,fromBlocks_transpose,(ha.smul _).eq,hb.eq,← e,transpose_transpose]
  bound {x} hx := by
    simp only [split_Q,Q_smul,add_assoc]
    refine (Heavy.congr ?_ (.of_forall (add_comm _ _)))
    let u : Hy (ι → ℝ) := leftV x
    let v : Hy (κ → ℝ) := rightV x
    let z : Hy ℝ := v ⬝ᵥ C *ᵥ u + u ⬝ᵥ D *ᵥ v
    change Heavy b (Q B v + z + k * Q A u)
    have hu : ‖u‖ ≲[b] 1 := by unfold u; vgrow [hx]
    have hv : ‖v‖ ≲[b] 1 := by unfold v; vgrow [hx]
    have hz : z ≲[b] ‖u‖ := by
      unfold z
      ugrow [dot_bound v (C *ᵥ u),mv_bound C u,dot_bound u (D *ᵥ v),mv_bound D v,c,d,hv]
    refine .penalty hp hk (ha.nonneg.mono fun n => n _)
      (by ugrow [Q_bound B v,g,hv,hz,hu]) (fun h => ?_)
    have lo := ha.detect hu h
    have high : ‖v‖ ≐[b] 1 := large_right hx lo
    refine (hb.bound high).near ?_
    simp only [sub_add_cancel_left]
    ugrow [hz,lo]

end Strong

/-! ## Triangular assembly -/

abbrev Cross (ι κ : Type) := Panel (Matrix κ ι ℝ)

def tri (A : Glyph ι) (B : Glyph κ) (C : Cross ι κ) : Glyph (ι ⊕ κ) :=
  fun x => fromBlocks (A x) 0 (C x) (B x)

def pair (A : Glyph ι) (B : Glyph κ) : Glyph (ι ⊕ κ) :=
  tri A B (fun _ => 0)

lemma Ink.tri [HPeriod] {A : Hy (Glyph ι)} {B : Hy (Glyph κ)} {C : Hy (Cross ι κ)}
    (ha : Ink b 1 0 A) (hb : Ink b 1 0 B) (hc : Ink b 1 0 C) :
    Ink b 1 0 (tri A B C) := by
  apply Ink.matrix
  rintro (i|i) (j|j)
  · exact ha.entry i j
  · exact .zero
  · exact hc.entry i j
  · exact hb.entry i j

lemma Lyre.pair [HPeriod] {A : Hy (Glyph ι)} {B : Hy (Glyph κ)}
    (ha : Lyre b A) (hb : Lyre b B) : Lyre b (pair A B) where
  ink := ha.ink.tri hb.ink .zero
  clear := by
    filter_upwards [ha.clear,hb.clear] with _ ha hb x u
    simp [Rays.pair,tri,ha x u,hb x u]
  strong hx := (ha.strong hx).pair (hb.strong hx)

def pairL :
    Matrix ι ι ℝ × Matrix κ κ ℝ →L[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => fromBlocks p.1 0 0 p.2
      map_add' := by intros; rw [fromBlocks_add,add_zero,add_zero]; rfl
      map_smul' := by intros; rw [fromBlocks_smul,smul_zero,smul_zero]; rfl }

section
variable [StagePt]
  (s : Sense) (A : Glyph ι) (B : Glyph κ) (C : Cross ι κ) (M : Glyph ι) (N : Glyph κ)

def duet (k : ℝ) : Glyph (ι ⊕ κ) :=
  fun x => fromBlocks (k • loss s A M x) (-((C x)ᵀ * N x))
    (-(N x * C x)) (loss s B N x)

lemma loss_pair (k : ℝ) {x : Spot} (h : C1 M x) (l : C1 N x)
    (hp : C1 (pair (k • M) N) x) :
    loss s (tri A B C) (pair (k • M) N) x = duet s A B C M N k x := by
  have d : H s (pair (k • M) N) x = fromBlocks (k • H s M x) 0 0 (H s N x) :=
    let r := (pairL (ι := ι) (κ := κ)).hasFDerivAt.comp_hasDerivAt 0
      (((h.rate s).const_smul k).prodMk (l.rate s))
    (hp.rate s).unique r
  simp only [loss,duet,d]
  simp [pair,tri,fromBlocks_multiply,fromBlocks_transpose,fromBlocks_add,fromBlocks_neg,smul_add]

end

theorem Song.tri [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]
    {s : Sense} {zone : Hy (Spot → Prop)}
    {A : Hy (Glyph ι)} {B : Hy (Glyph κ)} {C : Hy (Cross ι κ)}
    (ha : Song b s zone A) (hb : Song b s zone B)
    (hc : Ink b 1 0 C) :
    Song b s zone (tri A B C) where
  ink := ha.ink.tri hb.ink hc
  metric := by
    obtain ⟨M,m,r⟩ := ha.metric
    obtain ⟨N,n,t⟩ := hb.metric
    obtain ⟨k,hk,g,l⟩ := penalize (b := b) (p := fun x => x.valid ∧ zone x)
      (duet s A B C M N)
      (by
        intro k hp hk x hx
        obtain ⟨hx,hz⟩ := ev_and.mp hx
        exact .pair_mixed hp hk (r hx hz) (t hx hz)
          ((n.ink_loss s hb.ink).bounds hx)
          ((n.strong hx).symm.mono fun e => by rw [transpose_neg,transpose_mul,e.eq])
          ((n.ink.mm hc).neg.bounds hx) ((hc.transpose.mm n.ink).neg.bounds hx))
    have h : Lyre b (pair (k • M) N) :=
      (m.smul (.scalar g) (.of_forall (fun _ _ => rfl)) (fun _ _ => hk)).pair n
    refine ⟨_,h,fun {x} hx hz => (l x (hx.and hz)).congr ?_⟩
    filter_upwards [hx,m.ink.reg,n.ink.reg,h.ink.reg] with _ hx r t e
    exact (loss_pair _ _ _ _ _ _ _ (r _ hx) (t _ hx) (e _ hx)).symm

/-! ## Attaching weighted columns -/

/-- A candidate column of order one, transported with shared scalar weight
`μ`, matrix `A`, source column `R` and possible additional error a multiple
of dispersion. The matrix sings on the given zone. -/
structure Melody [HPeriod] [Stage] (b : Budget) (s : Sense) (μ : Hy (Panel ℝ))
    (zone : Hy (Spot → Prop)) (v R : Hy (Row ι)) : Prop where
  ink : Ink b 1 1 v
  clear : Ev (Clear v)
  song :
    ∃ (A : Hy (Glyph ι)) (B : Hy (Row ι)), Song b s zone A ∧ Ink b 1 0 B ∧
      Ev (∀ x : Spot, x.valid →
        H s v x = A x *ᵥ v x + μ x • v x + paint s x • B x + R x)

def jointRow (f : Row ι) (g : Row κ) : Row (ι ⊕ κ) :=
  fun x => Sum.elim (f x) (g x)

lemma Ink.jointRow [HPeriod] {f : Hy (Row ι)} {g : Hy (Row κ)} {m : ℤ}
    (hf : Ink b 1 m f) (hg : Ink b 1 m g) : Ink b 1 m (jointRow f g) := by
  apply Ink.pi
  rintro (i|i)
  · exact hf.apply i
  · exact hg.apply i

lemma tri_left (A : Glyph ι) (B : Glyph κ) (C : Cross ι κ) (x : Spot) (v : ι ⊕ κ → ℝ) :
    leftV (tri A B C x *ᵥ v) = A x *ᵥ leftV v := by
  rw [tri,fromBlocks_mulVec,zero_mulVec,add_zero]
  rfl

lemma tri_right (A : Glyph ι) (B : Glyph κ) (C : Cross ι κ) (x : Spot) (v : ι ⊕ κ → ℝ) :
    rightV (tri A B C x *ᵥ v) = C x *ᵥ leftV v + B x *ᵥ rightV v := by
  rw [tri,fromBlocks_mulVec]; rfl

lemma halves_ext {x y : ι ⊕ κ → ℝ} (h : leftV x = leftV y) (g : rightV x = rightV y) :
    x = y := by
  apply funext
  rintro (i|i)
  · exact congrFun h i
  · exact congrFun g i

theorem Melody.tri [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]
    {s : Sense} {μ : Hy (Panel ℝ)} {zone : Hy (Spot → Prop)}
    {v R : Hy (Row ι)} {w T : Hy (Row κ)} {C : Hy (Cross ι κ)} {U : Hy (Row (ι ⊕ κ))}
    (hv : Melody b s μ zone v R) (hw : Melody b s μ zone w T) (c : Ink b 1 0 C)
    (e : Ev (∀ x, R x = leftV (U x) ∧ T x = C x *ᵥ v x + rightV (U x))) :
    Melody b s μ zone (jointRow v w) U where
  ink := hv.ink.jointRow hw.ink
  clear := by
    filter_upwards [hv.clear,hw.clear] with _ h g x u
    rw [jointRow,jointRow,h,g]
  song := by
    obtain ⟨A,L,a,l,h⟩ := hv.song
    obtain ⟨B,K,d,k,g⟩ := hw.song
    refine ⟨_,_,a.tri d c,l.jointRow k,?_⟩
    filter_upwards [(hv.ink.jointRow hw.ink).reg,h,g,e] with _ r h g e x hx
    apply halves_ext
    · rw [← (r x hx).H_map, map_add,map_add,map_add,map_smul,map_smul,tri_left,
        ← (e x).1]
      exact h x hx
    · rw [← (r x hx).H_map, map_add,map_add,map_add,map_smul,map_smul,tri_right]
      change H s w x =
        C x *ᵥ v x + B x *ᵥ w x + μ x • w x + paint s x • K x + rightV (U x)
      rw [g x hx,(e x).2]
      abel

theorem Melody.triple [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]
    {ν : Type} [Fintype ν]
    {s : Sense} {μ : Hy (Panel ℝ)} {zone : Hy (Spot → Prop)}
    {v : Hy (Row ι)} {w : Hy (Row κ)} {u : Hy (Row ν)} {C : Hy (Cross ι κ)}
    (hv : Melody b s μ zone v 0)
    (hw : Melody b s μ zone w (fun x => C x *ᵥ v x)) (c : Ink b 1 0 C)
    (hu : Melody b s μ zone u 0) :
    Melody b s μ zone (jointRow v (jointRow w u)) 0 := by
  let T : Hy (Row (κ ⊕ ν)) := jointRow (fun x => C x *ᵥ v x) 0
  have g : Melody b s μ zone (jointRow w u) T :=
    hw.tri hu .zero (.of_forall (fun _ => ⟨rfl,by rw [zero_mulVec,zero_add]; rfl⟩))
  let D : Hy (Cross ι (κ ⊕ ν)) := fun x => of (Sum.elim (C x) 0)
  have d : Ink b 1 0 D := by
    apply Ink.matrix
    rintro (i|i) j
    · exact c.entry i j
    · exact .zero
  refine hv.tri g d (.of_forall ?_)
  intro _ x
  refine ⟨rfl,?_⟩
  change T x = D x *ᵥ v x + 0
  rw [add_zero]
  apply halves_ext
  · rfl
  · apply funext
    intro i
    exact (zero_dotProduct _).symm

end

/-!
# A transport system with strict decay on radial rays

Here we work correctly at *all* covectors for the transport equation
of the column of symbols; the decay of the energy metric is as yet
only enforced on the radial set. Allow errors divisible by the
dispersion.

We work with one common multiple of the column, by the angular
threshold. Thus the symbols of the column are

1. three boosts;
2. the four remaining angular symbols;
3. the usual frequency vector, weighted by the ratio of the angular
   threshold to the global one.

The common change gives a scalar term in the transport equation
(the `μ` in `Melody`); the metric must have strict decay for the
original equation. We call the scalar term `octave` in this file.
-/

section

open Ultra RM Action Years _root_.Matrix WGeo.Ray
open _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## Threshold profiles -/

/-- Exponential form. -/
def Swell (r : ℝ) (m f : Panel ℝ) : Prop :=
  ∃ c : ℝ, ∀ x, f x = c * Real.exp (r * m x)

lemma Swell.eq {r : ℝ} {m f : Panel ℝ} (h : Swell r m f) (x y : Spot) :
    f y = f x * Real.exp (r * (m y - m x)) := by
  obtain ⟨c,h⟩ := h
  rw [h,h,mul_assoc,←Real.exp_add,mul_sub,add_sub_cancel]

lemma Ink.swell [HPeriod] {m f : Hy (Panel ℝ)} {cost : Hy ℝ} {r : ℝ}
    (i : Ink b 1 0 m) (h : Ev (Swell r m f))
    (g : ∀ x : Hy Spot, f x ≲[b] cost) : Ink b cost 0 f where
  law := by
    filter_upwards [h,i.law] with _ h l x y a hx e
    rw [h.eq x y,l.same hx e]
    simp
  jet x hx := by
    have j := i.jet x hx
    have t : AllJetAt b 1 (fun z => Real.exp (r * (look x.side m z - m x))) (place x) :=
      (j.sub (.const (i.val x hx))).comp_left (g := fun u => Real.exp (r*u))
        (.of_compact (isCompact_singleton (x := (0:ℝ))) (fun _ _ => by fun_prop)
          (.of_forall (by intro; rw [look_place,sub_self]; rfl)))
    refine ((t.const_smul (g x)).mono (by ugrow [])).congr (h.mono fun h =>
      .of_forall fun _ => h.eq x _)

lemma Swell.rate [StagePt] {r : ℝ} {m f : Panel ℝ} (h : Swell r m f)
    {x : Spot} (hm : C1 m x) (hf : C1 f x) (s : Sense) :
    H s f x = f x * (r * H s m x) := by
  obtain ⟨c,h⟩ := h
  have d := ((hm.rate s).const_mul r).exp.const_mul c
  simp only [run_zero] at d
  rw [h x,mul_assoc]
  exact (hf.rate s).unique (d.congr_of_eventuallyEq (.of_forall fun _ => h _))

def thin (l : ℝ → ℝ) (x : Spot) : ℝ := (l x.p.1)⁻¹
def fraction (l w : ℝ → ℝ) (x : Spot) : ℝ := l x.p.1 / w x.p.1

variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

def drum (x : Spot) : ℝ := slow x.p.1

variable [StagePt]

def note (s : Sense) (a : ℝ) (x : Spot) := a * H s drum x

abbrev octave (s : Sense) := note s iota

end

section
variable [Scene] [Pace] [Span]

structure Beat (cost : Hy ℝ) (l w : Hy (ℝ → ℝ)) (a : ℝ) : Prop where
  bound : -1 ≤ a
  low : Ev (∀ t, 0 < l t)
  thin : Ink faint cost 0 (thin l)
  fraction : Ink faint 1 0 (fraction l w)
  swell : Ev (Swell (-iota) drum (Rays.thin l) ∧ Swell (iota-a) drum (Rays.fraction l w))

lemma ink_drum [Timing] [Sparse] [GoodSpan] : Ink faint 1 0 drum := ink_slow

lemma Scale.beat [Timing] [Sparse] [GoodSpan] {cost : Hy ℝ} {l w : Hy (ℝ → ℝ)}
    (h : Scale cost l w) : ∃ a : ℝ, Beat cost l w a := by
  obtain ⟨a,p,e⟩ := h.shape
  have d : Ev (Swell (-iota) drum (thin l) ∧ Swell (iota-a) drum (fraction l w)) := by
    filter_upwards [e] with _ e
    obtain ⟨L,W,_,_,e⟩ := e
    refine ⟨⟨L⁻¹,fun x => ?_⟩,⟨L/W,fun x => ?_⟩⟩
    · rw [thin,(e _).1,neg_mul,Real.exp_neg,mul_inv]; rfl
    · rw [fraction,(e _).1,(e _).2,mul_div_mul_comm,sub_mul,Real.exp_sub]; rfl
  refine ⟨a,?_,?_,
    ink_drum.swell (ev_and.mp d).1 (fun _ => h.angular _),
    ink_drum.swell (ev_and.mp d).2 (fun x => ?_),d⟩
  · rcases p with rfl|rfl
    · exact le_rfl
    · exact (by norm_num : (-1:ℝ) ≤ 0).trans iota_pos.le
  · filter_upwards [e] with _ e
    obtain ⟨L,W,hL,_,e⟩ := e
    intro t
    rw [(e t).1]
    positivity
  · unfold fraction
    ugrow [h.comparison x.p.1]

variable [Timing] [Sparse] [GoodSpan] [Stage] [Studio] [DispersionAPI]

lemma ink_note (s : Sense) (a : ℝ) : Ink faint 1 0 (note s a) :=
  (Ink.fixed a).mul (ink_drum.trans s (.of_forall (fun _ _ => rfl)))

end

/-! ## The active zone -/

section
variable [Moment] [Horizon] [StagePt]

def body (x : Spot) : Prop := x.lives ∧ x.p.1 ∈ hearth

def shell (s : Sense) (x : Spot) : Prop := body x ∧ paint s x = 0

def core (s : Sense) (x : Spot) : Prop := shell s x ∧ badge x = 0

lemma World.scope {s : Sense} (w : World s) {x : Spot} (hx : x.valid) (hs : Rays.shell s x)
    {radial : Bool} (hb : radial = true → badge x = 0) :
    Scope s radial (stop x) ∧ cover s (stop x) = x := by
  obtain ⟨n,e⟩ := w.shell hx hs.1.1 hs.2
  exact ⟨⟨n,hs.1.2,by rw [e]; exact hb⟩,e⟩

lemma World.note [Tempo] [FlowTheory] [DispersionAPI] {s : Sense} (w : World s)
    {x : Spot} (hx : x.valid) (hs : Rays.shell s x) (r : Regular drum) (hr : Room)
    (a : ℝ) :
    note s a x = a * sigma := by
  obtain ⟨n,e⟩ := w.shell hx hs.1.1 hs.2
  unfold Rays.note
  have d := w.path (fun _ _ => rfl) r n
  rw [e] at d
  change HasDerivAt slow _ x.p.1 at d
  have g : HasDerivAt (fun t => sigma * t) sigma x.p.1 := by
    simpa using (hasDerivAt_id' x.p.1).const_mul sigma
  rw [hearth_deriv hr hs.1.2 d g (fun _ h => hr.slow_eq h)]

end

section
variable [Scene] [Pace]

lemma octave_gap [Timing] [Sparse] : Heavy faint (iota*sigma-hushed) := by
  refine ((Heavy.const (a := iota-iota/10) (by rarith [iota_pos])).mul speed_heavy).congr ?_
  exact .of_forall (sub_mul ..)

lemma note_gap [Timing] [Sparse] {a : ℝ} (ha : -1 ≤ a) : Heavy faint (a*sigma-fast) := by
  have p : 0 < a - (-1.0005) := by linarith only [ha]
  exact ((Heavy.const p).mul speed_heavy).congr (.of_forall (sub_mul ..))

variable [Span] [Stage] [Studio] [DispersionAPI] {s : Sense}
  [Timing] [Sparse] [GoodSpan] [FlowTheory]

lemma note_eq (s : Sense) (a : ℝ) :
    Ev (∀ x : Spot, x.valid → shell s x → note s a x = a * sigma) := by
  filter_upwards [world s,ink_drum.reg,Timing.room] with _ w r hr x hx hs
  exact w.note hx hs r hr _

lemma Speed.margin {r : Hy ℝ} {f : Hy (Panel ℝ)} {radial : Bool}
    (h : Speed s r radial f) (a : ℝ) (gap : Heavy faint (a*sigma-r))
    {x : Hy Spot} (hx : Ev x.valid) (hs : Ev (shell s x))
    (hb : Ev (radial = true → badge x = 0)) :
    Heavy faint (note s a x - H s f x / f x) := by
  apply gap.mono
  filter_upwards [world s,h.decay,hx,hs,hb,h.pos,note_eq s a] with _ w d hx hs hb p n
  obtain ⟨k,e⟩ := w.scope hx hs hb
  specialize d _ k
  rw [e] at d
  rw [n _ hx hs]
  gcongr
  exact (div_le_iff₀ (p x hx)).mpr d

end

/-! ## Angular block: decay on radial rays -/

section
variable [Scene] [Pace] [Span] [Stage] [Studio] [DispersionAPI] {s : Sense}
  [Timing] [Sparse] [GoodSpan] [FlowTheory]

lemma FrameMetric.song {F : Hy (Panel Square)} (i : Ink faint 1 0 F)
    {M : Hy (Panel Square)}
    (h : FrameMetric s hushed (covered s F) true M) :
    Song faint s (core s) (fun x => F x - octave s x • 1) := by
  let A : Hy (Panel Square) := fun x => F x - octave s x • 1
  have m : Lyre faint M := ⟨h.ink,h.clear,fun _ => h.strong _⟩
  refine ⟨i.sub ((ink_note s iota).smul (.fixed 1)),M,m,fun {x} hx hc => ?_⟩
  refine ⟨m.loss_symm s A hx,fun {v} hv => ?_⟩
  apply (((Heavy.const (a := 2) (by norm_num)).mul octave_gap).mul
    ((h.strong x).bound hv)).mono
  filter_upwards [hx,hc,h.decay,world s,note_eq s iota] with _ hx hc d w n
  obtain ⟨k,e⟩ := w.scope hx hc.1 (radial := true) (fun _ => hc.2)
  specialize d _ k v
  rw [covered,e,residual] at d
  simp only [loss,octave,n x hx hc.1,transpose_sub,transpose_smul,transpose_one,sub_mul,mul_sub,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  simp only [Q_sub,Q_smul,Q_add,Q_neg] at d ⊢
  rarith [d]

lemma Ticket.boosts [Cabin] {L : Hy ℝ} (t : Ticket faint WGeo.Yard.span L) (s : Sense) :
    Melody faint s (octave s) (core s) badge 0 where
  ink := ink_badge
  clear := .of_forall (fun _ _ => rfl)
  song := by
    obtain ⟨F,B,i,j,e⟩ := lead_vector s
    have l : Ev (Leads s F) := e.mono (by
      intro _ h x hx hs; rw [h _ hx,hs,zero_smul,add_zero])
    obtain ⟨M,hM⟩ := t.angular i l
    refine ⟨_,_,hM.song (i.larger (Budget.base_le _)), j.larger (Budget.base_le _),?_⟩
    filter_upwards [e] with _ e x hx
    rw [e _ hx]
    simp [sub_mulVec,smul_mulVec]

end

/-! ## Remaining generators -/

abbrev Extra := Fin 3 ⊕ Unit

def ze : Extra → ZIdx := Sum.elim ZIdx.rot (fun _ => .dil)

def rest : Row Extra := fun x j => sigil (ze j) x

section
variable [Scene] [Pace] [Span] [Stage] [Studio] [DispersionAPI]
  [Timing] [Sparse] [GoodSpan] [FlowTheory]

lemma extra_song (s : Sense) :
    Song (ι := Extra) faint s (core s) (fun x => -(octave s x • 1)) where
  ink := ((ink_note s iota).smul (.fixed 1)).neg
  metric := by
    refine ⟨_,.one,fun {x} hx hc => ?_⟩
    apply (Strong.one.smul ((Heavy.const (a := 2) (by norm_num)).mul
      ((Heavy.const iota_pos).mul speed_heavy))).congr
    filter_upwards [hx,hc,note_eq s iota] with _ hx hc n
    have e : H s (fun _ => (1 : Matrix Extra Extra ℝ)) x = 0 := by
      rw [H_eq_slope]; unfold slope look; simp
    simp [loss,e,octave,n x hx hc.1,two_mul,add_smul]

lemma extras (s : Sense) :
    ∃ C : Hy (Cross (Fin 3) Extra), Ink faint 1 0 C ∧
      Melody faint s (octave s) (core s) rest (fun x => C x *ᵥ badge x) := by
  obtain ⟨C,L,i,j,h⟩ := Constraint.vector (f := fun x j => H s (sigil (ze j)) x)
    (fun _ => constraint_H_sigil s _)
  have r : Ink faint 1 1 rest := .pi (fun _ => ink_sigil _)
  refine ⟨C,i.larger (Budget.base_le _),r,.of_forall (fun _ _ => rfl),_,_,
    extra_song s,j.larger (Budget.base_le _),?_⟩
  filter_upwards [h,r.reg] with _ h r x hx
  rw [neg_mulVec,smul_mulVec,one_mulVec,neg_add_cancel,zero_add,add_comm,← h x hx]
  exact funext fun j => ((r _ hx).H_map (.proj j) s).symm

end

/-! ## Ordinary frequency block -/

def plain (l w : ℝ → ℝ) : Row (Fin 4) := fun x => fraction l w x • x.ζ

def den (x : Spot) := x.ζ ⬝ᵥ x.ζ

omit [Request] [Design] in
lemma den_ne {x : Spot} (h : x.valid) : den x ≠ 0 := by
  rw [den,← rad_sq]
  exact (pow_pos (rad_pos_iff.mpr h) _).ne'

omit [Request] [Design] in
lemma zeta_C1 (x : Spot) : C1 Spot.ζ x :=
  contDiffAt_snd

omit [Request] [Design] in
lemma outer_mv (v : ι → ℝ) (x y : κ → ℝ) :
    vecMulVec v x *ᵥ y = (x ⬝ᵥ y) • v := by
  rw [vecMulVec_mulVec]
  exact funext fun _ => mul_comm _ _

def factor (f : Panel ℝ) (x : Spot) := (f x * f x) * (den x)⁻¹

def roundMetric (f : Panel ℝ) : Glyph (Fin 4) :=
  fun x => factor f x • 1

section
variable [StagePt]

/-- Angular velocity. -/
def spin (s : Sense) : Glyph (Fin 4) :=
  fun x => (den x)⁻¹ •
    (vecMulVec (H s Spot.ζ x) x.ζ - vecMulVec x.ζ (H s Spot.ζ x))

def up (s : Sense) (x : Spot) := (den x)⁻¹ * (H s Spot.ζ x ⬝ᵥ x.ζ)

variable [Moment] [Tempo] [Horizon]

def compass (s : Sense) (a : ℝ) : Glyph (Fin 4) :=
  fun x => spin s x + (up s x - note s a x) • 1

lemma plain_move (s : Sense) (a : ℝ) (l w : ℝ → ℝ) {x : Spot} (hx : x.valid)
    (sw : Swell (iota-a) drum (fraction l w)) (hr : C1 drum x)
    (hf : C1 (fraction l w) x) (hp : C1 (plain l w) x) :
    H s (plain l w) x =
      compass s a x *ᵥ plain l w x + octave s x • plain l w x := by
  have q : spin s x *ᵥ x.ζ = H s Spot.ζ x - up s x • x.ζ := by
    rw [spin,smul_mulVec,sub_mulVec,outer_mv,outer_mv,smul_sub,
      smul_smul,smul_smul,← den,inv_mul_cancel₀ (den_ne hx),one_smul]; rfl
  rw [(hp.rate s).unique ((hf.rate s).smul ((zeta_C1 x).rate s)),run_zero,
    sw.rate hr hf s,compass,plain,mulVec_smul,add_mulVec,q,smul_mulVec,one_mulVec]
  unfold octave note
  module

lemma plain_loss (s : Sense) (a : ℝ) {f : Panel ℝ} {x : Spot} (hx : x.valid)
    (hf : C1 f x) (p : f x ≠ 0) (h : C1 (roundMetric f) x) :
    loss s (compass s a) (roundMetric f) x =
      (2 * (note s a x - H s f x / f x)) • roundMetric f x := by
  have z := (zeta_C1 x).rate s
  have d : HasDerivAt (fun t => den (run x (drive s x) t))
      (2 * (H s Spot.ζ x ⬝ᵥ x.ζ)) 0 := by
    have k := z.dotProduct z
    rw [run_zero,dotProduct_comm x.ζ,← two_mul] at k
    exact k
  have g := hf.rate s
  have k : HasDerivAt (fun t => factor f (run x (drive s x) t))
      (factor f x * (2*(H s f x / f x - up s x))) 0 := by
    have n := den_ne hx
    have k := (g.mul g).mul (d.inv (by rw [run_zero]; exact n))
    simp only [Pi.inv_apply,Pi.mul_apply,run_zero] at k
    convert! k using 1
    rw [factor,up]
    field_simp
    ring
  have e : (spin s x)ᵀ = -spin s x := by
    rw [spin,transpose_smul,transpose_sub,transpose_vecMulVec,transpose_vecMulVec,
      ←smul_neg,neg_sub]
  rw [loss,(h.rate s).unique (k.smul_const 1),roundMetric,
    smul_mul_assoc,one_mul,mul_smul_comm,mul_one,compass,transpose_add,
    transpose_smul,transpose_one,e]
  module

end

section
variable [Scene]

lemma den_inv : Ink faint 1 (-2) (fun x => (den x)⁻¹) :=
  (Ink.covector.dot Ink.covector).inv fun _ hx => (dot_heavy (by ugrow [(fat_unit hx).size])).low

variable [Span] [Stage] {s : Sense}

lemma Speed.round {f : Hy (Panel ℝ)} {r : Hy ℝ} {radial : Bool}
    (h : Speed s r radial f) :
    Lyre faint (roundMetric f) := by
  have i : Ink faint 1 0 (factor f) := (h.ink.mul h.ink).mul den_inv
  refine Lyre.one.smul i ?_ (fun x hx => ?_)
  · filter_upwards [h.clear] with _ c x u
    rw [factor,factor,c]; rfl
  · have hv := fat_unit (hx.mono fun g => Spot.view_unit g)
    have l : Heavy faint (factor f x.view) :=
      ((h.heavy hv).mul (h.heavy hv)).mul (Heavy.inv
        (dot_heavy (b := faint) (by ugrow [hv.size])).pos
        (by unfold den; ugrow [hv.size,dot_bound x.view.ζ x.view.ζ]))
    exact l.congr ((i.law.and hx).mono fun h => h.1.unit h.2)

variable [Pace] [Timing] [Sparse] [GoodSpan] [Studio] [DispersionAPI]

lemma compass_ink (s : Sense) (a : ℝ) : Ink faint 1 0 (compass s a) := by
  have v := Ink.covector (b := faint)
  have w := v.trans s (.of_forall (fun _ _ => rfl))
  exact (den_inv.smul ((w.outer v).sub (v.outer w))).add
    (((den_inv.mul (w.dot v)).sub (ink_note s a)).smul (.fixed 1))

variable [FlowTheory]

lemma Speed.compass_song {f : Hy (Panel ℝ)} (h : Speed s fast true f)
    {a : ℝ} (ha : -1 ≤ a) : Song faint s (core s) (compass s a) where
  ink := compass_ink ..
  metric := by
    refine ⟨_,h.round,fun {x} hx hc => ?_⟩
    have k := h.margin a (note_gap ha) hx (hc.mono fun c => c.1)
      (hc.mono fun c _ => c.2)
    apply ((h.round.strong hx).smul ((Heavy.const (a := 2) (by norm_num)).mul k)).congr
    filter_upwards [hx,h.ink.reg,h.round.ink.reg,h.pos] with _ hx g m p
    exact (plain_loss s a hx (g _ hx) (p _ hx).ne' (m _ hx)).symm

lemma Ticket.simple [Cabin] {L cost : Hy ℝ} (t : Ticket faint WGeo.Yard.span L)
    {l w : Hy (ℝ → ℝ)} {a : ℝ} (h : Beat cost l w a) (s : Sense) :
    Melody faint s (octave s) (core s) (plain l w) 0 := by
  obtain ⟨f,k⟩ := t.radial s
  have i : Ink faint 1 1 (plain l w) := h.fraction.smul .covector
  refine ⟨i,.of_forall (fun _ _ => rfl),_,_,k.compass_song h.bound,.zero,?_⟩
  filter_upwards [h.swell,ink_drum.reg,h.fraction.reg,i.reg] with _ sw hr hf hp x hx
  rw [smul_zero,Pi.zero_apply,add_zero,add_zero]
  exact plain_move s a l w hx sw.2 (hr _ hx) (hf _ hx) (hp _ hx)

end

/-! ## Combined column -/

def pinion (l w : ℝ → ℝ) : Row RayRow :=
  jointRow badge (jointRow rest (plain l w))

omit [Request] [Design] in
lemma pinion_left (l w : ℝ → ℝ) (x : Spot) :
    leftV (pinion l w x) = badge x := rfl

omit [Request] [Design] in
lemma pinion_eq (l w : ℝ → ℝ) (x : Spot) (h : 0 < l x.p.1) :
    thin l x • pinion l w x = RayRow.j l w x.p x.ζ := by
  have r (k : ZIdx) :
      thin l x * sigil k x = x.ζ ⬝ᵥ (l x.p.1)⁻¹ • Z k x.p := by
    rw [dotProduct_smul]; rfl
  apply funext
  rintro (i|((j|_)|n))
  · exact r (.boost i)
  · exact r (.rot j)
  · exact r .dil
  · change (l x.p.1)⁻¹ * (l x.p.1 / w x.p.1 * x.ζ n) =
      x.ζ ⬝ᵥ (w x.p.1)⁻¹ • Pi.single n 1
    rw [div_eq_mul_inv,mul_assoc,inv_mul_cancel_left₀ h.ne',dotProduct_smul,
      dotProduct_single,mul_one]
    rfl

variable [Scene] [Pace] [Span] [Stage] [Studio] [DispersionAPI] [Cabin]
  [Timing] [Sparse] [GoodSpan] [FlowTheory]

theorem Ticket.prelude {L cost : Hy ℝ} (t : Ticket faint WGeo.Yard.span L)
    {l w : Hy (ℝ → ℝ)} {a : ℝ} (h : Beat cost l w a) (s : Sense) :
    Melody faint s (octave s) (core s) (pinion l w) 0 := by
  obtain ⟨_,c,m⟩ := extras s
  exact (t.boosts s).triple m c (t.simple h s)

end

/-!
# Saturating the angular metric

Extend strict decay from radial rays to all of phase space on the
working interval. An important device is a harmonic correction
involving the global frequency weight; it simultaneously changes
the metric and the transport system, respecting the exact column
equation. Here are first some geometric preparations for extending
positivity near the radial set, and near the characteristic set.
-/

open Ultra RM Action Years _root_.Matrix WGeo.Ray
open _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma corner_dot (p : ESU) (n : V 3) :
    polar p.1 n ⬝ᵥ p.2.1 = corner p n := by
  rw [corner_formula,polar]
  conv_lhs => rhs; rw [← packQ_imQ_reQ p.2.1]
  rw [dot_packQ,smul_dotProduct,add_comm]
  rfl

lemma near_focus (p : ESU) {n : V 3} (hn : rad n = 1) :
    ∃ q : S3, beta (p.1,q) n = 0 ∧ ‖p.2.1 - q.1‖ ^ 2 ≤ 2 * rad (beta p n) ^ 2 := by
  obtain ⟨a,aa,ha⟩ : ∃ a : ℝ, |a| = 1 ∧ a * corner p n = |corner p n| := by
    rcases le_total 0 (corner p n) with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_nonpos h]⟩
  let q : S3 := ⟨a • polar p.1 n, rad_eq_one.mp
    (by rw [rad_smul,rad_polar hn,aa,one_mul])⟩
  refine ⟨q,(beta_zero hn _).mpr ⟨a,rfl⟩,(norm_sq_le_dot _).trans ?_⟩
  have d : q.1 ⬝ᵥ p.2.1 = |corner p n| := by
    dsimp only [q]
    rw [smul_dotProduct,corner_dot,smul_eq_mul,ha]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,p.2.2,q.2,d,dotProduct_comm,d]
  have h := corner_eq hn p
  rw [← sq_abs (corner p n)] at h
  have u : |corner p n| ≤ 1 := by
    by_contra! g
    rarith [g,g*g,h,sq_nonneg (rad (beta p n))]
  rarith [h,u*(abs_nonneg (corner p n))]

section
variable [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]

lemma lit_near {x : Hy Spot} (hx : Ev x.unit) (s : Sense) (h : paint s x ≺ 1) :
    Ev (Lit s x.ζ) := by
  obtain ⟨ζ,hζ,c⟩ := (isCompact_rad_eq 1).ultrafilter_le_nhds'
    (ultra.map (fun (_ : UIdx) => x.ζ)) hx
  change Near (𝓝 ζ) x.ζ at c
  change rad ζ = 1 at hζ
  have n : ζ ≠ 0 := rad_pos_iff.mp (hζ.symm ▸ zero_lt_one)
  have d : Near (𝓝 (dPi ESU.eta s ζ)) (paint s x) :=
    let pc : Near (𝓝 (ESU.eta,ζ)) (splitMetric x.side x.p,x.ζ) :=
      (Studio.near x.side x.p).tendsto.prodMk_nhds c.tendsto
    pc.map (f := fun z => dPi z.1 s z.2) (eta_disp.smooth s ζ n).continuousAt
  have z : dPi ESU.eta s ζ = 0 := by
    by_contra e
    let a := |dPi ESU.eta s ζ|
    have p : 0 < a := abs_pos.mpr e
    have low : Ev (a/2 < |paint s x|) :=
      d.ev (continuous_abs.continuousAt.eventually (lt_mem_nhds (half_lt_self p)))
    exact h (by ugrow [low,p])
  exact c.ev (lit_nhds (lit_chalk (x := ⟨true,(0,1),ζ⟩) n z))

lemma lit_fat {x : Hy Spot} (hx : Ev x.unit) (s : Sense) (h : paint s x ≺ 1) :
    Loaded (stop x) := by
  refine region_fat hx ?_
  filter_upwards [hx,lit_near hx s h] with _ hx g
  by_contra! a
  exact zero_ne_one ((mask_off a).symm.trans (g.mask hx.valid))

end

lemma shell_distance [StagePt] [DispersionAPI] {x : Spot} (s : Sense)
    (hx : x.lives) (h : Lit s x.ζ) :
    ‖x.ζ - (cover s (stop x)).ζ‖ ≤ |paint s x| := by
  change ‖x.ζ - rootCov (bothMetric x.p) s (space x.ζ)‖ ≤ _
  rw [paint,splitMetric_eq hx,h.eqn,← vecT_space (x.ζ - _)]
  apply vecT_le
  · rw [Pi.sub_apply,rootCov,vecT_zero]
    have e : x.ζ 0 - -(s.val * hroot (bothMetric x.p) s (space x.ζ)) =
        -s.val * (s.val * (-x.ζ 0) - hroot (bothMetric x.p) s (space x.ζ)) := by
      rarith [val_sq s * x.ζ 0]
    rw [e,abs_mul,abs_neg,Sense.abs_val,one_mul]
  · change ‖space x.ζ - space (rootCov _ _ _)‖ ≤ _
    rw [space_rootCov,sub_self,norm_zero]; exact abs_nonneg _

def Nearly (b : Budget) (zone : Hy (Spot → Prop)) (x : Hy Spot) : Prop :=
  ∃ y : Hy Spot, Ev y.lives ∧ Ev (zone y) ∧ ‖place x.view - place y‖ ≺[b] 1

lemma view_unit {x : Hy Spot} (hx : Ev x.valid) : Ev x.view.unit :=
  hx.mono fun h => Spot.view_unit h

lemma Ink.view_same [HPeriod] {f : Hy (Panel E)} (i : Ink b 1 0 f)
    {x : Hy Spot} (hx : Ev x.valid) : Ev (f x.view = f x) :=
  (i.law.and hx).mono fun h => h.1.unit h.2

section
variable [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]
  {s : Sense} {x : Hy Spot}

lemma sings.nearly {zone : Hy (Spot → Prop)} {A M : Hy (Glyph ι)}
    (h : sings b s zone A M) (a : Ink b 1 0 A) (m : Lyre b M)
    (hx : Ev x.valid) (hl : Ev x.lives) (n : Nearly b zone x) :
    Strong b (loss s A M x) := by
  obtain ⟨y,hy,hz,d⟩ := n
  have fx := fat_unit (view_unit hx)
  have fy : Fat y.ζ := (Lot.near (place_lot fx) d.strict).freq
  have i := m.ink_loss s a
  have c := i.glued fx fy (hl.mono fun l => .inl l) (hy.mono fun l => .inl l)
    (A := ‖place x.view-place y‖) (by ugrow [])
  exact ((h fy.nz hz).near (m.loss_symm s A fx.nz) (by ugrow [c.symm.delta,d])).congr
    (i.view_same hx)

variable [Span]

lemma nearly_shell (hx : Ev x.valid) (hb : Ev (body x)) (h : paint s x.view ≺[b] 1) :
    Nearly b (shell s) x := by
  let y : Hy Spot := cover s (stop x.view)
  refine ⟨y,.of_forall (roof_alive ..),(hb.and (world s)).mono (fun g =>
    ⟨⟨roof_alive ..,g.1.2⟩,g.2.roof_shell ..⟩),?_⟩
  have d : Ev (‖x.view.ζ - y.ζ‖ ≤ |paint s x.view|) :=
    (hb.and (lit_near (view_unit hx) s h.strict)).mono fun g =>
      shell_distance s g.1.1 g.2
  have e : Ev (‖place x.view - place y‖ ≤ |paint s x.view|) :=
    d.mono fun d => by
      rw [Prod.norm_def,Prod.fst_sub]
      refine max_le ?_ d
      rw [show (place y).1 = (place x.view).1 from rfl,sub_self,norm_zero]
      exact abs_nonneg _
  change ‖place x.view - place y‖ ≺[b] 1
  ugrow [e,h]

lemma nearly_core [Cabin] [FlowTheory] (hx : Ev x.valid) (hs : Ev (shell s x))
    (h : ‖badge x.view‖ ≺[b] 1) :
    Nearly b (core s) x := by
  let u : Hy Stop := stop x.view
  let n : Hy (V 3) := s.val • dir u.2.2
  have p : Ev (paint s x.view = 0) := by
    filter_upwards [world s,hx,hs] with _ w hx hs
    have d := (w.law s).dil hx (inv_pos.mpr (rad_pos_iff.mpr hx))
    rw [hs.2,smul_zero] at d
    exact d
  have a : Loaded u := lit_fat (view_unit hx) s (by ugrow [p])
  have e : Ev (cover s u = x.view) := by
    filter_upwards [view_unit hx,hs,p,world s] with _ hx hs p w
    exact (w.shell hx.valid hs.1.1 p).2
  have r : Ev (rad n = 1) := by
    filter_upwards [a.nz] with _ ha
    rw [show n = s.val • dir u.2.2 from rfl,rad_smul,Sense.abs_val,rad_dir ha,one_mul]
  obtain ⟨q,t⟩ := ev_exists.mp (r.mono fun r => near_focus (u.1,u.2.1) r)
  let v : Hy Stop := (u.1,q,u.2.2)
  refine ⟨cover s v,.of_forall (roof_alive ..),?_,?_⟩
  · filter_upwards [world s,hs,t,a.nz] with _ w hs t hu
    refine ⟨⟨⟨roof_alive ..,hs.1.2⟩,w.roof_shell ..⟩,rad_eq_zero.mp ?_⟩
    apply le_antisymm _ (rad_nonneg _)
    refine le_trans (w.roof_est v.1 v.2 hu).2.2 ?_
    change 2 * (_ * rad (beta (u.1,q) n)) ≤ _
    rw [t.1,rad_zero,mul_zero,mul_zero]
  have low : Ev (rad u.2.2 * rad (beta (u.1,u.2.1) n) ≤ 2 * rad (badge x.view)) := by
    filter_upwards [world s,e,a.nz] with _ w e hu
    rw [← e]; exact (w.roof_est u.1 u.2 hu).2.1
  have tiny : rad (beta (u.1,u.2.1) n) ≺[b] 1 := by
    have g : Ev (0 ≤ rad (beta (u.1,u.2.1) n)) := .of_forall (rad_nonneg _)
    ugrow [h,a.rad,a.pos,low,g,rad_size (badge x.view)]
  have z : ‖u.2.1.1 - q.1‖ ≺[b] 1 := by ugrow [tiny,(ev_and.mp t).2]
  have c : Cord b (‖u.2.1.1 - q.1‖) u v :=
    .mk' (y := v) a a (by simp only [v,sub_self]; ugrow []) (by
      simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,pack,v,sub_self,norm_zero,
        max_eq_left (norm_nonneg _)]
      ugrow [])
  have d : Ev (‖place x.view - place (cover s v)‖ =
      ‖place (cover s u) - place (cover s v)‖) := e.mono fun e => by rw [e]
  change ‖place x.view - place (cover s v)‖ ≺[b] 1
  ugrow [d,c.deck s,z]

end

/-! ## Harmonic correction

Work on the shell, writing `G` for the initial metric and `L` for its
loss for the transport matrix `A`:

`L = -(HG + GA + AᵀG)`.

Given a column `z` transported by `A + d I`, with *positive* excess
rate `d`, call its square length `b`; then `Hb = -zᵀ L z + 2 d b`.
Correct

* the metric by the harmonic factor `α = 1/(1 + k b)`, `k` large;
* the matrix `A` by a term killing `z`. This offsets an anisotropy,
  so that in the new loss **all directions** benefit from the
  excess rate away from `z = 0`.

Indeed the new loss is

`α² (L + k * 2 * b * d • G)`.

We will use the global slow-growth frequency symbol to normalize
the entire transported column into such a `z`.
-/

namespace Harmonic

section
variable (G L : Matrix ι ι ℝ) (z : ι → ℝ)

def notch : Matrix ι ι ℝ :=
  Q G z • L - Q L z • G +
    vecMulVec (G *ᵥ z) (L *ᵥ z) - vecMulVec (L *ᵥ z) (G *ᵥ z)

lemma notch_mv : notch G L z *ᵥ z = 0 := by
  simp only [notch,sub_mulVec,add_mulVec,smul_mulVec,outer_mv,Q]
  rw [dotProduct_comm z (G *ᵥ z),dotProduct_comm z (L *ᵥ z)]
  abel

def spinUp (K : Matrix ι ι ℝ) (k a : ℝ) :=
  (a*k / 2) • (K * notch G L z)

lemma sym_charge [DecidableEq ι] (K : Matrix ι ι ℝ) (k a : ℝ)
    (g : G.IsSymm) (l : L.IsSymm) (h : G*K = 1) :
    G * spinUp G L z K k a + (spinUp G L z K k a)ᵀ * G =
      (a*k) • (Q G z • L - Q L z • G) := by
  let T := spinUp G L z K k a
  rw [show Tᵀ * G = (G*T)ᵀ by rw [transpose_mul,g.eq]]
  unfold T spinUp
  rw [mul_smul_comm,← mul_assoc,h,one_mul]
  simp only [notch,transpose_smul,transpose_sub,transpose_add,g.eq,l.eq,
    transpose_vecMulVec]
  module

lemma account {a k : ℝ} (ha : a * (1 + k * Q G z) = 1) (d : ℝ) :
    a • L - (-(a^2 * k) * (-Q L z + 2*d*Q G z)) • G -
      a • ((a*k) • (Q G z • L - Q L z • G)) =
      a^2 • (L + (k * (Q G z * (2*d))) • G) := by
  nth_rw 1 [show a = a * (a * (1 + k * Q G z)) by rw [ha,mul_one]]
  module

end

def scalar (G : Glyph ι) (z : Row ι) (k : ℝ) (x : Spot) :=
  (1 + k * Q (G x) (z x))⁻¹

def coat (G : Glyph ι) (z : Row ι) (k : ℝ) : Glyph ι :=
  fun x => scalar G z k x • G x

lemma mv {f : ℝ → Matrix ι ι ℝ} {g : ℝ → ι → ℝ} {v w}
    (h : HasDerivAt f v 0) (l : HasDerivAt g w 0) :
    HasDerivAt (fun t => f t *ᵥ g t) (v *ᵥ g 0 + f 0 *ᵥ w) 0 := by
  have d := (mulVecB.hasFDerivAt.comp_hasDerivAt 0 h).clm_apply l
  exact d

section
variable [StagePt] (s : Sense)

def changeA (A G : Glyph ι) (z : Row ι) (K : Glyph ι) (k : ℝ) : Glyph ι :=
  fun x => A x + spinUp (G x) (loss s A G x) (z x) (K x) k (scalar G z k x)

lemma change_mv (A G : Glyph ι) (z : Row ι) (K : Glyph ι) (k : ℝ) (x : Spot) :
    changeA s A G z K k x *ᵥ z x = A x *ᵥ z x := by
  rw [changeA,add_mulVec,spinUp,smul_mulVec,←mulVec_mulVec,notch_mv,
    mulVec_zero,smul_zero,add_zero]

variable {A G : Glyph ι} {z : Row ι} {x : Spot} {d : ℝ}
  (g : C1 G x) (h : C1 z x) (t : H s z x = A x *ᵥ z x + d • z x)
include g h t

lemma length_deriv :
    HasDerivAt (fun u => Q (G (run x (drive s x) u)) (z (run x (drive s x) u)))
      (-Q (loss s A G x) (z x) + 2*d*Q (G x) (z x)) 0 := by
  have k := (h.rate s).dotProduct (mv (g.rate s) (h.rate s))
  rw [run_zero,t] at k
  convert! k using 1
  simp only [loss,Q,neg_mulVec,add_mulVec,← mulVec_mulVec,dotProduct_neg,neg_neg,
    add_dotProduct,smul_dotProduct,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_mulVec _ (A x)ᵀ,vecMul_transpose]
  ring

variable {k : ℝ} (n : 1 + k * Q (G x) (z x) ≠ 0)
include n

lemma scalar_deriv :
    HasDerivAt (fun u => scalar G z k (run x (drive s x) u))
      (-((scalar G z k x)^2 * k) * (-Q (loss s A G x) (z x) + 2*d*Q (G x) (z x))) 0 := by
  have p := (((length_deriv s g h t).const_mul k).const_add (1:ℝ)).inv (by
    dsimp; rw [run_zero]; exact n)
  simp only [run_zero] at p
  convert! p using 1
  rw [scalar,inv_pow,div_eq_mul_inv]
  ring

lemma cost [DecidableEq ι] (c : C1 (coat G z k) x) {K : Glyph ι}
    (hg : (G x).IsSymm) (hl : (loss s A G x).IsSymm) (hi : G x * K x = 1) :
    loss s (changeA s A G z K k) (coat G z k) x =
      scalar G z k x ^ 2 • (loss s A G x + (k * (Q (G x) (z x) * (2*d))) • G x) := by
  have e : scalar G z k x * (1 + k * Q (G x) (z x)) = 1 := inv_mul_cancel₀ n
  rw [← account _ _ _ e d,← sym_charge _ _ _ _ _ _ hg hl hi,
    loss,(c.rate s).unique ((scalar_deriv s g h t n).smul (g.rate s)),run_zero]
  simp only [coat,changeA,mul_add,smul_mul_assoc,transpose_add,add_mul,mul_smul_comm]
  unfold loss
  module
end
section
variable [HPeriod] {G : Hy (Glyph ι)} {z : Hy (Row ι)}

lemma q_ink (g : Lyre b G) (h : Ink b 1 0 z) :
    Ink b 1 0 (fun x => Q (G x) (z x)) :=
  h.dot (g.ink.mulVec h)

variable (g : Lyre b G) (h : Ink b 1 0 z)
  {k : Hy ℝ} (p : Ev (0 < k)) (l : k ≲[b] 1)
include g p

lemma denominator {x : Hy Spot} (hx : Ev x.valid) :
    Heavy b (1 + k * Q (G x) (z x)) :=
  (Heavy.const zero_lt_one).mono ((p.and (g.strong hx).nonneg).mono fun a =>
    le_add_of_nonneg_right (mul_nonneg a.1.le (a.2 _)))

include h l

lemma scalar_ink : Ink b 1 0 (scalar G z k) :=
  ((Ink.fixed 1).add ((Ink.scalar l).mul (q_ink g h))).inv fun _ hx =>
    (denominator g p (hx.mono fun u => u.valid)).low

lemma scalar_heavy {x : Hy Spot} (hx : Ev x.valid) :
    Heavy b (scalar G z k x) :=
  .inv (denominator g p hx).pos (by ugrow [l,(q_ink g h).bounds hx])

lemma coat_lyre (c : Ev (Clear z)) : Lyre b (coat G z k) :=
  g.smul (scalar_ink g h p l)
    ((g.clear.and c).mono (by intro _ q x u; rw [scalar,scalar,q.1,q.2]))
    (fun _ => scalar_heavy g h p l)

end

variable [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]
  {s : Sense} {A G K : Hy (Glyph ι)} {z : Hy (Row ι)}

lemma ink_change (s : Sense)
    (a : Ink b 1 0 A) (g : Lyre b G) (h : Ink b 1 0 z) (i : Ink b 1 0 K)
    {k : Hy ℝ} (p : Ev (0 < k)) (l : k ≲[b] 1) :
    Ink b 1 0 (changeA s A G z K k) := by
  have m := g.ink_loss s a
  have n : Ink b 1 0 (fun x => notch (G x) (loss s A G x) (z x)) :=
    ((((q_ink g h).smul m).sub ((h.dot (m.mulVec h)).smul g.ink)).add
      ((g.ink.mulVec h).outer (m.mulVec h))).sub ((m.mulVec h).outer (g.ink.mulVec h))
  unfold changeA spinUp
  simp only [div_eq_mul_inv]
  exact a.add ((((scalar_ink g h p l).mul (.scalar l)).mul (.fixed _)).smul (i.mm n))

variable [Span]

theorem saturate (ha : Song b s (core s) A)
    (h : Ink b 1 0 z) (c : Ev (Clear z)) (d : Hy (Panel ℝ))
    (gap : ∀ x : Hy Spot, Ev x.valid → Ev (shell s x) → Heavy b (d x))
    (t : Ev (∀ x : Spot, x.valid → shell s x →
      H s z x = A x *ᵥ z x + d x • z x))
    (detect : ∀ x : Hy Spot, Ev x.valid → Ev (shell s x) → ‖z x‖ ≺[b] 1 →
      Nearly b (core s) x) :
    ∃ A' : Hy (Glyph ι), Song b s (shell s) A' ∧
      Ev (∀ x : Spot, A' x *ᵥ z x = A x *ᵥ z x) := by
  classical
  obtain ⟨G,g,v⟩ := ha.metric
  obtain ⟨K,i,e⟩ := g.inverse
  obtain ⟨k,hp,l,r⟩ := penalize (b := b) (p := fun x => x.valid ∧ shell s x)
    (fun k x => loss s A G x + (k * (Q (G x) (z x) * (2 * d x))) • G x)
    (by
      intro k p hk x hx
      obtain ⟨hx,hs⟩ := ev_and.mp hx
      have gx := g.strong hx
      have lo := gap x hx hs
      refine .penalty p hk ?_ gx (g.loss_symm s A hx) ((g.ink_loss s ha.ink).bounds hx) ?_
      · filter_upwards [gx.nonneg,lo.pos] with _ h d
        exact mul_nonneg (h _) (by positivity)
      · intro q
        exact v.nearly ha.ink g hx (hs.mono fun h => h.1.1)
          (detect _ hx hs (gx.detect (h.bounds hx) (by ugrow [q,lo.low]))))
  have p := hp.pos
  have f := coat_lyre g h p l c
  refine ⟨_,⟨ink_change s ha.ink g h i p l,_,f,fun {x} hx hs => ?_⟩,
    .of_forall (fun _ => change_mv ..)⟩
  have w := scalar_heavy g h p l hx
  apply ((r x (hx.and hs)).smul (w.mul w)).congr
  filter_upwards [hx,hs,t,e,(g.strong hx).symm,g.loss_symm s A hx,g.ink.reg,h.reg,
    f.ink.reg,(denominator (z := z) g p hx).pos] with _ hx hs t e g l m zc fc n
  rw [← sq]
  exact (cost s (m _ hx) (zc _ hx) (t _ hx hs) n.ne' (fc _ hx) g l (e _ hx)).symm

end Harmonic

/-! ## Apply saturation -/

def tuning (f : Panel ℝ) (v : Row ι) : Row ι := fun x => (f x)⁻¹ • v x

lemma tune_back {f : Panel ℝ} {x : Spot} (n : f x ≠ 0) (v : Row ι) :
    f x • tuning f v x = v x := smul_inv_smul₀ n _

lemma tuneH [StagePt] {f μ : Panel ℝ} {s : Sense} {A : Glyph ι} {v : Row ι}
    {x : Spot} (n : f x ≠ 0) (a : C1 f x) (b : C1 v x) (c : C1 (tuning f v) x)
    (t : H s v x = A x *ᵥ v x + μ x • v x) :
    H s (tuning f v) x = A x *ᵥ tuning f v x + (μ x - H s f x / f x) • tuning f v x := by
  rw [(c.rate s).unique (((a.rate s).inv (by rw [run_zero]; exact n)).smul (b.rate s)),
    t,tuning,mulVec_smul]
  simp only [Pi.inv_apply,run_zero,div_eq_mul_inv]
  module

section
variable [Request] [Design] [Scene] [Span] [Stage] {s : Sense}

lemma Speed.inv {f : Hy (Panel ℝ)} {r : Hy ℝ} {radial : Bool} (h : Speed s r radial f) :
    Ink faint 1 (-1) (fun x => (f x)⁻¹) :=
  h.ink.inv fun _ hx => (h.heavy (fat_unit hx)).low

variable [Studio] [DispersionAPI] [Pace] [FlowTheory] [Cabin]
  [Timing] [Sparse] [GoodSpan]

lemma Melody.saturate {l w : Hy (ℝ → ℝ)} {f : Hy (Panel ℝ)}
    (m : Melody faint s (octave s) (core s) (pinion l w) 0)
    (g : Speed s hushed false f) :
    Melody faint s (octave s) (shell s) (pinion l w) 0 where
  ink := m.ink
  clear := m.clear
  song := by
    obtain ⟨A,B,a,i,h⟩ := m.song
    let v : Hy (Row RayRow) := pinion l w
    let z : Hy (Row RayRow) := tuning f v
    have t : Ink faint 1 0 z := g.inv.smul m.ink
    have c : Ev (Clear z) := by
      change Ev (Clear (tuning f (pinion l w)))
      filter_upwards [g.clear,m.clear] with _ g c x u
      rw [tuning,tuning,g,c]
    have p := g.pos
    obtain ⟨D,song,e⟩ := Harmonic.saturate a t c (fun x => octave s x - H s f x / f x)
      (fun _ hx hs => g.margin iota octave_gap hx hs (.of_forall (by simp)))
      (by
        filter_upwards [h,p,g.ink.reg,m.ink.reg,t.reg] with _ h p a b c x hx hs
        refine tuneH (p _ hx).ne' (a _ hx) (b _ hx) (c _ hx) ?_
        rw [h x hx,hs.2,zero_smul,Pi.zero_apply,add_zero,add_zero])
      (by
        intro x hx hs d
        apply nearly_core hx hs
        have e : Ev (badge x.view = leftV (f x.view • z x)) := by
          filter_upwards [p,hx,t.view_same hx] with _ p hx e
          rw [← e]
          exact ((congrArg leftV (tune_back (p _ (Spot.view_unit hx).valid).ne' v)).trans
            (pinion_left ..)).symm
        vgrow [e,d,g.ink.val _ (view_unit hx)])
    refine ⟨D,B,song,i,?_⟩
    filter_upwards [h,e,p] with _ h e p x hx
    have q : D x *ᵥ pinion l w x = A x *ᵥ pinion l w x := by
      have a : f x • z x = pinion l w x := tune_back (p _ hx).ne' _
      rw [← a,mulVec_smul,mulVec_smul,e]
    rw [q,h x hx]
end

/-! ## Extension off shell

No harmonic correction is needed here: simply use an extra damping
proportional to a dispersion square. We get strict decay, even far
from shell, at the cost of more (allowed) dispersion error in
the transport equation.
-/

namespace Damping

variable [DecidableEq ι]

def weight [StagePt] (s : Sense) : Panel ℝ :=
  fun x => paint s x.view * paint s x.view

def damp [StagePt] (s : Sense) (A : Glyph ι) (k : ℝ) : Glyph ι :=
  fun x => A x - (k * weight s x) • 1

lemma loss_damp [StagePt] (s : Sense) (A M : Glyph ι) (k : ℝ) (x : Spot) :
    loss s (damp s A k) M x =
    loss s A M x + (k * (2 * weight s x)) • M x := by
  simp only [loss,damp,mul_sub,mul_smul_comm,mul_one,transpose_sub,
    transpose_smul,transpose_one,sub_mul,smul_mul_assoc,one_mul]
  module

variable [Request] [Design] [Scene] [Span] [Stage] [Studio] [DispersionAPI]

lemma extend {s : Sense} {A M : Hy (Glyph ι)}
    (a : Ink b 1 0 A) (m : Lyre b M) (h : sings b s (shell s) A M) :
    ∃ k : Hy ℝ, k ≲[b] 1 ∧ Song b s body (damp s A k) := by
  obtain ⟨k,_,l,r⟩ := penalize (b := b) (p := fun x => x.valid ∧ body x)
    (fun k => loss s (damp s A k) M) (by
      intro k p hk x hx
      obtain ⟨hx,hb⟩ := ev_and.mp hx
      simp only [loss_damp,weight]
      refine .penalty p hk
        (.of_forall (mul_nonneg (by norm_num) (mul_self_nonneg _)))
        (m.strong hx) (m.loss_symm s A hx) ((m.ink_loss s a).bounds hx)
        (fun d => h.nearly a m hx (hb.mono fun h => h.1) (nearly_shell hx hb (by ugrow [d]))))
  have i := (ink_paint (b := b) s).view
  exact ⟨k,l,a.sub (((Ink.scalar l).mul (i.mul i)).smul (.fixed 1)),M,m,
    fun {x} hx hb => r x (hx.and hb)⟩

end Damping

theorem Melody.extend [Request] [Design] [Scene] [Span] [Stage] [Studio] [DispersionAPI]
    {s : Sense} {μ : Hy (Panel ℝ)} {v : Hy (Row ι)}
    (h : Melody b s μ (shell s) v 0) :
    Melody b s μ body v 0 where
  ink := h.ink
  clear := h.clear
  song := by
    classical
    obtain ⟨A,B,w,i,e⟩ := h.song
    obtain ⟨M,m,r⟩ := w.metric
    obtain ⟨k,l,g⟩ := Damping.extend w.ink m r
    refine ⟨_,_,g,i.add (((Ink.scalar l).mul (ink_paint s).view).smul h.ink.view),?_⟩
    filter_upwards [e,(ink_paint (b := b) s).law,h.ink.law] with _ e p h x hx
    rw [e x hx,Damping.damp,sub_mulVec,smul_mulVec,one_mulVec,Damping.weight,
      ← p.view hx,← h.view hx,zpow_one]
    module

/-! ## Lyapunov matrices -/

variable [DecidableEq ι]

def offset (r : ℝ) (M : Glyph ι) : Glyph ι :=
  fun x => M x - r • 1

def fund [StagePt] (s : Sense) (A M : Glyph ι) (cut : ESU → ℝ) (r : ℝ) : Glyph ι :=
  fun x => loss s A M x + ((r⁻¹)^2 * (cut x.p)^2) • 1

def Gap [StagePt] (s : Sense) (A M : Glyph ι) (cut : ESU → ℝ) (r : ℝ) : Prop :=
  (∀ x : Spot, x.valid → Lower r (offset r M x)) ∧
    (∀ x : Spot, x.valid → x.lives → Lower r (fund s A M cut r x))

lemma Strong.offset {M : Hy (Glyph ι)} {x : Hy Spot} (h : Strong b (M x)) {r : Hy ℝ}
    (d : r ≺[b] 1) : Strong b (offset r M x) := by
  unfold Rays.offset
  refine h.near (h.symm.mono fun h => h.sub ((show Matrix.IsSymm 1 from transpose_one).smul _)) ?_
  simp only [sub_sub_cancel,norm_smul]
  ugrow [d]

variable [Request] [Design] [Scene] [Span] [Stage] [Studio] [DispersionAPI]
  {s : Sense} {cut : Hy (ESU → ℝ)}

lemma sings.gap {A M : Hy (Glyph ι)} (h : sings b s body A M)
    (a : Ink b 1 0 A) (m : Lyre b M)
    (off : Ev (∀ p : ESU, foldTime p.1 ∉ hearth → cut p = 1))
    {r : Hy ℝ} (hp : Ev (0 < r)) (d : r ≺[b] 1) :
    Ev (Gap s A M cut r) := by
  unfold Gap
  refine ev_and.mpr ⟨ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    ((m.strong hx).offset d).lower d,ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hl => Strong.lower ?_ d⟩
  have i := m.ink_loss s a
  refine Strong.penalty (by ugrow [hp]) (by ugrow [hp,d])
    (.of_forall (sq_nonneg _)) .one (m.loss_symm s A hx) (i.bounds hx) (fun k => ?_)
  have n : Ev (cut x.p ≠ 1) := by ugrow [k]
  have g : Ev (body x.fold) := by
    filter_upwards [off,n,hl] with _ e n hl
    exact ⟨hl,Classical.byContradiction fun he => n (e _ he)⟩
  exact (h (x := x.fold) hx g).congr ((i.law.and hx).mono fun h => h.1.fold h.2)

omit [Span] in
lemma Lyre.fund {A M : Hy (Glyph ι)} (m : Lyre b M) (a : Ink b 1 0 A)
    (c : Ink b 1 0 (fun x => cut x.p)) {r : Hy ℝ} (hr : r ≐[b] 1) (s : Sense) :
    Ink b 1 0 (fund s A M cut r) := by
  unfold Rays.fund
  simp only [sq]
  exact (m.ink_loss s a).add (((Ink.scalar (by ugrow [hr])).mul (c.mul c)).smul (.fixed 1))

def MotionJ [StagePt] (s : Sense) (l w : ℝ → ℝ) (A : Glyph RayRow) (B : Row RayRow) : Prop :=
  ∀ x : Spot, x.valid →
    drift s x.side (RayRow.j l w) x.p x.ζ =
      A x *ᵥ RayRow.j l w x.p x.ζ + paint s x • B x

variable {l w : Hy (ℝ → ℝ)} {cost : Hy ℝ}

lemma Melody.apply [Pace] [Timing] [Sparse] [GoodSpan]
    (h : Melody faint s (octave s) body (pinion l w) 0)
    {a : ℝ} (k : Beat cost l w a) :
    ∃ (A : Hy (Glyph RayRow)) (B : Hy (Row RayRow)), Song faint s body A ∧
      Ink faint cost 0 B ∧ Ev (MotionJ s l w A B) := by
  obtain ⟨A,B,m,i,e⟩ := h.song
  refine ⟨A,_,m,k.thin.smul i,?_⟩
  filter_upwards [e,k.thin.reg,k.swell,k.low,ink_drum.reg,h.ink.reg,
    (k.thin.smul h.ink).reg,world s] with _ e rd g p rr ry r wld x hx
  let j : Row RayRow := fun x => thin l x • pinion l w x
  have c : Clear j := fun _ _ => rfl
  have e' : spread j x.side = RayRow.j l w := by
    funext q ζ
    exact pinion_eq _ _ ⟨_,_,_⟩ (p _)
  have d := wld.drift hx (r _ hx) c x.side
  have q := ((r _ hx).rate s).unique (((rd _ hx).rate s).smul ((ry _ hx).rate s))
  rw [e',q,run_zero,g.1.rate (rr _ hx) (rd _ hx),e x hx,Pi.zero_apply,add_zero] at d
  rw [d,← pinion_eq l w x (p _),mulVec_smul]
  unfold octave note
  module

def Packed (b : Budget) (cost : Hy ℝ) (l w : Hy (ℝ → ℝ))
    (cut : Hy (ESU → ℝ)) (s : Sense) (r : Hy ℝ) : Prop :=
  ∃ (G U : Hy (Profile Form)) (A F : Hy (Split Form)) (B : Hy (Split (RayRow → ℝ))),
    Symbol b 1 0 G ∧ Symbol b 1 0 U ∧
    Twin b 1 A ∧ Twin b 1 F ∧ Twin b cost B ∧
    Ev (Flux s l w cut r G U A F B)

omit [Span] in
lemma pack_flux [SymbolAlg] {A M : Hy (Glyph RayRow)} {B : Hy (Row RayRow)}
    (a : Ink b 1 0 A) (m : Lyre b M) (i : Ink b cost 0 B)
    (h : Ev (MotionJ s l w A B))
    (c : Ink b 1 0 (fun x => cut x.p)) {r : Hy ℝ}
    (hp : Ev (0 < r)) (hr : r ≐[b] 1) (g : Ev (Gap s A M cut r)) :
    Packed b cost l w cut s r := by
  have j : Ink b 1 0 (offset r M) :=
    m.ink.sub ((Ink.scalar hr.1).smul (.fixed 1))
  obtain ⟨U,u,eu⟩ := j.factor hr hp
  obtain ⟨F,f,ef⟩ := (m.fund a c hr s).factor hr hp
  refine ⟨_,_,_,_,_,m.ink.twin.symbol true,u.twin.symbol true,a.twin,f.twin,i.twin,?_⟩
  filter_upwards [world s,h,g,m.clear,m.ink.reg,eu,ef] with _ w h g cm rm eu ef
  constructor
  · intro p ζ hz
    unfold spread
    rw [eu _ (g.1 ⟨true,_,_⟩ hz),offset]
    abel
  · intro u p _ ζ hz
    exact h ⟨u,p,ζ⟩ hz
  · intro u p hp ζ hz
    let x : Spot := ⟨u,p,ζ⟩
    have hx : x.valid := hz
    have t : spread M true p ζ = M x := cm x _
    change drift s x.side (spread M true) x.p x.ζ + spread M true p ζ * A x +
      (A x)ᵀ * spread M true p ζ = (cut x.p / r)^2 • 1 - (F x)ᵀ * F x
    rw [w.drift hx (rm _ hx) cm,t,ef _ (g.2 _ hx hp),fund,div_eq_inv_mul,mul_pow,loss]
    abel

lemma packed_radius [Pace] [SymbolAlg] [FlowTheory] [Cabin]
    [Timing] [Sparse] [GoodSpan]
    {L : Hy ℝ} (t : Ticket faint WGeo.Yard.span L) (width : Scale cost l w)
    (c : Ink faint 1 0 (fun x => cut x.p))
    (off : Ev (∀ p : ESU, foldTime p.1 ∉ hearth → cut p = 1))
    (s : Sense) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≐[faint] 1 ∧
      ∀ r : Hy ℝ, Ev (0 < r) → r ≐[faint] 1 → Ev (r ≤ δ) →
        Packed faint cost l w cut s r := by
  obtain ⟨_,k⟩ := width.beat
  obtain ⟨_,g⟩ := t.global s
  obtain ⟨A,B,a,i,h⟩ := ((t.prelude k s).saturate g).extend.apply k
  obtain ⟨M,m,v⟩ := a.metric
  obtain ⟨δ,p,d,e⟩ := finite_threshold (Gap s A M cut) (fun _ => v.gap a.ink m off)
  exact ⟨δ,p,d,fun _ hp hr hl =>
    pack_flux a.ink m i h c hp hr (((e.and hp).and hl).mono fun ⟨⟨e,p⟩,l⟩ => e _ p l)⟩

open WGeo

omit [Span] in
theorem makeTransport [Pace] [LocalGeoAPI] [SymbolAlg] [FlowTheory] [Cabin]
    [Timing] [Sparse] [Yard] [YardOptics] [Soft.Geo.Match] :
    Transport where
  lyapunov ht _ _ _ width _ small off := by
    let : GoodSpan := ⟨ht⟩
    obtain ⟨_,t⟩ := tickets
    obtain ⟨a,pa,da,fa⟩ := packed_radius t width (.of_coeff small) off .pos
    obtain ⟨d,pd,dd,fd⟩ := packed_radius t width (.of_coeff small) off .neg
    rcases ev_or.mp (show Ev (a ≤ d ∨ d ≤ a) from .of_forall (le_total ..)) with e|e
    · refine ⟨a,pa,da,fun s => ?_⟩
      cases s with
      | pos => exact fa a pa da (.of_forall le_rfl)
      | neg => exact fd a pa da e
    · refine ⟨d,pd,dd,fun s => ?_⟩
      cases s with
      | pos => exact fa d pd dd e
      | neg => exact fd d pd dd (.of_forall le_rfl)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeTransport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
