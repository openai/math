module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.WideDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank

/-!
# Rapid approximation and the more general finite support criterion
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

section Point

open Ban

variable {X Y Z : Ban 𝕜 P} {S T : Y.Space}

theorem cost_proj_mono (f : X ⟶ Y) (h : S ≤ T) (s : ℝ) :
    ocost (f ≫ T.π) s ≤ ocost (f ≫ S.π) s := by
  have he : S.ι ≫ T.π = 0 := by
    rwa [le_ker_iff.symm, T.ker_π]
  have hq : ocost (S.desc _ he) 0 = 0 := by simp
  simpa [hq] using ocost_comp (f ≫ S.π) (S.desc _ he) s 0

theorem cost_proj_bound (f : X ⟶ Y) (q : Y ⟶ Z) (h : S.ι ≫ q = 0)
    (hq : ocost q 0 = 0) (s : ℝ) :
    ocost (f ≫ q) s ≤ ocost (f ≫ S.π) s := by
  have : ocost (S.desc _ h) 0 = 0 := by simpa
  simpa [this] using ocost_comp (f ≫ S.π) (S.desc _ h) s 0

end Point

section Family
variable {I J : Type*} {X Y Z : I → Ban 𝕜 P}
  {f g : ∀ i, X i ⟶ Y i}

theorem wideApprox_iff : WideApprox f ↔
    ∃ (p : Envelope) (c : ℝ≥0∞), c ≠ ⊤ ∧
      ∀ᶠ n in atTop, ∀ i, ∃ S : (Y i).Space,
        S.rank ≤ ENNReal.ofReal (p n) ∧ ocost (f i ≫ S.π) (-overshoot n) ≤ c := by
  constructor
  · rintro ⟨r,hr,c,hc,w⟩
    refine ⟨.of hr,c,hc,?_⟩
    filter_upwards [w] with n hn i
    obtain ⟨K,k,hK,h⟩ := hn i
    exact ⟨Ban.range k,(Ban.rk_le_source _).trans (hK.trans
      (ENNReal.ofReal_le_ofReal (Envelope.le_of _ _))),
      h _ _ (Ban.range_comp_π _) (by simp)⟩
  · rintro ⟨p,c,hc,w⟩
    refine ⟨p,p.below,c,hc,?_⟩
    filter_upwards [w] with n hn i
    obtain ⟨S,hs,h⟩ := hn i
    exact ⟨_,S.ι,hs,fun _ q hk hq => (cost_proj_bound _ q hk hq _).trans h⟩

theorem WideApprox.real (hf : WideApprox f) :
    WideApprox (fun i => (f i).real) := by
  obtain ⟨p,c,hc,w⟩ := wideApprox_iff.mp hf
  refine wideApprox_iff.mpr ⟨p,c,hc,w.mono fun _ hn i => ?_⟩
  obtain ⟨S,hs,h⟩ := hn i
  rw [← Ban.ocost_real] at h
  exact ⟨S.real,hs,h⟩

theorem WideApprox.depth (hf : WideApprox f) (d : ℝ) :
    ∃ (p : Envelope) (c : ℝ≥0∞), c ≠ ⊤ ∧
      ∀ᶠ n in atTop, ∀ i, ∃ S : (Y i).Space,
        S.rank ≤ ENNReal.ofReal (p n) ∧ ocost (f i ≫ S.π) (-(drive n + d)) ≤ c := by
  obtain ⟨p,c,hc,w⟩ := wideApprox_iff.mp hf
  refine ⟨p.shift 3,c,hc,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 3).eventually w, overshoot_shift d] with n hn hd i
  obtain ⟨S,hs,h⟩ := hn i
  exact ⟨S,hs,(ocost_mono _ (neg_le_neg hd)).trans h⟩

theorem WideApprox.comp_left {g : ∀ i, Y i ⟶ Z i} (hg : WideApprox g) (hf : Tight f) :
    WideApprox (fun i => f i ≫ g i) := by
  obtain ⟨d,_,hd⟩ := hf.exists_one
  obtain ⟨p,c,hc,w⟩ := hg.depth d
  refine wideApprox_iff.mpr ⟨p,1+c,by simp [hc],w.mono fun n hn i => ?_⟩
  obtain ⟨S,hs,h⟩ := hn i
  refine ⟨S,hs,?_⟩
  rw [Category.assoc]
  refine (ocost_mono _ ?_).trans ((ocost_comp _ _ _ _).trans (add_le_add (hd i) h))
  linarith [overshoot_le_drive n]

theorem WideApprox.comp_right {g : ∀ i, Y i ⟶ Z i} (hf : WideApprox f) (hg : Tight g) :
    WideApprox (fun i => f i ≫ g i) := by
  obtain ⟨d,_,hd⟩ := hg.exists_one
  obtain ⟨p,c,hc,w⟩ := hf.depth (d+1)
  refine wideApprox_iff.mpr ⟨p,c+1,by simp [hc],w.mono fun n hn i => ?_⟩
  obtain ⟨S,hs,h⟩ := hn i
  let T := S.push (g i)
  have e : S.push (g i) ≤ T := le_rfl
  refine ⟨T,(S.rank_push_le _).trans hs,?_⟩
  rw [Category.assoc, ← Ban.Space.π_quotMap _ e, ← Category.assoc]
  have h' := (Ban.Space.ocost_quotMap _ e (by show d < d+1; linarith)).trans (hd i)
  refine (ocost_mono _ ?_).trans ((ocost_comp _ _ _ _).trans (add_le_add h h'))
  linarith [overshoot_le_drive n]

theorem WideApprox.add (hf : WideApprox f) (hg : WideApprox g) :
    WideApprox (fun i => f i + g i) := by
  obtain ⟨p,c,hc,w⟩ := hf.depth 1
  obtain ⟨q,d,hd,u⟩ := hg.depth 1
  refine wideApprox_iff.mpr ⟨p+q,c+d,by simp [hc, hd],?_⟩
  filter_upwards [w,u] with n wn un i
  obtain ⟨S,hs,h⟩ := wn i
  obtain ⟨T,ht,k⟩ := un i
  refine ⟨S ⊔ T, (Ban.Space.rank_sup_le ..).trans ?_, ?_⟩

  · rw [Envelope.add_apply, ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
    exact add_le_add hs ht
  · rw [Preadditive.add_comp]
    refine (ocost_add _ _ ?_).trans (add_le_add
      ((cost_proj_mono _ le_sup_left _).trans h)
      ((cost_proj_mono _ le_sup_right _).trans k))
    rw [← two_mul]
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [overshoot_le_drive n]

end Family

/-! ## Finite supports via the unit graph test -/

open Probe Probe.RAb Probe.RAb.Part

variable {I J : Type*}

/-- Negligibility of an array of costs, with I denoting rows. -/
def Faint (c : I → ℕ → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i (s : Finset ℕ),
    (∀ n ∈ s, N ≤ n) → ∑ n ∈ s, c i n ≤ ε

theorem Faint.mono {c d : I → ℕ → ℝ≥0∞}
    (hd : Faint d) (h : ∀ i n, c i n ≤ d i n) : Faint c :=
  fun ε hε => (hd ε hε).imp fun _ w i s hs =>
    le_trans (Finset.sum_le_sum fun n _ => h i n) (w i s hs)

/-- A family of arrows of subexponential rank, to serve as supports. -/
structure Fence (Y : I → Ban 𝕜 P) where
  obj (i : I) (n : ℕ) : Ban 𝕜 P
  arrow (i : I) (n : ℕ) : obj i n ⟶ Y i
  bound : ∃ p : Envelope, ∀ i n, (obj i n).rank ≤ ENNReal.ofReal (p n)

variable {X Y : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i}

namespace Fence

/-- Unit graph outputs. -/
def output {A B : Ban 𝕜 P} (f : A ⟶ B) :=
  (A.ball 1).image f.hom ⊓ B.ball 1

def shadow (A : Fence Y) (i n) :=
  Part.image ⊤ (A.arrow i n).hom

/-- Numerical finite support criterion.
One can equivalently work with closed subspaces here (enlarge to
the closure of the image). In place of balls in quotients, we
measure against sums; the choice between these doesn't matter
since each radius can be decreased.
-/
def Holds (A : Fence Y) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ a : ℝ, Faint (fun i n =>
    h (output (f i)) (A.shadow i n + (Y i).ball (Real.exp (a * 2^n))))

def Isometric (A : Fence Y) : Prop :=
  ∀ i n (r : ℝ), 0 < r →
    ((Y i).ball r).preimage (A.arrow i n).hom = (A.obj i n).ball r

omit [P.Saturated] in
theorem Holds.mono {A B : Fence Y} (ha : A.Holds f)
    (h : ∀ i n, A.shadow i n ≤ B.shadow i n) : B.Holds f :=
  fun a => (ha a).mono fun i n => h_anti_right _ (add_le_add (h i n) le_rfl)

def reindex (A : Fence Y) (u : J → I) : Fence (fun j => Y (u j)) where
  obj j := A.obj (u j)
  arrow j := A.arrow (u j)
  bound := A.bound.imp fun _ h j => h (u j)

omit [P.Saturated] in
theorem Holds.reindex {A : Fence Y} (ha : A.Holds f) (u : J → I) :
    (A.reindex u).Holds (fun j => f (u j)) :=
  fun a ε hε => (ha a ε hε).imp fun _ h j => h (u j)

def real (A : Fence Y) : Fence (fun i => (Y i).real) where
  obj i n := (A.obj i n).real
  arrow i n := (A.arrow i n).real
  bound := A.bound

omit [P.Saturated] in
theorem Isometric.real {A : Fence Y} (ha : A.Isometric) :
    A.real.Isometric := ha

omit [P.Saturated] in
theorem Holds.real {A : Fence Y} (ha : A.Holds f) :
    A.real.Holds (fun i => (f i).real) := ha

end Fence

/-- Tight, and satisfying the finite support criterion. -/
structure Tamed (f : ∀ i, X i ⟶ Y i) : Prop where
  tight : Tight f
  fenced : ∃ A : Fence Y, A.Holds f

theorem Tamed.reindex (hf : Tamed f) (u : J → I) : Tamed (fun i => f (u i)) := by
  obtain ⟨_,h⟩ := hf.fenced
  exact ⟨hf.tight.reindex _,_,h.reindex u⟩

theorem Tamed.real (hf : Tamed f) : Tamed (fun i => (f i).real) := by
  obtain ⟨_,h⟩ := hf.fenced
  exact ⟨hf.tight.real,_,h.real⟩

/-! ### Supports by subspaces -/

structure Foot (Y : I → Ban 𝕜 P) where
  space (i : I) (n : ℕ) : (Y i).Space
  bound : ∃ p : Envelope, ∀ i n, (space i n).rank ≤ ENNReal.ofReal (p n)

namespace Foot

def fence (A : Foot Y) : Fence Y where
  obj i n := (A.space i n).obj
  arrow i n := (A.space i n).ι
  bound := A.bound

omit [P.Saturated] in
theorem isometric (A : Foot Y) : A.fence.Isometric := fun _ _ _ _ => rfl

omit [P.Saturated] in
theorem shadow (A : Foot Y) (i n) :
    A.fence.shadow i n = (A.space i n).part := rfl

instance : Preorder (Foot Y) := Preorder.lift space

instance : Nonempty (Foot Y) :=
  ⟨⟨fun _ _ => ⊥,.const 0,fun _ _ => by simp⟩⟩

instance : IsDirectedOrder (Foot Y) where
  directed A B := by
    have : ∃ p : Envelope, ∀ j n, (A.space j n ⊔ B.space j n).rank ≤ ENNReal.ofReal (p n) := by
      obtain ⟨p,hp⟩ := A.bound
      obtain ⟨q,hq⟩ := B.bound
      refine ⟨p+q,fun j n => (Ban.Space.rank_sup_le ..).trans ?_⟩
      rw [Envelope.add_apply,ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
      exact add_le_add (hp j n) (hq j n)
    exact ⟨⟨_,this⟩,fun _ _ => le_sup_left,fun _ _ => le_sup_right⟩

end Foot

theorem Fence.rank_foot (A : Fence Y) :
    ∃ p : Envelope, ∀ i n, (Ban.range (A.arrow i n)).rank ≤ ENNReal.ofReal (p n) :=
  A.bound.imp fun _ h i n => (Ban.rk_le_source _).trans (h i n)

def Fence.foot (A : Fence Y) : Foot Y where
  space i n := Ban.range (A.arrow i n)
  bound := A.rank_foot

theorem Tamed.eventually (hf : Tamed f) :
    ∀ᶠ B : Foot Y in atTop, B.fence.Holds f := by
  obtain ⟨A,ha⟩ := hf.fenced
  filter_upwards [eventually_ge_atTop A.foot] with B h
  refine ha.mono fun i n => ?_
  rw [B.shadow,Fence.shadow,← Subobject.part_image,Ban.Space.part,Subobject.part_le_iff]
  exact (Ban.image_le_range _).trans (h i n)

theorem Tamed.fence (hf : Tamed f) : ∃ A : Fence Y, A.Isometric ∧ A.Holds f := by
  obtain ⟨B,h⟩ := hf.eventually.exists
  exact ⟨_,B.isometric,h⟩

open Ban in
/-- Enlarge a real subspace to one defined over 𝕜 at cost at most doubling rank. -/
theorem enlarge_space {A : Ban 𝕜 P} (S : A.real.Space) :
    ∃ T : A.Space, S ≤ T.real ∧ T.rank ≤ S.rank + S.rank := by
  let p (z : 𝕜) : A.real ⟶ A.real := (z • 𝟙 A).real
  let j : 𝕜 := RCLike.I
  let T := S ⊔ S.push (p j)
  have h (z : 𝕜) : S.push (p z) ≤ T := by
    have e : p z = RCLike.re z • 𝟙 A.real + RCLike.im z • p j := by
      dsimp only [p]
      rw [← id_real, ← smul_real, ← smul_real, ← add_real]
      congr 1
      rw [← smul_assoc, Algebra.smul_def]
      change z • 𝟙 A = (RCLike.re z : 𝕜) • _ + ((RCLike.im z : 𝕜) * RCLike.I) • _
      rw [← add_smul, RCLike.re_add_im]
    have w (f : A.real ⟶ A.real) : S.push f ≤ T ↔ S.ι ≫ f ≫ T.π = 0 := by
      rw [← Category.assoc, ← range_le_ker_iff, Space.range_ι_comp, T.ker_π]
    have a : S.ι ≫ T.π = 0 := by rw [← le_ker_iff, T.ker_π]; exact le_sup_left
    have b : S.ι ≫ p j ≫ T.π = 0 := (w _).mp le_sup_right
    rw [w,e]
    simp [a,b]
  have hs : A.Stable T.sub := by
    intro z
    rw [show A.scalar z = (p z).hom from by simp [p, smul_hom]]
    apply (Space.push_le (S := T) (T := T)).mp
    rw [show T = S ⊔ S.push (p j) from rfl, Space.push_sup, ← Space.push_comp,
      show p j ≫ p z = p (z*j) by simp [p, ← comp_real, mul_smul]]
    exact sup_le (h _) (h _)
  exact ⟨⟨T.sub, hs, T.closed⟩, (show S ≤ T from le_sup_left),
    show T.rank ≤ S.rank + S.rank from
    (Space.rank_sup_le ..).trans (add_le_add le_rfl (S.rank_push_le _))⟩

@[simp] theorem tamed_real_iff : Tamed (fun i => (f i).real) ↔ Tamed f := by
  refine ⟨fun hf => ⟨tight_real_iff.mp hf.tight, ?_⟩, Tamed.real⟩
  obtain ⟨A,ha⟩ := hf.eventually.exists
  choose T h b using fun i n => enlarge_space (A.space i n)
  have w : ∃ p : Envelope, ∀ i n, (T i n).rank ≤ ENNReal.ofReal (p n) := by
    obtain ⟨p,hp⟩ := A.bound
    refine ⟨p+p,fun i n => (b i n).trans ?_⟩
    rw [Envelope.add_apply, ENNReal.ofReal_add (p.nonneg _) (p.nonneg _)]
    exact add_le_add (hp i n) (hp i n)
  let B : Foot Y := ⟨T,w⟩
  refine ⟨B.fence, show B.fence.real.Holds (fun i => (f i).real) from ha.mono fun i n => ?_⟩
  exact Subobject.part_le_iff.mpr (h i n)

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
