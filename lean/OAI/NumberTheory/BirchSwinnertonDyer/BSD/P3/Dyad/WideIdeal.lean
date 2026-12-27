module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Fence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Ideal

/-!
# Finite support: ideal properties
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

section Family
variable {I J : Type*} {X Y Z : I → Ban 𝕜 P}
  {f g : ∀ i, X i ⟶ Y i}

theorem WideApprox.with_tight (hf : WideApprox f) (ht : Tight f) : Tamed f := by
  exact tamed_real_iff.mp (Internal.tamed_of_approx hf.real ht.real)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound in
theorem Rapid.tame (hf : Rapid f) : Tamed f := by
  obtain ⟨p,c,hc,w⟩ := hf.approximation
  let r := Envelope.poly (p.comp (Growth.id^3))
  refine tamed_real_iff.mp (WideApprox.with_tight ?_ hf.tight.real)
  refine ⟨r, r.below,c,hc,.of_forall fun n i => ?_⟩
  obtain ⟨K,a,b,hK,h⟩ := w i (((2:ℝ)^n)^3) (one_le_pow₀ (one_le_pow₀ one_lt_two.le))
  refine ⟨K,b,?_,fun Z q e hq => ?_⟩
  · simpa [r, Envelope.poly, max_eq_right (show (0:ℝ) ≤ 2^n by positivity)]
  · have h' := ocost_comp ((f i).real - a ≫ b) q (-((2^n)^3)) 0

    rw [Preadditive.sub_comp, Category.assoc, e, Limits.comp_zero, sub_zero,
      hq, add_zero, add_zero] at h'
    exact (ocost_mono _ (neg_le_neg ((overshoot_le_drive n).trans (drive_cube n)))).trans
      (h'.trans h)

theorem Tamed.comp_right {g : ∀ i, Y i ⟶ Z i} (hf : Tamed f) (hg : Tight g) :
    Tamed (fun i => f i ≫ g i) := by
  exact tamed_real_iff.mp (Internal.tamed_comp_right hf.real hg.real)

theorem Tamed.comp_left {g : ∀ i, Y i ⟶ Z i} (hg : Tamed g) (hf : Tight f) :
    Tamed (fun i => f i ≫ g i) := by
  exact tamed_real_iff.mp (Internal.tamed_comp_left hg.real hf.real)

theorem Tamed.add (hf : Tamed f) (hg : Tamed g) :
    Tamed (fun i => f i + g i) := by
  exact tamed_real_iff.mp (Internal.tamed_add hf.real hg.real)

theorem Tamed.zero : Tamed (fun i => (0 : X i ⟶ Y i)) :=
  Rapid.zero.tame

/-! Some of the following formally parallels the polynomial
approximant API. We keep both since the latter regime comes
with additional cost growth control. -/
theorem Tamed.neg (hf : Tamed f) : Tamed (fun i => -f i) := by
  simpa using hf.comp_right (Tight.id Y).neg

theorem Tamed.sub (hf : Tamed f) (hg : Tamed g) : Tamed (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Family
section
def Trim {X Y : Ban 𝕜 P} (f : X ⟶ Y) : Prop := Tamed (fun _ : Unit => f)

theorem Tamed.trim {I : Type*} {X Y : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i}
    (hf : Tamed f) (i : I) : Trim (f i) :=
  hf.reindex (fun _ => i)

variable {X Y Z : Ban 𝕜 P} {f : X ⟶ Y}

theorem Trim.tamed {I : Type*} (hf : Trim f) : Tamed (fun _ : I => f) :=
  Tamed.reindex hf (fun _ => ())

@[simp] theorem trim_real_iff : Trim f.real ↔ Trim f := tamed_real_iff

alias ⟨_, Trim.real⟩ := trim_real_iff

theorem Trim.comp_right (hf : Trim f) (g : Y ⟶ Z) : Trim (f ≫ g) :=
  Tamed.comp_right hf (Tight.const g)

theorem Trim.comp_left (hf : Trim f) (g : Z ⟶ X) : Trim (g ≫ f) :=
  Tamed.comp_left hf (Tight.const g)

theorem Trim.neg (hf : Trim f) : Trim (-f) := Tamed.neg hf

@[simp] theorem trim_neg_iff : Trim (-f) ↔ Trim f :=
  ⟨fun h => neg_neg f ▸ h.neg, Trim.neg⟩

end
section
variable {X Y Z : Ban 𝕜 P} {f g : X ⟶ Y}

theorem Trim.zero : Trim (0 : X ⟶ Y) := Tamed.zero

theorem Trim.add (hf : Trim f) (hg : Trim g) : Trim (f + g) := Tamed.add hf hg

theorem Trim.sub (hf : Trim f) (hg : Trim g) : Trim (f - g) := Tamed.sub hf hg

theorem Fast.tame (hf : Fast f) : Trim f := Rapid.tame hf

theorem Trim.finite_source (h : X.Finite) : Trim f :=
  (Fast.finite_source h).tame
theorem Trim.symm (h : Trim (f - g)) : Trim (g - f) := by simpa using h.neg

theorem Trim.trans {k : X ⟶ Y} (h : Trim (f - g)) (h' : Trim (g - k)) : Trim (f - k) := by
  simpa using h.add h'

theorem Trim.refl (f : X ⟶ Y) : Trim (f - f) := by rw [sub_self]; exact Trim.zero

theorem Trim.comp {u v : Y ⟶ Z}
    (h : Trim (f - g)) (h' : Trim (u - v)) : Trim (f ≫ u - g ≫ v) := by
  simpa [Preadditive.sub_comp, Preadditive.comp_sub] using (h.comp_right u).add (h'.comp_left g)

theorem Trim.inv_sub_inv [IsIso f] [IsIso g] (h : Trim (f - g)) : Trim (inv f - inv g) := by
  simpa [Preadditive.sub_comp, Preadditive.comp_sub] using ((h.symm.comp_left (inv f)).comp_right (inv g))

theorem Trim.comp_sub_id {u v : X ⟶ X} (h : Trim (u - 𝟙 _)) (h' : Trim (v - 𝟙 _)) :
    Trim (u ≫ v - 𝟙 _) := by simpa using h.comp h'

theorem Trim.inv_sub_id {u : X ⟶ X} [IsIso u] (h : Trim (u - 𝟙 _)) :
    Trim (inv u - 𝟙 _) := by simpa using h.inv_sub_inv

theorem Trim.conj_sub_id {u : X ⟶ X} (h : Trim (u - 𝟙 _)) (g : X ⟶ Y) [IsIso g] :
    Trim (inv g ≫ u ≫ g - 𝟙 _) := by
  simpa [Preadditive.sub_comp, Preadditive.comp_sub] using (h.comp_right g).comp_left (inv g)

/-! ### Blocks -/

variable {A B : Ban 𝕜 P} (s : BinSum A B)

theorem trim_lift_iff {a : X ⟶ A} {b : X ⟶ B} :
    Trim (s.lift a b) ↔ Trim a ∧ Trim b := by
  constructor
  · intro h
    exact ⟨by simpa using h.comp_right s.fst, by simpa using h.comp_right s.snd⟩
  · exact fun h => (h.1.comp_right _).add (h.2.comp_right _)

theorem trim_desc_iff {a : A ⟶ X} {b : B ⟶ X} :
    Trim (s.desc a b) ↔ Trim a ∧ Trim b := by
  constructor
  · intro h
    exact ⟨by simpa using h.comp_left s.inl, by simpa using h.comp_left s.inr⟩
  · exact fun h => (h.1.comp_left _).add (h.2.comp_left _)

theorem trim_mat_iff (t : BinSum X Y) {a : A ⟶ X} {b : B ⟶ X} {c : A ⟶ Y} {d : B ⟶ Y} :
    Trim (s.mat t a b c d) ↔ Trim a ∧ Trim b ∧ Trim c ∧ Trim d := by
  rw [BinSum.mat, trim_lift_iff, trim_desc_iff, trim_desc_iff, and_assoc]

theorem trim_entries_iff (t : BinSum X Y) {f : s.pt ⟶ t.pt} :
    Trim f ↔ Trim (s.inl ≫ f ≫ t.fst) ∧ Trim (s.inr ≫ f ≫ t.fst) ∧
      Trim (s.inl ≫ f ≫ t.snd) ∧ Trim (s.inr ≫ f ≫ t.snd) := by
  rw [← trim_mat_iff s t, s.mat_eta]

theorem trim_mat_sub_id_iff {a : A ⟶ A} {b : B ⟶ A} {c : A ⟶ B} {d : B ⟶ B} :
    Trim (s.mat s a b c d - 𝟙 _) ↔ Trim (a - 𝟙 _) ∧ Trim b ∧ Trim c ∧ Trim (d - 𝟙 _) := by
  rw [trim_entries_iff s s]
  simp [Preadditive.sub_comp, Preadditive.comp_sub]

end
section
open Paired Paired.Blocks

variable {I : Type*} [AddCommGroup I] [One I]

/-- Trim deviations in all four blocks at each lane. -/
def TrimPair (X : Pair (Ban 𝕜 P) I) : Prop :=
  ∀ t i, Trim ((X.blocks - basic X.R).get t i)

variable {X Y Z : Pair (Ban 𝕜 P) I} {R : I → Ban 𝕜 P}

theorem trimPair_reference (R : I → Ban 𝕜 P) : TrimPair (reference R) := by
  intro t i
  cases t <;> simp [Trim.zero]

theorem trimPair_iff : TrimPair X ↔
    ∀ i, Trim (X.blocks.a i) ∧ Trim (X.blocks.b i) ∧ Trim (X.blocks.c i) ∧
      Trim (X.blocks.p i - 𝟙 _) := by
  constructor
  · intro h i
    simpa using And.intro (h .a i) (And.intro (h .b i) (And.intro (h .c i) (h .p i)))
  · intro h t i
    obtain ⟨ha,hb,hc,hp⟩ := h i
    cases t <;> simpa

theorem TrimPair.a (h : TrimPair X) (i : I) : Trim (X.blocks.a i) :=
  ((trimPair_iff.mp h) i).1

theorem TrimPair.b (h : TrimPair X) (i : I) : Trim (X.blocks.b i) :=
  ((trimPair_iff.mp h) i).2.1

theorem TrimPair.c (h : TrimPair X) (i : I) : Trim (X.blocks.c i) :=
  ((trimPair_iff.mp h) i).2.2.1

theorem TrimPair.p (h : TrimPair X) (i : I) : Trim (X.blocks.p i - 𝟙 _) :=
  ((trimPair_iff.mp h) i).2.2.2

theorem TrimPair.finite (h : ∀ i, (X.R i).Finite) : TrimPair X :=
  fun _ i => Trim.finite_source (h i)

@[simp]
theorem trimPair_real_iff : TrimPair (X.map (Ban.forgetReal 𝕜 P)) ↔ TrimPair X := by
  rw [trimPair_iff, trimPair_iff]
  exact forall_congr' fun i =>
    (trim_real_iff (f := X.blocks.a i)).and ((trim_real_iff (f := X.blocks.b i)).and
      ((trim_real_iff (f := X.blocks.c i)).and (trim_real_iff (f := X.blocks.p i - 𝟙 (X.R i)))))

alias ⟨_, TrimPair.real⟩ := trimPair_real_iff

theorem TrimPair.of_split_mono (h : TrimPair Y) (f : X ⟶ Y) (g : ∀ i, Y.R i ⟶ X.R i)
    (e : ∀ i, f.f i ≫ g i = 𝟙 _) : TrimPair X := by
  intro t i
  have hy := ((h t i).comp_left (f.f i)).comp_right (g _)
  rwa [(f.comm.sub_blocks (basic_inter _)).get, Category.assoc, e, Category.comp_id] at hy

theorem TrimPair.of_split_epi (h : TrimPair X) (f : X ⟶ Y) (g : ∀ i, Y.R i ⟶ X.R i)
    (e : ∀ i, g i ≫ f.f i = 𝟙 _) : TrimPair Y := by
  intro t i
  have hy := ((h t i).comp_right (f.f _)).comp_left (g i)
  rwa [← (f.comm.sub_blocks (basic_inter _)).get, ← Category.assoc, e, Category.id_comp] at hy

theorem TrimPair.iso (h : TrimPair X) (e : X ≅ Y) : TrimPair Y :=
  h.of_split_epi e.hom e.inv.f (fun i => congrArg (fun k => k.f i) e.inv_hom_id)

theorem trimPair_iso (e : X ≅ Y) : TrimPair X ↔ TrimPair Y :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

private theorem trim_block'_iff (x : Blocks R)
    {i j j' k : I} (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) :
    Trim (x.block' h e h' s t) ↔ Trim (x.a i) ∧ Trim (x.p j) ∧ Trim (x.b i) ∧ Trim (x.c j) := by
  subst j'
  subst j
  subst k
  rw [block'_rfl, block, trim_mat_iff]

theorem trimPair_d_iff (s : Sums X.R) :
    TrimPair X ↔ ∀ i, Trim (X.blocks.d s i - (basic _).d s i) := by
  simp only [← sub_d]
  simp only [d, trim_block'_iff]
  constructor
  · intro h i
    exact ⟨h .a _, h .p _, h .b _, h .c _⟩
  · intro h t i
    have hi := h i
    have hi' := h (i+1)
    rw [add_sub_cancel_right] at hi'
    cases t
    · exact hi'.1
    · exact hi'.2.2.1
    · exact hi.2.2.2
    · exact hi.2.1

theorem TrimPair.d (h : TrimPair X) (s : Sums X.R) (i : I) :
    Trim (X.blocks.d s i - (basic _).d s i) :=
  (trimPair_d_iff s).mp h i

theorem trimPair_coord {x y : Blocks R} {hx : IsDiff x} {hy : IsDiff y}
    (s : Sums R)
    (u : ∀ i, (s i).pt ⟶ (s i).pt)
    (hu : ∀ i, Trim (u i - 𝟙 _))
    (e : ∀ i, u i ≫ y.d s i = x.d s i ≫ u (i+1)) :
    TrimPair (Pair.mk R x hx) ↔ TrimPair (Pair.mk R y hy) := by
  rw [trimPair_d_iff s, trimPair_d_iff s]
  refine forall_congr' fun i => ?_
  have h1 := (hu i).comp (Trim.refl (y.d s i))
  rw [e, Category.id_comp] at h1
  have h2 := (Trim.refl (x.d s i)).comp (hu (i+1))
  rw [Category.comp_id] at h2
  have h := h2.symm.trans h1
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

end
section
open Paired Paired.Blocks
variable {I : Type*} [AddCommGroup I] [One I]
def TamedPair {J : Type*} (X : J → Pair (Ban 𝕜 P) I) : Prop :=
  ∀ t i, Tamed (fun j => ((X j).blocks - basic (X j).R).get t i)

variable {J J' : Type*} {X : J → Pair (Ban 𝕜 P) I}

theorem TamedPair.reindex (h : TamedPair X) (u : J' → J) : TamedPair (X ∘ u) :=
  fun t i => (h t i).reindex _

theorem TamedPair.trimPair (h : TamedPair X) (j : J) : TrimPair (X j) :=
  fun t i => (h t i).trim j

theorem TrimPair.tamedPair {W : Pair (Ban 𝕜 P) I} (h : TrimPair W) :
    TamedPair (fun _ : J => W) :=
  fun t i => (h t i).tamed

theorem TamedPair.real (h : TamedPair X) :
    TamedPair (fun j => (X j).map (Ban.forgetReal 𝕜 P)) := by
  intro t i
  have := (h t i).real
  cases t <;> exact this

theorem FastPair.tame {X : Pair (Ban 𝕜 P) I} (h : FastPair X) : TrimPair X :=
  fun t i => (h t i).tame

theorem RapidPair.tame (h : RapidPair X) : TamedPair X :=
  fun t i => (h t i).tame

end

/-! ## Common finite supports and a proxy for torsion -/

open Paired Paired.Blocks

variable {J : Type*}

/-- Fence on each lane. -/
abbrev Net (X : J → Pair (Ban 𝕜 P) (ZMod 2)) :=
  ∀ k, Fence (fun j => (X j).R k)

variable {X : J → Pair (Ban 𝕜 P) (ZMod 2)}

/-- Isometric and works simultaneously for all deviation blocks. -/
structure Net.Good (A : Net X) : Prop where
  isometric (k) : (A k).Isometric
  holds (t : Tag) (i) : (A (t.dst i)).Holds
    (fun j => ((X j).blocks - basic (X j).R).get t i)

theorem TamedPair.net (h : TamedPair X) : ∃ A : Net X, Net.Good A := by
  let l : Filter (∀ k, Foot (fun j => (X j).R k)) := Filter.pi (fun _ => atTop)
  have w (k) : Tendsto (fun A => A k) l atTop := tendsto_pi.mp tendsto_id k
  obtain ⟨A,hA⟩ := (eventually_all.mpr fun t =>
    eventually_all.mpr fun i => (w _).eventually (h t i).eventually).exists
  exact ⟨_,fun k => (A k).isometric,hA⟩

def Net.real (A : Net X) : Net (fun j => (X j).map (Ban.forgetReal 𝕜 P)) :=
  fun k => (A k).real

omit [P.Saturated] in
theorem Net.Good.real {A : Net X} (h : Net.Good A) : Net.Good A.real where
  isometric k := (h.isometric k).real
  holds t i := by
    have := (h.holds t i).real
    cases t <;> exact this

namespace WBox

variable {M N U V : Ban 𝕜 P}

open Real (exp)

def thick (i : M ⟶ U) (a e : ℝ) :=
  ((M.ball (exp a)).image i.hom) + U.ball (exp e)

/-- Part for reading a W-box from the actual differential.
`a` small-ball log radius (on N),
`b` big-ball log radius (on M),
`c` an upper cutoff, `e` an error tolerance. -/
def box (i : M ⟶ U) (j : N ⟶ V) (d : U ⟶ V) (a b c e : ℝ) :=
  N.ball (exp c) ⊓ (thick j a e + (thick i b e).image d.hom).preimage j.hom

/-- Price for shrinking the W-box at precision T
to a ball with log radius −2T. This serves as log volume on W;
any offsets cancel in the relative torsion. -/
def price (i : M ⟶ U) (j : N ⟶ V) (d : U ⟶ V) (T a b : ℝ) : ℝ :=
  (Probe.h (box i j d (a*T) (b*T) (24*T) ((-4)*T))
    (N.ball (exp ((-2)*T)))).toReal

omit [P.Saturated] in
theorem price_real (i : M ⟶ U) (j : N ⟶ V) (d : U ⟶ V) (T a b : ℝ) :
    price i.real j.real d.real T a b = price i j d T a b := rfl

end WBox

namespace Net

variable (A : Net X)

abbrev arrow (j : J) (n : ℕ) (k : ZMod 2) :=
  Ban.prodMap ((A (k-1)).arrow j n) ((A k).arrow j n)

/-- Price for one edge, k ↦ k+1. -/
def cost (j : J) (n : ℕ) (d : Blocks (X j).R) (a b : ℝ) (k : ZMod 2) :=
  WBox.price (A.arrow j n k) (A.arrow j n (k+1))
    (d.d (Ban.sums _) k) (2^n) a b

def alt (j : J) (n : ℕ) (d : Blocks (X j).R) (a b : ℝ) :=
  A.cost j n d a b 1 - A.cost j n d a b 0

def score (j : J) (n : ℕ) (d : Blocks (X j).R) :=
  A.alt j n d 0 8 + A.alt j n d 8 16 - A.alt j n d 0 16

/-- Proxy for relative dyadic torsion by a three-box computation. -/
def proxy (n : ℕ) (j : J) :=
  A.score j n (X j).blocks - A.score j n (basic (X j).R)

omit [P.Saturated] in
theorem cost_real (j : J) (n : ℕ) (d : Blocks (X j).R) (a b : ℝ) (k : ZMod 2) :
    A.real.cost j n (d.map (Ban.forgetReal 𝕜 P)) a b k = A.cost j n d a b k := by
  have h : (d.map (Ban.forgetReal 𝕜 P)).d (Ban.sums _) k =
      (d.d (Ban.sums _) k).real :=
    (d.map_d (Ban.forgetReal 𝕜 P) (Ban.sums _) k).symm
  have z := congrArg (fun t => WBox.price (A.arrow j n k).real
    (A.arrow j n (k+1)).real t (2^n) a b) h
  exact z.trans (WBox.price_real ..)

omit [P.Saturated] in
theorem proxy_real : A.real.proxy = A.proxy := by
  funext n j
  have h (d : Blocks (X j).R) :
      A.real.score j n (d.map (Ban.forgetReal 𝕜 P)) = A.score j n d := by
    simp only [score, alt, cost_real]
  exact congrArg₂ (· - ·) (h _) (h (basic _))

end Net

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
