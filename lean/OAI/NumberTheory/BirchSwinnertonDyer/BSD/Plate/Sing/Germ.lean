module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cup

@[expose] public noncomputable section

/-!
# Germs and support cohomology

The germ complex `CoGerm s M` along a set s is the quotient of cochains
by those supported away from s (germ zero at points of s). It has cup product,
pullback etc. Importantly, it acts by cup on cochains supported in s.

Restriction to s itself gives a DG map. For s open this is a strict iso.
For s closed with s and ambient both good, it's a quasi-isomorphism — see `GermClosed`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Function Set Topology Filter

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']
  {R : Type} [CommRing R]
  {f : X → Y} {g : Y → Z}
  {s s' : Set X} {t : Set Y} {w : Set Z}

/-- Germs of global cochains along a set. -/
abbrev CoGerm (s : Set X) (M : Type) [AddCommGroup M] :=
  (KSub (𝓟 s) M).Quot

abbrev gMk (s : Set X) (M : Type) [AddCommGroup M] : (Co X M).Hom (CoGerm s M) :=
  (KSub (𝓟 s) M).mkQ

theorem gMk_linear (s : Set X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (gMk s M).Linear R := DG.Sub.mkQ_linear _ R

theorem gMk_surjective (s : Set X) (M : Type) [AddCommGroup M] :
    Surjective (gMk s M) := DG.Sub.surjective_mkQ _

theorem gMk_eq_zero {a : Co X M} : gMk s M a = 0 ↔ ∀ x ∈ s, zeroNear x a :=
  (DG.Sub.mkQ_eq_zero _).trans eventually_principal

theorem gMk_eq {a b : Co X M} :
    gMk s M a = gMk s M b ↔ ∀ x ∈ s, zeroNear x (a - b) :=
  (DG.Sub.mkQ_eq _).trans eventually_principal

@[elab_as_elim]
theorem gInduction {p : CoGerm s M → Prop} (a : CoGerm s M) (mk : ∀ a, p (gMk s M a)) : p a :=
  (gMk_surjective s M).forall.mpr mk a

/-! ## Basic operations -/

def gCoeff (s : Set X) (u : M →+ N) : (CoGerm s M).Hom (CoGerm s N) :=
  (coeff X u).mapQ _ _ fun _ ha => mem_KSub.mpr ((mem_KSub.mp ha).mono fun _ h => h.coeff u)

@[simp] theorem gCoeff_gMk (s : Set X) (u : M →+ N) (a : Co X M) :
    gCoeff s u (gMk s M a) = gMk s N (coeff X u a) :=
  DG.Hom.mapQ_mkQ ..

theorem gCoeff_gMk_H (s : Set X) (u : M →+ N) (a : Betti X M) :
    (gCoeff s u).H ((gMk s M).H a) = (gMk s N).H (bCoeff X u a) :=
  DG.Hom.H_comm (gCoeff_gMk s u) a

@[simp] theorem gCoeff_id (s : Set X) (M : Type) [AddCommGroup M] :
    gCoeff s (.id M) = (CoGerm s M).id := by ext a; induction a using gInduction; simp

/-- Pull germs back. -/
def gPull (hf : Continuous f) (h : MapsTo f s t) (M : Type) [AddCommGroup M] :
    (CoGerm t M).Hom (CoGerm s M) :=
  (pull hf M).mapQ _ _ fun _ ha => mem_KSub.mpr
    (((tendsto_principal_principal.mpr h).eventually (mem_KSub.mp ha)).mono fun _ h => h.pull hf)

abbrev gShrink (h : s' ⊆ s) (M : Type) [AddCommGroup M] :=
  gPull continuous_id (show MapsTo id s' s from h) M

theorem gPull_linear (hf : Continuous f) (h : MapsTo f s t) (M R : Type) [AddCommGroup M]
    [CommRing R] [Module R M] : (gPull hf h M).Linear R :=
  (pull_linear hf M R).mapQ _ _ _

@[simp] theorem gPull_gMk (hf : Continuous f) (h : MapsTo f s t) (a : Co Y M) :
    gPull hf h M (gMk t M a) = gMk s M (pull hf M a) :=
  DG.Hom.mapQ_mkQ ..

theorem gPull_gMk_H (hf : Continuous f) (h : MapsTo f s t) (a : Betti Y M) :
    (gPull hf h M).H ((gMk t M).H a) = (gMk s M).H (bPull hf M a) :=
  DG.Hom.H_comm (gPull_gMk hf h) a

@[simp] theorem gPull_id (s : Set X) (M : Type) [AddCommGroup M] :
    gPull continuous_id (mapsTo_id s) M = (CoGerm s M).id := by
  ext a; induction a using gInduction; simp

theorem gPull_gPull (hf : Continuous f) (hg : Continuous g) (h : MapsTo f s t)
    (k : MapsTo g t w) (a : CoGerm w M) :
    gPull hf h M (gPull hg k M a) = gPull (hg.comp hf) (k.comp h) M a := by
  induction a using gInduction; simp [pull_pull]

theorem gPull_gPull_H (hf : Continuous f) (hg : Continuous g) (h : MapsTo f s t)
    (k : MapsTo g t w) (a : (CoGerm w M).H) :
    (gPull hf h M).H ((gPull hg k M).H a) = (gPull (hg.comp hf) (k.comp h) M).H a := by
  induction a using DG.H_induction; simp [gPull_gPull]

theorem gPull_gCoeff (hf : Continuous f) (h : MapsTo f s t) (u : M →+ N) (a : CoGerm t M) :
    gPull hf h N (gCoeff t u a) = gCoeff s u (gPull hf h M a) := by
  induction a using gInduction; simp [pull_coeff]

theorem gPull_gCoeff_H (hf : Continuous f) (h : MapsTo f s t) (u : M →+ N)
    (a : (CoGerm t M).H) :
    (gPull hf h N).H ((gCoeff t u).H a) = (gCoeff s u).H ((gPull hf h M).H a) :=
  DG.Hom.H_comm (gPull_gCoeff hf h u) a

/-! ## Restriction -/

/-- Pull germ to an actual space. -/
def gRestr (hf : Continuous f) (h : range f ⊆ t) (M : Type) [AddCommGroup M] :
    (CoGerm t M).Hom (Co X M) :=
  (KSub _ _).liftQ (pull hf M) fun _ ha =>
    forall_zeroNear.mp fun x =>
      (eventually_principal.mp (mem_KSub.mp ha) _ (h (mem_range_self x))).pull hf

theorem gRestr_linear (hf : Continuous f) (h : range f ⊆ t) (M R : Type) [AddCommGroup M]
    [CommRing R] [Module R M] : (gRestr hf h M).Linear R :=
  (pull_linear hf M R).liftQ _ _

@[simp] theorem gRestr_gMk (hf : Continuous f) (h : range f ⊆ t) (a : Co Y M) :
    gRestr hf h M (gMk t M a) = pull hf M a :=
  DG.Sub.liftQ_mkQ ..

@[simp] theorem gRestr_gMk_H (hf : Continuous f) (h : range f ⊆ t) (a : Betti Y M) :
    (gRestr hf h M).H ((gMk t M).H a) = bPull hf M a := by
  induction a using DG.H_induction; simp

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
theorem range_comp_subset (h : range f ⊆ t) (k : MapsTo g t w) : range (g ∘ f) ⊆ w := by
  rintro _ ⟨x,rfl⟩; exact k (h (mem_range_self x))

theorem gRestr_gPull (hf : Continuous f) (hg : Continuous g) (h : range f ⊆ t)
    (k : MapsTo g t w) (a : CoGerm w M) :
    gRestr hf h M (gPull hg k M a) = gRestr (hg.comp hf) (range_comp_subset h k) M a := by
  induction a using gInduction; simp [pull_pull]

theorem gRestr_gPull_H (hf : Continuous f) (hg : Continuous g) (h : range f ⊆ t)
    (k : MapsTo g t w) (a : (CoGerm w M).H) :
    (gRestr hf h M).H ((gPull hg k M).H a) =
      (gRestr (hg.comp hf) (range_comp_subset h k) M).H a := by
  induction a using DG.H_induction; simp [gRestr_gPull]

theorem pull_gRestr (hf : Continuous f) (hg : Continuous g) (h : range g ⊆ w) (a : CoGerm w M) :
    pull hf M (gRestr hg h M a) =
      gRestr (hg.comp hf) ((range_comp_subset_range ..).trans h) M a := by
  induction a using gInduction; simp [pull_pull]

theorem bPull_gRestr (hf : Continuous f) (hg : Continuous g) (h : range g ⊆ w)
    (a : (CoGerm w M).H) :
    bPull hf M ((gRestr hg h M).H a) =
      (gRestr (hg.comp hf) ((range_comp_subset_range ..).trans h) M).H a := by
  induction a using DG.H_induction; simp [pull_gRestr]

theorem gRestr_congr {f' : X → Y} (hf : Continuous f) (hf' : Continuous f')
    (h : range f ⊆ t) (h' : range f' ⊆ t) (M : Type) [AddCommGroup M]
    (e : ∀ x, f x = f' x) : gRestr hf h M = gRestr hf' h' M := by
  cases funext e; rfl

theorem gRestr_gCoeff (hf : Continuous f) (h : range f ⊆ t) (u : M →+ N) (a : CoGerm t M) :
    gRestr hf h N (gCoeff t u a) = coeff X u (gRestr hf h M a) := by
  induction a using gInduction; simp [pull_coeff]

theorem gRestr_gCoeff_H (hf : Continuous f) (h : range f ⊆ t) (u : M →+ N)
    (a : (CoGerm t M).H) :
    (gRestr hf h N).H ((gCoeff t u).H a) = bCoeff X u ((gRestr hf h M).H a) :=
  DG.Hom.H_comm (gRestr_gCoeff hf h u) a

theorem gRestr_surjective (hf : Continuous f) (h : range f ⊆ t) (hi : Injective f)
    (M : Type) [AddCommGroup M] : Surjective (gRestr hf h M) :=
  (DG.Sub.liftQ_surjective _ _).mpr (pull_surjective hf M hi)

/-- Germs over an open are just cochains on that open. -/
theorem gRestr_open (hf : IsOpenEmbedding f) (h : range f = t)
    (M : Type) [AddCommGroup M] : Bijective (gRestr hf.continuous h.subset M) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,gRestr_surjective _ _ hf.injective _⟩
  subst t
  intro a
  induction a using gInduction
  rw [gRestr_gMk,pull_eq_zero hf,gMk_eq_zero]
  rintro h _ ⟨x,rfl⟩; exact h x

theorem gRestr_qi_open (hf : IsOpenEmbedding f) (h : range f = t)
    (M : Type) [AddCommGroup M] : (gRestr hf.continuous h.subset M).QI :=
  DG.Hom.qi_of_bijective _ (gRestr_open hf h M)

/-! ## Cup product -/

def gCupWith (s : Set X) (p : M →+ N →+ L) :
    DG.Pair (CoGerm s M) (CoGerm s N) (CoGerm s L) :=
  (cupWith X p).mapQ _ _ _
    (fun _ ha b => mem_KSub.mpr ((mem_KSub.mp ha).mono fun _ h => h.cupWith_left p b))
    (fun a _ hb => mem_KSub.mpr ((mem_KSub.mp hb).mono fun _ h => h.cupWith_right p a))

@[simp] theorem gCupWith_gMk (s : Set X) (p : M →+ N →+ L) (a : Co X M) (b : Co X N) :
    gCupWith s p (gMk s M a) (gMk s N b) = gMk s L (cupWith X p a b) :=
  DG.Pair.mapQ_mkQ ..

theorem gCupWith_gMk_H (s : Set X) (p : M →+ N →+ L) (a : Betti X M) (b : Betti X N) :
    (gCupWith s p).H ((gMk s M).H a) ((gMk s N).H b) = (gMk s L).H (bCupWith X p a b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp

theorem gRestr_gCupWith (hf : Continuous f) (h : range f ⊆ t) (p : M →+ N →+ L)
    (a : CoGerm t M) (b : CoGerm t N) :
    gRestr hf h L (gCupWith t p a b) = cupWith X p (gRestr hf h M a) (gRestr hf h N b) := by
  induction a using gInduction; induction b using gInduction; simp [pull_cupWith]

theorem gRestr_gCupWith_H (hf : Continuous f) (h : range f ⊆ t) (p : M →+ N →+ L)
    (a : (CoGerm t M).H) (b : (CoGerm t N).H) :
    (gRestr hf h L).H ((gCupWith t p).H a b) =
      bCupWith X p ((gRestr hf h M).H a) ((gRestr hf h N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [gRestr_gCupWith]

/-! ## Action on supports -/

theorem kLeftWith_gMk_zero (p : M →+ N →+ L) {a : Co X M} (ha : gMk s M a = 0)
    (b : CoIn s N) :
    kLeftWith _ p a b = 0 := by
  ext; apply forall_zeroNear.mp
  intro x
  by_cases hx : x ∈ s
  · exact (gMk_eq_zero.mp ha x hx).cupWith_left p b
  · exact (supp_subset_iff.mp (supp_in b) x hx).cupWith_right p a

/-- Cup product action of germs on supported cochains. -/
def gActWith (s : Set X) (p : M →+ N →+ L) :
    DG.Pair (CoGerm s M) (CoIn s N) (CoIn s L) :=
  (kLeftWith _ p).desc (gMk s M) (CoIn s N).id (gMk_surjective s M)
    (fun b => ⟨b,rfl⟩) (fun _ b ha => kLeftWith_gMk_zero p ha b)
    (fun a _ hb => by rw [DG.id_apply] at hb; rw [hb,map_zero])

@[simp] theorem gActWith_gMk (p : M →+ N →+ L) (a : Co X M) (b : CoIn s N) :
    gActWith s p (gMk s M a) b = kLeftWith _ p a b :=
  DG.Pair.desc_apply ..

theorem gActWith_gMk_H (p : M →+ N →+ L) (a : Betti X M) (b : BettiIn s N) :
    (gActWith s p).H ((gMk s M).H a) b = (kLeftWith _ p).H a b := by
  induction a using DG.H_induction; induction b using DG.H_induction; simp

theorem kPull_gActWith (hf : Continuous f) (h : MapsTo f s t) (h' : f ⁻¹' t ⊆ s)
    (p : M →+ N →+ L) (a : CoGerm t M) (b : CoIn t N) :
    kPullIn hf h' L (gActWith t p a b) =
      gActWith s p (gPull hf h M a) (kPullIn hf h' N b) := by
  induction a using gInduction
  simp; ext; exact pull_cupWith hf p ..

theorem kPull_gActWith_H (hf : Continuous f) (h : MapsTo f s t) (h' : f ⁻¹' t ⊆ s)
    (p : M →+ N →+ L) (a : (CoGerm t M).H) (b : BettiIn t N) :
    (kPullIn hf h' L).H ((gActWith t p).H a b) =
      (gActWith s p).H ((gPull hf h M).H a) ((kPullIn hf h' N).H b) := by
  induction a using DG.H_induction; induction b using DG.H_induction
  simp [kPull_gActWith hf h h']

theorem gActWith_kSubset (h : s ⊆ s') (p : M →+ N →+ L)
    (a : CoGerm s' M) (b : CoIn s N) :
    gActWith s' p a (kSubset h N b) =
      kSubset h L (gActWith s p (gShrink h M a) b) := by
  induction a using gInduction; simp [gShrink]; rfl

theorem gActWith_kSubset_H (h : s ⊆ s') (p : M →+ N →+ L)
    (a : (CoGerm s' M).H) (b : BettiIn s N) :
    (gActWith s' p).H a ((kSubset h N).H b) =
      (kSubset h L).H ((gActWith s p).H ((gShrink h M).H a) b) := by
  induction a using DG.H_induction; induction b using DG.H_induction
  simp [gActWith_kSubset]

theorem kCoeff_gActWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L') (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : CoGerm s M) (b : CoIn s N) :
    kCoeff _ w (gActWith s p a b) =
      gActWith s p' (gCoeff s u a) (kCoeff _ v b) := by
  induction a using gInduction
  simp; ext; exact coeff_cupWith p p' u v w h ..

theorem kCoeff_gActWith_H (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L') (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : (CoGerm s M).H) (b : BettiIn s N) :
    (kCoeff _ w).H ((gActWith s p).H a b) =
      (gActWith s p').H ((gCoeff s u).H a) ((kCoeff _ v).H b) := by
  induction a using DG.H_induction; induction b using DG.H_induction
  simp [kCoeff_gActWith p p' u v w h]

section
variable (p : M →+ N →+ M') (q : M' →+ L →+ L')
    (r : N →+ L →+ N') (d : M →+ N' →+ L')
    (h : ∀ a b c, q (p a b) c = d a (r b c))
include h

theorem gActWith_assoc (a : CoGerm s M) (b : CoGerm s N) (c : CoIn s L) :
    gActWith s q (gCupWith s p a b) c = gActWith s d a (gActWith s r b c) := by
  induction a using gInduction; induction b using gInduction
  simp; ext; exact cupWith_assoc p q r d h ..

theorem gActWith_assoc_H (a : (CoGerm s M).H) (b : (CoGerm s N).H) (c : BettiIn s L) :
    (gActWith s q).H ((gCupWith s p).H a b) c =
      (gActWith s d).H a ((gActWith s r).H b c) := by
  induction a using DG.H_induction; induction b using DG.H_induction
  induction c using DG.H_induction; simp [gActWith_assoc p q r d h]

theorem gActWith_right_assoc (a : CoGerm s M) (b : CoIn s N) (c : Co X L) :
    kRightWith _ q (gActWith s p a b) c = gActWith s d a (kRightWith _ r b c) := by
  induction a using gInduction
  simp; ext; exact cupWith_assoc p q r d h ..

theorem gActWith_right_assoc_H (a : (CoGerm s M).H) (b : BettiIn s N) (c : Betti X L) :
    (kRightWith _ q).H ((gActWith s p).H a b) c =
      (gActWith s d).H a ((kRightWith _ r).H b c) := by
  induction a using DG.H_induction; induction b using DG.H_induction
  induction c using DG.H_induction; simp [gActWith_right_assoc p q r d h]

end

abbrev gAct (s : Set X) (R : Type) [CommRing R] :=
  gActWith s (.mul : R →+ R →+ R)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
