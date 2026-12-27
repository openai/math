module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.Reduced

/-!
# Controlled motion of divisors

In a high degree linear system, one may impose jet constraints at
moving points with independent constraints at the anchor, tracking a
specified section in the kernel at the anchor. Also, simple zeros
of moving sections can be tracked.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

variable {I : Type}

namespace Control
variable {F : Filter I} {K : Type} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Vector control via coordinates. -/
def Vec (C : Control F (algebraMap K K)) (x : V) (y : I → V) : Prop :=
  ∀ ℓ : V →ₗ[K] K, C.Good (ℓ x) (fun i => ℓ (y i))

variable {C : Control F (algebraMap K K)}
variable {x x' : V} {y y' : I → V}

lemma vec_const (x : V) : C.Vec x (fun _ => x) := fun ℓ => C.const (ℓ x)

lemma Vec.congr (h : C.Vec x y) (e : y =ᶠ[F] y') : C.Vec x y' :=
  fun ℓ => (h ℓ).congr (e.fun_comp ℓ)

lemma Vec.eventually_ne (h : C.Vec x y) (hx : x ≠ 0) : ∀ᶠ i in F, y i ≠ 0 := by
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one K hx
  filter_upwards [(h ℓ).eventually_isUnit (by rw [hℓ]; exact isUnit_one)] with i hi
  exact fun he => hi.ne_zero (by rw [he, map_zero])


lemma Vec.sub (h : C.Vec x y) (h' : C.Vec x' y') :
    C.Vec (x-x') (fun i => y i - y' i) := by
  intro ℓ
  simp only [map_sub]
  exact (h ℓ).sub (h' ℓ)

lemma Vec.smul (h : C.Vec x y) {a b} (k : C.Good a b) :
    C.Vec (a • x) (fun i => b i • y i) := by
  intro ℓ
  simp only [map_smul, smul_eq_mul]
  exact k.mul (h ℓ)

/-- Impose linear equations while tracking an element of the kernel. -/
lemma lift_kernel {J : Type*} [Fintype J] (f : V →ₗ[K] J → K)
    (g : I → (V →ₗ[K] J → K)) (hf : Function.Surjective f)
    (hg : ∀ {a b}, C.Vec a b → ∀ j,
      C.Good (f a j) (fun i => g i (b i) j)) (hx : f x = 0) :
    ∃ y, C.Vec x y ∧ ∀ᶠ i in F, g i (y i) = 0 := by
  classical
  suffices ∀ (s : Finset J) (a : V), (∀ j ∈ s, f a j = 0) →
      ∃ b, C.Vec a b ∧ ∀ᶠ i in F, ∀ j ∈ s, g i (b i) j = 0 by
    simpa [funext_iff] using this Finset.univ x (by rw [hx]; intros; rfl)
  intro s
  induction s using Finset.induction with
  | empty => exact fun a _ => ⟨_,vec_const a, by simp⟩
  | insert j s hj ih =>
    intro a ha
    obtain ⟨b,hb,hbe⟩ := ih a (fun _ h => ha _ (Finset.mem_insert_of_mem h))
    obtain ⟨c,hc⟩ := hf (Pi.single j 1)
    obtain ⟨d,hd,hde⟩ := ih c (by
      intro k hk
      have : k ≠ j := by rintro rfl; contradiction
      simp [hc, this])
    have ev := (hb.smul (hg hd j)).sub (hd.smul (hg hb j))
    rw [hc, Pi.single_eq_same, one_smul, ha j (by simp), zero_smul, sub_zero] at ev
    refine ⟨_, ev, ?_⟩
    filter_upwards [hbe,hde] with i h₁ h₂ k hk
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact sub_eq_zero.mpr (mul_comm ..)
    · rw [h₁ k hk, h₂ k hk, mul_zero, mul_zero, sub_zero]

lemma Vec.tracks {J : Type} (e : Module.Basis J K V) (h : C.Vec x y) :
    C.Tracks (Sch.affineSpace K J) (e.repr x) (fun i => e.repr (y i)) := by
  let z : J → C.run := fun j => ⟨(e.repr x j, fun i => e.repr (y i) j), h (e.coord j)⟩
  exact C.tracks (X := Sch.affineSpace K J) z


lemma Tracks.eventually_ne {X : Sch K} [IsSeparated X.scheme.hom]
    {a b : X.pts K} {s t : I → X.pts K} (hs : C.Tracks X a s)
    (ht : C.Tracks X b t) (hne : a ≠ b) :
    ∀ᶠ i in F, s i ≠ t i := by
  obtain ⟨z,hz,h⟩ := hs.prod ht
  have := X.diagonal_isClosedImmersion
  obtain ⟨J,hJ⟩ := X.diagonal.exists_ideal z
  have hbad : ¬ J ≤ RingHom.ker C.anchor := by
    rw [← hJ C.anchor C.anchor_base, hz]
    rintro ⟨x,e⟩
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact hne (e₁.symm.trans e₂)
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ J, C.anchor x ≠ 0 :=
    Set.not_subset.mp hbad
  filter_upwards [h,(C.good x).eventually_isUnit (isUnit_iff_ne_zero.mpr hx')]
    with i hi hix he
  have hk : J ≤ RingHom.ker (C.read i) := by
    rw [← hJ _ (C.read_base i), hi, he]
    exact ⟨_,rfl⟩
  exact hix.ne_zero (hk hx)

lemma tracks_fixed (C : Control F (algebraMap K K)) (X : Sch K) (a : X.pts K) :
    C.Tracks X a (fun _ => a) := by
  simpa using C.tracks_const X a

end Control

namespace Scene

open Sch LineBundle.Section PowerSeries

local notation "Ω" => AlgebraicClosure ℚ

variable {S : Scene I} {X : Sch Ω} [X.IsCurve] {L : LineBundle X}

attribute [local instance] smooth_dim_curve proper_curve

/-- Lift a simple zero of a section. -/
lemma lift_zero (t : L.Section) (x : X.pts Ω) (hx : t.app x ≠ 0)
    {s : L.Section} {v : I → L.Section} (h : S.scalar.Vec s v)
    (hs : s.order x = 1) :
    ∃ y, S.scalar.Tracks X x y ∧ ∀ᶠ i in S.base, (v i).app (y i) = 0 := by
  let b := Module.finBasis Ω L.Section
  let x' : t.basicOpen.obj.pts Ω := ⟨x,(t.mem_basicOpen_field _).mpr hx⟩
  obtain ⟨U,hU,hf⟩ := familyGraph_etale b t s x' hs
  let f := U.ι ≫ familyGraph b t
  let z : U.obj.pts Ω := ⟨_,hU⟩
  have e : f.onPts Ω z = ((fun j => b.repr s j), (0 : Ω)) :=
    (familyGraph_zero b t s _ x').mpr ⟨rfl, one_le_order_iff.mp hs.ge⟩
  have htar := (h.tracks b).prod (S.scalar.tracks_fixed (GS.Ga Ω).space (0:Ω))
  rw [← e] at htar
  obtain ⟨w,hw,hwe⟩ := S.scalar_hasLift.etale f (x := z) htar
  refine ⟨fun i => (w i).val.2.val, hw.map (U.ι ≫ prodSnd _ _ ≫ t.basicOpen.ι), ?_⟩
  filter_upwards [hwe] with i hi
  have he' : (familyGraph b t).onPts Ω ((w i).val.1,(w i).val.2) =
      ((fun j => b.repr (v i) j),(0 : Ω)) := hi
  exact ((familyGraph_zero b t (v i) _ _).mp he').2

lemma good_taylor (t : L.Section) {c : X.Arc} {d : I → X.Arc}
    (hc : t.SpansAt c) (hd : ∀ i, t.SpansAt (d i)) (h : S.arc.Tracks X c d)
    {s : L.Section} {v : I → L.Section} (hv : S.scalar.Vec s v) :
    S.arc.Good (L.taylor c hc.frame s) (fun i => L.taylor (d i) (hd i).frame (v i)) := by
  let b := Module.finBasis Ω L.Section
  have he : S.arc.Tracks t.basicOpen.obj ⟨c,hc⟩ (fun i => ⟨d i,hd i⟩) :=
    Control.tracks_of_open t.basicOpen.ι h
  have h' := ((S.tracks_arc (hv.tracks b)).prod he).map (familyRatio b t)
  let f := algebraMap Ω Ω⟦X⟧
  change S.arc.Tracks (GS.Ga Ω).space
    ((familyRatio b t).app f ((fun j => f (b.repr s j)), _))
    (fun i => (familyRatio b t).app f ((fun j => f (b.repr (v i) j)), _)) at h'
  simp only [familyRatio_app] at h'
  exact (Control.tracks_ga ..).mp h'


lemma has_nib_spans (t : L.Section) {x : X.pts Ω} {y : I → X.pts Ω}
    (hx : t.app x ≠ 0) (h : S.scalar.Tracks X x y) :
    ∃ N : S.Nib X, N.center = x ∧ N.pt =ᶠ[S.base] y ∧
      t.SpansAt N.anchor ∧ ∀ i, t.SpansAt (N.arc i) := by
  let j := t.basicOpen.ι
  let z : t.basicOpen.obj.pts Ω := ⟨x,(t.mem_basicOpen_field _).mpr hx⟩
  obtain ⟨w,hw,hwe⟩ := Control.tracks_lift j (x := z) h
  have : SmoothOfRelativeDimension 1 t.basicOpen.obj.scheme.hom := smooth_dim_etale j
  obtain ⟨N,hn,he⟩ := has_nib hw
  refine ⟨N.map j, ?_, ?_, N.anchor.property, fun i => (N.arc i).property⟩
  · rw [Nib.center_map, hn]; rfl
  · filter_upwards [he,hwe] with i hi hi'
    rw [Nib.pt_map, hi]
    exact hi'


variable {J B : Type*} [Fintype J] [Fintype B]

lemma lift_imposed (t : L.Section) {x : J → X.pts Ω} (hx : Function.Injective x)
    (ht : ∀ j, t.app (x j) ≠ 0) (m : J → ℕ)
    (hd : 2 * (X.genus : ℤ) - 2 + ↑(∑ j, m j) < L.degree)
    {s : L.Section} (hs : ∀ j, m j ≤ s.order (x j))
    {y : I → J → X.pts Ω} (hy : ∀ j, S.scalar.Tracks X (x j) (fun i => y i j)) :
    ∃ v, S.scalar.Vec s v ∧ ∀ᶠ i in S.base, ∀ j, m j ≤ (v i).order (y i j) := by
  choose N hn he ha hb using fun j => has_nib_spans t (ht j) (hy j)
  let f := LineBundle.jets m (fun j => (N j).regular.param (hn j)) (fun j => (ha j).frame)
  let g (i : I) := LineBundle.jets m (x := fun j => (N j).pt i)
    (fun j => ((N j).regularArc i).param rfl) (fun j => (hb j i).frame)
  have hf : Function.Surjective f := LineBundle.jets_surjective_closed _ _ _ hx hd
  have hg : ∀ {a b}, S.scalar.Vec a b → ∀ j, S.scalar.Good (f a j) (fun i => g i (b i) j) := by
    rintro a b h ⟨j,k⟩
    exact S.arc_coeff (good_taylor t (ha j) (hb j) (N j).tracks h) k.val
  obtain ⟨v,hv,hve⟩ := Control.lift_kernel f g hf hg ((LineBundle.jets_eq_zero ..).mpr hs)
  refine ⟨v,hv,?_⟩
  filter_upwards [hve,eventually_all.mpr he] with i hi hi' j
  rw [← hi' j]
  exact (LineBundle.jets_eq_zero ..).mp hi j

lemma tracks_injective {x : J → X.pts Ω} (hx : Function.Injective x)
    {y : I → J → X.pts Ω} (hy : ∀ j, S.scalar.Tracks X (x j) (fun i => y i j)) :
    ∀ᶠ i in S.base, Function.Injective (y i) := by
  suffices ∀ᶠ i in S.base, ∀ j k : J, j ≠ k → y i j ≠ y i k from
    this.mono (fun i hi j k => not_imp_not.mp (hi j k))
  simp only [eventually_all]
  exact fun j k h => (hy j).eventually_ne (hy k) (hx.ne h)

lemma lift_realizes (t : L.Section) {x : J → X.pts Ω} {z : B → X.pts Ω}
    (ht : ∀ j, t.app (Sum.elim x z j) ≠ 0) {m : J → ℕ}
    (hd : 2 * (X.genus : ℤ) - 2 + ↑(∑ j, m j) < L.degree)
    {s : L.Section} (hs : s.Realizes (Sum.elim x z) (Sum.elim m (fun _ => 1)))
    {y : I → J → X.pts Ω} (hy : ∀ j, S.scalar.Tracks X (x j) (fun i => y i j)) :
    ∃ v, ∃ (w : I → B → X.pts Ω), S.scalar.Vec s v ∧ (∀ j, S.scalar.Tracks X (z j) (fun i => w i j)) ∧
      ∀ᶠ i in S.base,
        (v i).Realizes (Sum.elim (y i) (w i)) (Sum.elim m (fun _ => 1)) := by
  obtain ⟨v,hv,hve⟩ := lift_imposed t (Sum.elim_injective.mp hs.inj).1
    (fun j => ht (.inl j)) m hd (fun j => (hs.order (.inl j)).ge) hy
  choose w hw hwe using fun j =>
    lift_zero t (z j) (ht (.inr j)) hv ((hs.order (.inr j)).trans Nat.cast_one)
  have he := tracks_injective hs.inj (y := fun i => Sum.elim (y i) (fun j => w j i))
    (S := S) (by rintro (j | j); exact hy j; exact hw j)
  refine ⟨_,_,hv,hw,?_⟩
  filter_upwards [hv.eventually_ne hs.ne, hve, eventually_all.mpr hwe, he] with i hn hi hi' hii
  apply realizes_of_le hn hii hs.degree
  rintro (j|j)
  · exact hi j
  · exact one_le_order_iff.mpr (hi' j)


lemma lift_realizes_open {V : Sch Ω} (f : V ⟶ X) [IsOpenImmersion f.scheme.left]
    (t : L.Section) {x : J → V.pts Ω} {z : B → V.pts Ω}
    (ht : ∀ j, t.app (f.onPts _ (Sum.elim x z j)) ≠ 0) {m : J → ℕ}
    (hd : 2 * (X.genus : ℤ) - 2 + ↑(∑ j, m j) < L.degree)
    {s : L.Section} (hs : s.Realizes (f.onPts _ ∘ Sum.elim x z) (Sum.elim m (fun _ => 1)))
    {y : I → J → V.pts Ω} (hy : ∀ j, S.scalar.Tracks V (x j) (fun i => y i j)) :
    ∃ v, ∃ w : I → B → V.pts Ω, S.scalar.Vec s v ∧
      (∀ j, S.scalar.Tracks V (z j) (fun i => w i j)) ∧
      ∀ᶠ i in S.base,
        (v i).Realizes (f.onPts _ ∘ Sum.elim (y i) (w i)) (Sum.elim m (fun _ => 1)) := by
  change ∀ j, t.app ((f.onPts _ ∘ Sum.elim x z) j) ≠ 0 at ht
  rw [Sum.comp_elim] at ht hs
  obtain ⟨v,u,hv,hu,he⟩ := lift_realizes t ht hd hs (y := fun i => f.onPts _ ∘ y i)
    (fun j => (hy j).map f)
  choose w hw hwe using fun j => Control.tracks_lift f (x := z j) (hu j)
  refine ⟨_,fun i j => w j i,hv,hw,?_⟩
  filter_upwards [he, eventually_all.mpr hwe] with i hi e
  rw [Sum.comp_elim, show f.onPts _ ∘ (fun j => w j i) = u i from funext e]
  exact hi

end Scene

/-- Patch data that is valid eventually. Index by `Option I`, with an anchor. -/
lemma patch_valid {A : Sort*} {P : A → Prop} {x : A} (hx : P x)
    {F : Filter I} {y : I → A} (hy : ∀ᶠ i in F, P (y i)) :
    ∃ z : Option I → A, z none = x ∧ (∀ i, P (z i)) ∧
      ∀ᶠ i in F, z (some i) = y i := by
  classical
  let z : Option I → A
    | none => x
    | some i => if P (y i) then y i else x
  refine ⟨z,rfl,?_,?_⟩
  · rintro (_ | i)
    · exact hx
    · by_cases h : P (y i) <;> simp [z,h,hx]
  · exact hy.mono fun i hi => _root_.ite_eq_left hi

end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
