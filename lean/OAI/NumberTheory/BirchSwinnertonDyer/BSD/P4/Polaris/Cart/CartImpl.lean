module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polaris.Cart.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Through
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-! # Rational pointed legs, paired paths -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Polaris.Cart

open Common TruncPath CategoryTheory
open scoped TensorProduct

open scoped Analytic
open AlgebraicGeometry

variable {X Y Z : Sch ℚ} {a x : X.pts ℚ} {b y : Y.pts ℚ} {o z : Z.pts ℚ} {d e : ℕ}

/-- Two-pointed morphism. -/
structure Stem (o z : Z.pts ℚ) (a x : X.pts ℚ) where
  f : Z ⟶ X
  src : f.onPts ℚ o = a
  tgt : f.onPts ℚ z = x

variable (l : Stem o z a x) (r : Stem o z b y)

def Stem.leg : Leg (cx Z o) (cx X a) where
  f := ⟨_, l.f.continuous_app incQ⟩
  init := (l.f.naturality incQ rfl o).trans (congrArg _ l.src)

lemma Stem.endp : l.leg.f (cx Z z) = cx X x :=
  (l.f.naturality incQ rfl z).trans (congrArg _ l.tgt)

def Stem.pass (p : RatArc Z o z) : RatArc X a x := l.leg.go l.endp p

def Stem.chain (k : Stem a x b y) : Stem o z b y where
  f := l.f ≫ k.f
  src := (congrArg (k.f.onPts _) l.src).trans k.src
  tgt := (congrArg (k.f.onPts _) l.tgt).trans k.tgt

lemma Stem.pass_chain (k : Stem a x b y) (p : RatArc Z o z) :
    (l.chain k).pass p = k.pass (l.pass p) := by
  unfold pass Leg.go
  exact (send_comp (fun _ => rfl) p).symm

variable {I : Type}

private lemma journey [IsAffine X.scheme.left] [Smooth X.scheme.hom]
    [Finite I] [Nonempty I] (p : I → RatArc X a x) :
    ∃ (Z : Sch ℚ), Z.IsAffineCurve ∧
      ∃ (o z : Z.pts ℚ) (l : Stem o z a x) (w : I → RatArc Z o z), o ≠ z ∧ ∀ i, l.pass (w i) = p i := by
  let v : X.pts (DualNumber ℚ) := X.map (algebraMap _ _) rfl a
  have hv : X.map (DualNum.proj ℚ) rfl v = a := by
    unfold v
    rw [Sch.map_map]
    exact X.map_id _
  obtain ⟨Z, h, o, z, _, f, -, ha, hx, _, _, w, -, ne, hw⟩ :=
    Journey.throughPaths X incQ a x v hv p
  exact ⟨Z, h, o, z, ⟨f, ha, hx⟩, w, ne, hw⟩

open Limits in
private lemma realize [X.IsAffineCurve] [Y.IsAffineCurve]
    [Finite I] [Nonempty I] (p : I → RatArc X a x) (q : I → RatArc Y b y) :
    ∃ (Z : Sch ℚ), Z.IsAffineCurve ∧
      ∃ (o z : Z.pts ℚ) (l : Stem o z a x) (r : Stem o z b y) (w : I → RatArc Z o z),
        o ≠ z ∧ (∀ i, l.pass (w i) = p i) ∧ (∀ i, r.pass (w i) = q i) := by
  let W := X.prod Y
  have : IsAffineHom W.scheme.hom := by
    refine (Sch.prop_model_iff @IsAffineHom W.model (Sch.prodModel X.model Y.model)).mpr ?_
    change IsAffineHom (pullback.fst X.scheme.hom Y.scheme.hom ≫ X.scheme.hom)
    have : IsAffineHom (pullback.fst X.scheme.hom Y.scheme.hom) :=
      MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
    infer_instance
  have := isAffine_of_isAffineHom W.scheme.hom
  have : Smooth W.scheme.hom := by
    refine (Sch.prop_model_iff @Smooth W.model (Sch.prodModel X.model Y.model)).mpr ?_
    change Smooth (pullback.fst X.scheme.hom Y.scheme.hom ≫ X.scheme.hom)
    infer_instance
  let c : W.pts ℚ := (a, b)
  let t : W.pts ℚ := (x, y)
  let lx : Stem c t a x := ⟨X.prodFst Y, rfl, rfl⟩
  let ry : Stem c t b y := ⟨X.prodSnd Y, rfl, rfl⟩
  have aux (u : RatArc X a x) (v : RatArc Y b y) :
      ∃ w, lx.pass w = u ∧ ry.pass w = v := by
    induction u using Path.Homotopic.Quotient.ind with | _ u =>
    induction v using Path.Homotopic.Quotient.ind with | _ v =>
    exact ⟨Path.Homotopic.Quotient.mk ((u.prod v).map (X.prodHomeo Y incQ).symm.continuous),
      rfl, rfl⟩
  choose m hm hn using fun i => aux (p i) (q i)
  obtain ⟨Z, h, o, z, k, w, ne, hw⟩ := journey m
  exact ⟨Z, h, o, z, k.chain lx, k.chain ry, w, ne,
    fun i => by rw [Stem.pass_chain, hw, hm],
    fun i => by rw [Stem.pass_chain, hw, hn]⟩

/-- Two paths are realized simultaneously by a single pointed affine curve path.
The simultaneous arc map is onto; cf. PathMark.Whole.funnel. -/
lemma exists_joint [X.IsAffineCurve] [Y.IsAffineCurve]
    (u : RatArc X a x) (v : RatArc Y b y) :
    ∃ (Z : Sch ℚ), Z.IsAffineCurve ∧
      ∃ (o z : Z.pts ℚ) (l : Stem o z a x) (r : Stem o z b y) (w : RatArc Z o z),
        l.pass w = u ∧ r.pass w = v ∧ o ≠ z ∧ Together l.leg r.leg := by
  have h : Group.FG (Loop (cx X a) × Loop (cx Y b)) := inferInstance
  obtain ⟨S, hs, sf⟩ := Group.fg_iff.mp h
  have : Finite S := sf
  obtain ⟨Z, hz, o, z, l, r, w, ne, hu, hv⟩ := realize
    (prepend u (fun i : S => Loop.arc i.1.1)) (prepend v (fun i => Loop.arc i.1.2))
  exact ⟨Z, hz, o, z, l, r, w none, hu none, hv none, ne,
    together_of _ _ l.endp r.endp hs w u v hu hv⟩

abbrev Fine (X : Sch ℚ) {a : X.pts ℚ} (F : Flag d (cx X a)) :=
  GoodFil (X.bc incQ) d (cx X a) F

variable {F : Flag d (cx X a)} {G : Flag e (cx Y b)}

private lemma center (hf : Fine X F) {w} (p : Arc (cx Z o) w) :
    Gradient ⊤ length (F (cx X a)) (fun _ : Unit => F.view (l.leg.go rfl p)) :=
  gradient_pr finFil (fun _ => hf.graded _ _) (fun _ _ => Reg.const _)

private lemma inner (hf : Fine X F) {D : Set ℂ} (hD : IsOpen D)
    (p : Family (cx Z o)) (ha : ∀ w ∈ D, (Z.bc incQ).AnalyticPtAt (f := .id ℂ) p.x w)
    (hp : p.Flat D) {w} (hw : w ∈ D) :
    Gradient (holAt w) length (F (cx X a)) (fun i => F.view (l.leg.go rfl (p.q i))) :=
  gradient_pr finFil (fun _ => hf.graded _ _) fun C h =>
    hf.interior _ hD (l.leg.travel p) (fun i hi => (ha i hi).app (l.f.bc incQ))
      (l.leg.travel_flat hp) C h w hw

private lemma cusp (hf : Fine X F) (p : Family (cx Z o))
    (ha : Cusp (Z.bc incQ) (Real.exp 1) p.x) (hp : p.Flat (halfPlane (Real.exp 1))) :
    Gradient (moderate (fun w : {z : ℂ // z.re ≤ 0} => ‖w.1‖)) length (F (cx X a))
      (fun i => F.view (l.leg.go rfl (p.q i.1))) := by
  refine gradient_pr finFil (fun _ => hf.graded _ _) (hf.cusp (l.leg.travel p) ?_ (l.leg.travel_flat hp))
  obtain ⟨C, U, j, f, v, hC, hj, hv, h⟩ := ha
  refine ⟨C, U, j, f ≫ l.f.bc incQ, v, hC, hj, hv, fun i hi => ?_⟩
  obtain ⟨t, ht, he⟩ := h i hi
  exact ⟨t, ht, congrArg l.leg.f he⟩

lemma fine_flag [Y.IsAffineCurve] [Z.IsAffineCurve]
    (s : Function.Surjective (base l.leg r.leg d e))
    (hf : Fine X F) (hg : Fine Y G) :
    Fine Z (flag l.leg r.leg F G) where
  unit := by
    change 1 ∈ flag l.leg r.leg F G _
    rw [flag_base, Submodule.mem_comap, base_one]
    exact tuft_mem hf.unit hg.unit
  graded w p :=
    (flag_gradient l.leg r.leg F G s (fun _ => p) (center l hf p) (center r hg p)).same length_anti ()
  interior D hD p ha hp C h w hw :=
    (flag_gradient l.leg r.leg F G s p.q (inner l hf hD p ha hp hw)
      (inner r hg hD p ha hp hw)).reg finFil h
  cusp p ha hp C h :=
    (flag_gradient l.leg r.leg F G s (π := fun i : {z : ℂ // z.re ≤ 0} => p.x i.1)
      (fun i => p.q i.1) (cusp l hf p ha hp)
      (cusp r hg p ha hp)).reg finFil h

/-! ## Galois compatibility

Check on path classes. Their Galois images are limits of honest paths,
so duplication into factors late in an approximation stays coherent there.
-/
open Topology Filter
variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℚ_[ℓ] U] [Module ℚ_[ℓ] V]

def Weak (ℓ : ℕ) [Fact ℓ.Prime] {U : Type} [AddCommGroup U] [Module ℚ_[ℓ] U]
    (u : ℕ → U) (u₀ : U) : Prop :=
  ∀ f : Module.Dual ℚ_[ℓ] U, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀))

lemma approx [X.IsAffineCurve] (g : GalAbs ℚ) (p : RatArc X a x) :
    ∃ q : ℕ → RatArc X a x,
      Weak ℓ (fun n => cls _ _ (q n)) (galQ X d a x ℓ g (cls _ _ p)) := by
  obtain ⟨s, hs⟩ := gal.approx (ℓ := ℓ) (d := d) (emb g) (sent baseEmb p)
  choose q hq using fun n => (sent (X := X) (emb g)).surjective (s n)
  refine ⟨q, fun f => ?_⟩
  have h := hs (f.comp (ratSect X _ _ _ _ (emb g)).symm.toLinearMap)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hq, ← ratSect_cls, ← galQ.base_sect,
    LinearEquiv.symm_apply_apply] at h
  exact h

variable {u : ℕ → U} {v : ℕ → V} {u₀ : U} {v₀ : V}

lemma Weak.map (hu : Weak ℓ u u₀) (g : U →ₗ[ℚ_[ℓ]] V) :
    Weak ℓ (fun n => g (u n)) (g u₀) := fun f => hu (f.comp g)

lemma Weak.pair [FiniteDimensional ℚ_[ℓ] U] (hu : Weak ℓ u u₀) (hv : Weak ℓ v v₀) :
    Weak ℓ (fun n => u n ⊗ₜ[ℚ_[ℓ]] v n) (u₀ ⊗ₜ[ℚ_[ℓ]] v₀) := by
  intro f
  let B := Module.finBasis ℚ_[ℓ] U
  let g i := f.comp (TensorProduct.mk ℚ_[ℓ] U V (B i))
  have h (a : U) (b : V) :
      f (a ⊗ₜ[ℚ_[ℓ]] b) = ∑ i, B.coord i a * g i b := by
    conv_lhs => rw [← B.sum_repr a]
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul]
    rfl
  simp_rw [h]
  exact tendsto_finsetSum _ fun i _ => (hu _).mul (hv _)

lemma Weak.unique {u₁} (hu : Weak ℓ u u₀) (hv : Weak ℓ u u₁) : u₀ = u₁ := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ_[ℓ]]
  intro f
  rw [map_sub, tendsto_nhds_unique (hu f) (hv f), sub_self]

lemma trunc_sect (i : Ω →+* ℂ) (h : d ≤ e) (p : RatP X ℚ_[ℓ] e a x) :
    ratSect X _ _ _ _ i (trunc h p) = trunc h (ratSect X _ _ _ _ i p) :=
  (trunc_mapTo ..).symm

variable [X.IsAffineCurve] [Y.IsAffineCurve] [Z.IsAffineCurve]

lemma trunc_gal (h : d ≤ e) (g : GalAbs ℚ) (p : RatP X ℚ_[ℓ] e a x) :
    trunc h (galQ X e a x ℓ g p) = galQ X d a x ℓ g (trunc h p) := by
  apply (ratSect X _ _ _ _ (emb g)).injective
  rw [trunc_sect, galQ.base_sect, galQ.base_sect, trunc_sect, gal.trunc_eq]

lemma Stem.pass_weak (h : d ≤ e) {p : RatArc Z o z} {q : ℕ → RatArc Z o z} {g}
    (hp : Weak ℓ (fun n => cls _ _ (q n)) (galQ Z e o z ℓ g (cls _ _ p))) :
    Weak ℓ (fun n => cls _ _ (l.pass (q n))) (galQ X d a x ℓ g (cls _ _ (l.pass p))) := by
  have h₀ := hp.map (trunc h)
  rw [trunc_gal] at h₀
  simp only [trunc_cls] at h₀
  have h₁ := h₀.map (mapTo _ l.leg.init l.endp)
  rw [← Handle.map_galQ l.f l.src l.tgt _ (fun _ => rfl)] at h₁
  simp only [mapTo_cls] at h₁
  exact h₁

lemma joint_gal (d e : ℕ) (g) (p : RatArc Z o z) :
    joint l.leg r.leg _ d e l.endp r.endp (galQ Z _ o z ℓ g (cls _ _ p)) =
      galQ X d a x ℓ g (cls _ _ (l.pass p)) ⊗ₜ[ℚ_[ℓ]] galQ Y e b y ℓ g (cls _ _ (r.pass p)) := by
  obtain ⟨q, h⟩ := approx (ℓ := ℓ) (d := d + e) g p
  refine (h.map _).unique ?_
  simp only [joint_cls]
  exact (l.pass_weak (Nat.le_add_right d e) h).pair (r.pass_weak (Nat.le_add_left e d) h)

lemma aug_gal (d) (g) (p : RatArc X a x) :
    aug (galQ X d a x ℓ g (cls _ _ p)) = 1 := by
  obtain ⟨q, h⟩ := approx (ℓ := ℓ) (d := d) g p
  exact tendsto_nhds_unique (h aug) (by simp)

end BSD.P4.Polaris.Cart


/-! # Combining two parcels -/

namespace BSD.P4.Polaris.Cart

open Common TruncPath CategoryTheory
open scoped TensorProduct
open Coeff
open scoped Analytic _root_.Matrix Kronecker

variable {A B C : Coeff} (r : Parcel A) (s : Parcel B)

abbrev Space (R : Type) [CommRing R] := RatP r.X R r.d r.a r.b

abbrev Paths := RatArc r.X r.a r.b

/-- Bilinear combining rule. Integral and Galois- and filtration-compatible.
Here V is the desired end leakage. -/
structure Rule (C : Coeff) (V : Submodule ℂ (C.ι → ℂ)) where
  read (R : Type) [CommRing R] : Space r R →ₗ[R] Space s R →ₗ[R] (C.ι → R)
  cast (R : Type) [CommRing R] (u v i) :
    read R (cls _ _ u) (cls _ _ v) i = read ℤ (cls _ _ u) (cls _ _ v) i
  gal (ℓ : Nat.Primes) (g) (hg : g ∈ gaussSub) (u v) :
    read ℚ_[ℓ]
        (galQ r.X _ _ _ ℓ g (cls _ _ u))
        (galQ s.X _ _ _ ℓ g (cls _ _ v)) =
      C.actQ ℓ g *ᵥ read ℚ_[ℓ] (cls _ _ u) (cls _ _ v)
  leak (u) (hu : u ∈ r.F (cx r.X r.b)) (v) (hv : v ∈ s.F (cx s.X s.b)) :
    read ℂ u v ∈ V

namespace Rule

variable {r s}
variable {V : Submodule ℂ (C.ι → ℂ)} (w : Rule r s C V)

def value (u : Paths r) (v : Paths s) : C.ι → ℤ := w.read ℤ (cls _ _ u) (cls _ _ v)

variable {Z : Sch ℚ} {o z : Z.pts ℚ} (l : Stem o z r.a r.b) (m : Stem o z s.a s.b)

def combine (R : Type) [CommRing R] : RatP Z R (r.d + s.d) o z →ₗ[R] (C.ι → R) :=
  TensorProduct.lift (w.read R) ∘ₗ joint l.leg m.leg _ _ _ l.endp m.endp

lemma combine_cls (R : Type) [CommRing R] (u) :
    w.combine l m R (cls _ _ u) =
    w.read R (cls _ _ (l.pass u)) (cls _ _ (m.pass u)) := by
  rw [combine, LinearMap.comp_apply, joint_cls, TensorProduct.lift.tmul]
  rfl

def tag : Label (r.d + s.d) (cx Z o) (cx Z z) C.ι :=
  ⟨w.combine l m ℤ⟩

lemma tag_read (R : Type) [CommRing R] :
    (w.tag l m).read R = w.combine l m R := by
  ext u i
  rw [Label.read_cls]
  change ((w.combine l m ℤ _ i : ℤ) : R) = _
  rw [combine_cls, combine_cls]
  exact (w.cast ..).symm

lemma tag_gal [Z.IsAffineCurve] (ℓ : Nat.Primes) (g) (hg : g ∈ gaussSub) (u) :
    (w.tag l m).read ℚ_[ℓ] (galQ Z _ _ _ ℓ g u) = C.actQ ℓ g *ᵥ (w.tag l m).read ℚ_[ℓ] u := by
  rw [tag_read]
  induction u using P.inductionOn with
  | cls =>
    rw [combine_cls, combine, LinearMap.comp_apply, joint_gal, TensorProduct.lift.tmul]
    exact w.gal ℓ g hg _ _
  | _ => simp_all [Matrix.mulVec_add, Matrix.mulVec_smul]

lemma tag_into (u) (h : u ∈ flag l.leg m.leg r.F s.F (cx Z z)) :
    (w.tag l m).read ℂ u ∈ V := by
  rw [tag_read, combine, LinearMap.comp_apply]
  rw [flag_at _ _ _ _ l.endp m.endp, Submodule.mem_comap] at h
  refine ((tuft_le (D := V.comap (TensorProduct.lift (w.read ℂ)))).mpr ?_) h
  intro u hu v hv
  rw [Submodule.mem_comap, TensorProduct.lift.tmul]
  exact w.leak u hu v hv

lemma exists_parcel :
    ∃ t : Parcel C, t.value t.arc = w.value r.arc s.arc ∧ t.Into V ∧
      Set.range t.value = Set.range (fun q : Paths r × Paths s => w.value q.1 q.2) ∧
      t.a ≠ t.b ∧ t.d = r.d + s.d := by
  obtain ⟨Z, hZ, o, z, l, m, p, hl, hm, ne, hs⟩ := exists_joint r.arc s.arc
  let t : Parcel C := {
    X := Z
    d := r.d + s.d
    a := o
    b := z
    arc := p
    label := w.tag l m
    gal := w.tag_gal l m
    F := flag l.leg m.leg r.F s.F
    good := fine_flag l m (together_base _ _ _ _ hs) r.good s.good
  }
  have val (q) : t.value q = w.value (l.pass q) (m.pass q) := w.combine_cls ..
  refine ⟨t, by rw [← hl, ← hm]; exact val p, fun _ => w.tag_into l m _, ?_, ne, rfl⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨(l.pass q, m.pass q), (val q).symm⟩
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    have : ∃ q, l.pass q = u ∧ m.pass q = v :=
      together_arc _ _ hs l.endp m.endp p u v
    obtain ⟨q, rfl, rfl⟩ := this
    exact ⟨q, val q⟩

end Rule

/-! ## Add -/
section Add
variable (t : Parcel A) {V : Submodule ℂ (A.ι → ℂ)}

def sumRead (R : Type) [CommRing R] : Space r R →ₗ[R] Space t R →ₗ[R] (A.ι → R) := by
  refine LinearMap.mk₂ R (fun u v => aug v • r.label.read R u + aug u • t.label.read R v) ?_ ?_ ?_ ?_
  all_goals intros; ext; simp; ring

lemma sumRead_apply (R : Type) [CommRing R] (u v) :
    sumRead r t R u v = aug v • r.label.read R u + aug u • t.label.read R v := rfl

variable {r t}

def sumRule (hr : r.Into V) (ht : t.Into V) : Rule r t A V where
  read := sumRead r t
  cast R _ u v i := by simp [sumRead_apply, Label.read_cls]
  gal ℓ g hg u v := by
    simp only [sumRead_apply, aug_gal, aug_cls, one_smul, r.gal ℓ g hg, t.gal ℓ g hg,
      Matrix.mulVec_add]
  leak _ hu _ hv := add_mem (V.smul_mem _ (hr hu)) (V.smul_mem _ (ht hv))

lemma sumValue (hr : r.Into V) (ht : t.Into V) (u v) :
    (sumRule hr ht).value u v = r.value u + t.value v := by
  change sumRead r t ℤ (cls _ _ u) (cls _ _ v) = _
  simp [sumRead_apply, Parcel.value]

public lemma exists_add (hr : r.Into V) (ht : t.Into V) :
    ∃ w : Parcel A, w.value w.arc = r.value r.arc + t.value t.arc ∧ w.Into V ∧
      Set.range w.value = Set.range (fun q : RatArc r.X r.a r.b × RatArc t.X t.a t.b =>
        r.value q.1 + t.value q.2) ∧ w.a ≠ w.b ∧ w.d = r.d + t.d := by
  simpa only [sumValue] using (sumRule hr ht).exists_parcel

end Add

/-! ## Tensor -/

def pairRead (R : Type) [CommRing R] :
    Space r R →ₗ[R] Space s R →ₗ[R] ((A.tensor B).ι → R) := by
  refine LinearMap.mk₂ R (fun u v i => r.label.read R u i.1 * s.label.read R v i.2) ?_ ?_ ?_ ?_
  all_goals intros; ext; simp; ring

lemma pairRead_apply (R : Type) [CommRing R] (u v) :
    pairRead r s R u v = (fun i => r.label.read R u i.1 * s.label.read R v i.2) := rfl

lemma kron {R i j : Type} [CommRing R] [Fintype i] [Fintype j]
    (M : Matrix i i R) (N : Matrix j j R) (x y) :
    (fun k : i × j => (M *ᵥ x) k.1 * (N *ᵥ y) k.2) =
      (M ⊗ₖ N) *ᵥ (fun k => x k.1 * y k.2) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_mul_mul_comm ..

lemma tensor_actQ (ℓ g) :
    (A.tensor B).actQ ℓ g = A.actQ ℓ g ⊗ₖ B.actQ ℓ g := by
  ext
  simp [actQ_apply]

variable {s}

def pairRule (hs : s.Into ⊥) : Rule r s (A.tensor B) ⊥ where
  read := pairRead r s
  cast R _ u v i := by simp [pairRead_apply, Label.read_cls]
  gal ℓ g hg u v := by
    simp only [pairRead_apply, r.gal ℓ g hg, s.gal ℓ g hg, tensor_actQ]
    exact kron ..
  leak u hu v hv := by
    have h : s.label.read ℂ v = 0 := hs hv
    rw [pairRead_apply, h]
    simp
    rfl

lemma pairValue (hs : s.Into ⊥) (u v) :
    (pairRule r hs).value u v = fun i => r.value u i.1 * s.value v i.2 := by
  change pairRead r s ℤ _ _ = _
  simp [pairRead_apply, Parcel.value]

public lemma exists_tensor (hs : s.Into ⊥) :
    ∃ w : Parcel (A.tensor B), w.value w.arc = (fun i => r.value r.arc i.1 * s.value s.arc i.2) ∧
      w.Into ⊥ ∧ Set.range w.value =
        Set.range (fun q : RatArc r.X r.a r.b × RatArc s.X s.a s.b =>
          (fun i => r.value q.1 i.1 * s.value q.2 i.2)) ∧
      w.a ≠ w.b ∧ w.d = r.d + s.d := by
  simpa only [pairValue] using (pairRule r hs).exists_parcel

end BSD.P4.Polaris.Cart

end OAI.NumberTheory.BirchSwinnertonDyer
