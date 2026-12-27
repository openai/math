module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Side
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen

/-!
Pairing in valuation classes from a biextension.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Intersection

open AlgebraicGeometry

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {G H : GS K} [IsProper G.scheme.hom] [IsProper H.scheme.hom]

namespace Place

variable (v : Place K F)

abbrev incl : v.val →+* F := algebraMap _ _
lemma comm : v.incl.comp v.base = algebraMap K F := rfl

def points (G : GS K) [IsProper G.scheme.hom] : G.pt v.base ≃+ G.pts F :=
  AddEquiv.ofBijective (G.map v.incl v.comm) (G.map_bijective_valuation v.comm)

variable (P : Biext G H)

/-- Value of local generator relative to an F-frame. -/
def IsWeight (x : (P.obj (algebraMap K F)).E) (γ : v.Γˣ) : Prop :=
  ∃ (y : (P.obj v.base).E) (r : Fˣ),
    r • x = P.map v.incl v.comm y ∧ γ = principal K F r v

lemma weight_exists (x : (P.obj (algebraMap K F)).E) :
    ∃ γ, v.IsWeight P x γ := by
  let y := P.pick ((v.points G).symm ((P.obj _).fst x))
    ((v.points H).symm ((P.obj _).snd x))
  refine ⟨_, y, _, (P.obj _).ratio_smul ?_ ?_, rfl⟩
  · rw [P.fst_map, P.fst_pick]
    exact (v.points G).apply_symm_apply _
  · rw [P.snd_map, P.snd_pick]
    exact (v.points H).apply_symm_apply _

@[no_expose]
def weight (x : (P.obj (algebraMap K F)).E) : v.Γˣ :=
  (v.weight_exists P x).choose

lemma isWeight (x : (P.obj (algebraMap K F)).E) : v.IsWeight P x (v.weight P x) :=
  (v.weight_exists P x).choose_spec

omit [IsProper H.scheme.hom] [IsProper G.scheme.hom] in
lemma fst_local {x : (P.obj (algebraMap K F)).E} {y : (P.obj v.base).E} {r : Fˣ}
    (h : r • x = P.map v.incl v.comm y) :
    G.map v.incl v.comm ((P.obj _).fst y) = (P.obj _).fst x := by
  rw [← P.fst_map, ← h]
  simp

omit [IsProper H.scheme.hom] [IsProper G.scheme.hom] in
lemma snd_local {x : (P.obj (algebraMap K F)).E} {y : (P.obj v.base).E} {r : Fˣ}
    (h : r • x = P.map v.incl v.comm y) :
    H.map v.incl v.comm ((P.obj _).snd y) = (P.obj _).snd x :=
  v.fst_local P.flip h

lemma weight_eq {x : (P.obj (algebraMap K F)).E} {γ : v.Γˣ}
    (h : v.IsWeight P x γ) : v.weight P x = γ := by
  obtain ⟨y,r,h,e⟩ := h
  obtain ⟨z,s,g,d⟩ := v.isWeight P x
  let u := (P.obj _).ratio z y
  have hu : u • y = z :=
    (P.obj _).ratio_smul
      ((v.points G).injective ((v.fst_local P g).trans (v.fst_local P h).symm))
      ((v.points H).injective ((v.snd_local P g).trans (v.snd_local P h).symm))
  have he : s = Units.map v.incl.toMonoidHom u * r := by
    apply (P.obj _).smul_injective x
    dsimp only
    rw [g, mul_smul, h, ← P.map_smul, hu]
  rw [e,d,he,map_mul,Pi.mul_apply]
  have : principal K F (Units.map v.incl.toMonoidHom u) v = 1 :=
    Units.ext <| v.val.valuation_unit u
  rw [this,one_mul]

lemma weight_smul (x : (P.obj (algebraMap K F)).E) (a : Fˣ) :
    v.weight P (a • x) = v.weight P x * principal K F (a⁻¹) v := by
  obtain ⟨y,r,h,e⟩ := v.isWeight P x
  apply v.weight_eq
  exact ⟨y, r * a⁻¹, by rw [mul_smul,inv_smul_smul,h], by rw [e,map_mul,Pi.mul_apply]⟩

lemma weight_h {x y : (P.obj (algebraMap K F)).E}
    (h : (P.obj _).snd x = (P.obj _).snd y) :
    v.weight P ((P.obj _).h.add x y) = v.weight P x * v.weight P y := by
  obtain ⟨z,r,hx,e⟩ := v.isWeight P x
  obtain ⟨w,s,hy,d⟩ := v.isWeight P y
  apply v.weight_eq
  refine ⟨(P.obj _).h.add z w, r*s, ?_, by rw [e,d,map_mul,Pi.mul_apply]⟩
  have he : (P.obj _).snd z = (P.obj _).snd w :=
    (v.points H).injective (((v.snd_local P hx).trans h).trans (v.snd_local P hy).symm)
  rw [P.map_h _ _ he, ← hx, ← hy, (P.obj _).h_add_smul _ _ h]

lemma weight_flip (x : (P.obj (algebraMap K F)).E) :
    v.weight P.flip x = v.weight P x :=
  v.weight_eq _ (v.isWeight P x)

end Place

variable (P : Biext G H)

def pairClass (a : G.pts F) (b : H.pts F) : Cl K F :=
  toCl K F (fun v => v.weight P (P.pick a b))

lemma pairClass_eq (a : G.pts F) (b : H.pts F)
    (x : (P.obj (algebraMap K F)).E) (ha : (P.obj _).fst x = a)
    (hb : (P.obj _).snd x = b) :
    pairClass P a b = toCl K F (fun v => v.weight P x) := by
  let r := (P.obj _).ratio (P.pick a b) x
  have h : r • x = P.pick a b :=
    (P.obj _).ratio_smul (by rw [ha,P.fst_pick]) (by rw [hb,P.snd_pick])
  rw [pairClass, ← h, toCl_eq]
  exact ⟨r⁻¹,funext fun v => (v.weight_smul ..).trans (mul_comm ..)⟩

lemma pairClass_flip (a : G.pts F) (b : H.pts F) :
    pairClass P.flip b a = pairClass P a b :=
  (pairClass_eq P.flip b a (P.pick a b) (P.snd_pick ..) (P.fst_pick ..)).trans
    (congrArg (toCl K F) (funext fun v => v.weight_flip ..))

lemma pairClass_add (a a' : G.pts F) (b : H.pts F) :
    pairClass P (a+a') b = pairClass P a b * pairClass P a' b := by
  let x := P.pick a b
  let y := P.pick a' b
  have h : (P.obj _).snd x = (P.obj _).snd y := by simp [x,y]
  rw [pairClass_eq P _ _ ((P.obj _).h.add x y) (by simp [x,y]) (by simp [x,y])]
  rw [pairClass,pairClass,← map_mul]
  exact congrArg (toCl K F) (funext fun v => v.weight_h P h)

lemma pairClass_add' (a : G.pts F) (b b' : H.pts F) :
    pairClass P a (b+b') = pairClass P a b * pairClass P a b' := by
  rw [← pairClass_flip, pairClass_add, pairClass_flip, pairClass_flip]


end BSD.Common.Intersection

namespace BSD.Common.Intersection

open AlgebraicGeometry CategoryTheory

/-- Projective embedding via a biextension. -/
structure Embedding {K : Type} [Field K] (A : GS K) where
  P : Biext A A
  n : ℕ
  size : ℕ
  s : Fin size → ((P.diagonal (𝟙 _)) ^ n).Section
  presents : ∃ E, LineBundle.Presents s E

namespace Embedding

variable {K : Type} [Field K] {A : GS K} (e : Embedding A)
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable {f : K →+* R} {g : K →+* S}

abbrev line := e.P.diagonal (𝟙 _)

def frame (a : A.pt f) : (e.line.fiber a).Frame := Classical.ofNonempty

abbrev total (a : A.pt f) : (e.line ^ e.n).Total f :=
  ⟨a, (e.frame a).pow e.n⟩

def coord (a : A.pt f) (i : Fin e.size) : R :=
  (e.total a).coord (e.s i)

lemma exists_unit (a : A.pt f) : ∃ i, IsUnit (e.coord a i) := by
  by_contra! h
  have : Ideal.span (Set.range (e.coord a)) ≤ IsLocalRing.maximalIdeal R :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
  have eq : Ideal.span (Set.range (e.coord a)) = ⊤ :=
    LineBundle.Generated.coords e.presents.choose_spec.generated (e.total a)
  exact (Ideal.IsMaximal.ne_top (by infer_instance)) (top_unique (eq ▸ this))

abbrev trans {a : A.pt f} {b : A.pt g} (u : R →+* S) (hu : u.comp f = g)
    (h : A.map u hu a = b) : (e.line.fiber b).Frame :=
  (e.line.map u hu h).frame (e.frame a)

def scale {a : A.pt f} {b : A.pt g} (u : R →+* S) (hu : u.comp f = g)
    (h : A.map u hu a = b) : Sˣ :=
  (e.trans u hu h).ratio (e.frame b)

lemma coord_map {a : A.pt f} {b : A.pt g} (u : R →+* S) (hu : u.comp f = g)
    (h : A.map u hu a = b) (i : Fin e.size) :
    e.coord b i = ((e.scale u hu h ^ e.n : Sˣ) : S) * u (e.coord a i) := by
  let r := e.scale u hu h
  have hr : r • e.frame b = e.trans u hu h := LineMod.Frame.ratio_smul ..
  have he : ((e.line ^ e.n).map u hu h).frame (e.total a).frame =
      r ^ e.n • (e.total b).frame :=
    ((e.line.map u hu h).frame_pow _ _).trans
      ((congrArg (fun x => LineMod.Frame.pow x e.n) hr.symm).trans
        ((e.frame b).smul_pow _ _))
  have hc := ((e.line ^ e.n).map u hu h).coord (e.total a).frame ((e.s i).app a)
  rw [he, (e.s i).naturality, LineMod.Frame.coord_smul] at hc
  change u (e.coord a i) = _ * e.coord b i at hc
  rw [hc, ← mul_assoc, Units.mul_inv, one_mul]

def diagonal (a : A.pt f) : (e.P.obj f).E :=
  e.P.frame.symm ⟨(a,a), e.frame a⟩

lemma scale_diagonal {a : A.pt f} {b : A.pt g} (u : R →+* S) (hu : u.comp f = g)
    (h : A.map u hu a = b) :
    e.scale u hu h • e.diagonal b = e.P.map u hu (e.diagonal a) := by
  subst b
  apply e.P.frame.injective
  rw [e.P.frame_smul, e.P.frame_map]
  simp only [diagonal, Equiv.apply_symm_apply]
  exact congrArg (LineBundle.TotalRaw.mk _) (LineMod.Frame.ratio_smul ..)

variable {F : Type} [Field F] [Algebra K F]

def system (a : A.pts F) : LinSys K F where
  space := Submodule.span K (Set.range (e.coord a))
  fg := Submodule.fg_span (Set.finite_range _)
  ne := by
    obtain ⟨i,hi⟩ := e.exists_unit a
    intro h
    have : e.coord a i ∈ Submodule.span K (Set.range (e.coord a)) :=
      Submodule.subset_span (Set.mem_range_self i)
    rw [h] at this
    exact hi.ne_zero this

lemma coord_mem (a : A.pts F) (i : Fin e.size) :
    e.coord a i ∈ (e.system a).space :=
  Submodule.subset_span (Set.mem_range_self i)

variable [IsProper A.scheme.hom]

lemma values_system (a : A.pts F) :
    (e.system a).values = (fun v => v.weight e.P (e.diagonal a)) ^ e.n := by
  funext v
  rw [Pi.pow_apply]
  obtain ⟨b,h⟩ := (v.points A).surjective a
  let r := e.scale v.incl v.comm h
  let d := r ^ e.n
  have w : v.weight e.P (e.diagonal a) = principal K F r v :=
    v.weight_eq _ ⟨_,_, e.scale_diagonal _ _ h,rfl⟩
  rw [w, ← Pi.pow_apply, ← map_pow]
  apply Units.ext
  change _ = v.ord d
  apply LinSys.value_eq_of_span (f := e.coord a) _ rfl
  · obtain ⟨i,hi⟩ := e.exists_unit b
    use i
    rw [e.coord_map v.incl v.comm h, map_mul]
    have hi' : v.ord (v.incl (e.coord b i)) = 1 :=
      (v.val.valuation_eq_one_iff _).mp hi
    rw [hi',mul_one]
  · intro i
    rw [e.coord_map v.incl v.comm h,map_mul]
    exact (mul_le_mul_right (v.val.valuation_le_one _) _).trans_eq (mul_one _)

lemma cl_system (a : A.pts F) :
    LinSys.cl (e.system a) = pairClass e.P a a ^ e.n := by
  rw [pairClass_eq _ _ _ (e.diagonal a) (e.P.fst_frame_symm _) (e.P.snd_frame_symm _)]
  change toCl _ _ (e.system a).values = _
  rw [e.values_system,map_pow]

end Embedding
end BSD.Common.Intersection

end OAI.NumberTheory.BirchSwinnertonDyer
