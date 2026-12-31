module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Primitive sections and trivializing bases for roots of unity -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

open CategoryTheory Site

variable {X Y : Spc} {n m : ℕ} [NeZero n] [NeZero m]

@[ext]
structure Basis (X : Spc) (n : ℕ) [NeZero n] where
  pt (p : etale.Pt X) : Fiber n p
  mem : (Mu X n).Global pt
  primitive (p : etale.Pt X) : IsPrimitiveRoot (read n p (pt p)).toMul.val n

namespace Basis

variable (b : Basis X n)

def pull (f : Y ⟶ X) : Basis Y n where
  pt q := b.pt (q.map f)
  mem := (Mu X n).mem_pull b.mem f
  primitive q := b.primitive (q.map f)

include b

lemma inv : InvertibleOn X n := fun p => (b.primitive p).neZero'.out

variable (p : etale.Pt X)

def scale : ZMod n →+ Fiber n p :=
  ZMod.lift n ⟨zmultiplesHom _ (b.pt p), by rw [zmultiplesHom_apply,natCast_zsmul]; exact killed p _⟩

lemma scale_intCast (i : ℤ) : b.scale p i = i • b.pt p :=
  (ZMod.lift_coe _ _ _).trans (zmultiplesHom_apply _ _ _)

lemma scale_natCast (i : ℕ) : b.scale p i = i • b.pt p := by
  simpa using b.scale_intCast p i

lemma scale_one : b.scale p 1 = b.pt p := by
  simpa using b.scale_natCast p 1

lemma scale_val (i : ZMod n) : b.scale p i = i.val • b.pt p := by
  rw [← scale_natCast,ZMod.natCast_zmod_val]

lemma scale_bijective : Function.Bijective (b.scale p) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun i h => ?_), fun x => ?_⟩
  · rw [scale_val] at h
    have : i.val • read n p (b.pt p) = 0 := by rw [← map_nsmul,h,map_zero]
    rw [← ZMod.natCast_zmod_val i, CharP.cast_eq_zero_iff _ n]
    exact ((b.primitive p).pow_eq_one_iff_dvd _).mp (congrArg (fun z => z.toMul.val) this)
  · obtain ⟨i,_,e⟩ := (b.primitive p).eq_pow_of_pow_eq_one
      (ξ := (read n p x).toMul.val) (congrArg (fun z => z.toMul.val) (torsion n p x))
    refine ⟨i,read_injective n p ?_⟩
    rw [scale_natCast,map_nsmul]
    change _ = (read n p x).toMul
    exact Units.ext e

def coord : Fiber n p →+ ZMod n :=
  (AddEquiv.ofBijective (b.scale p) (b.scale_bijective p)).symm.toAddMonoidHom

lemma coord_scale (i) : b.coord p (b.scale p i) = i :=
  AddEquiv.symm_apply_apply _ _

lemma scale_coord (x) : b.scale p (b.coord p x) = x :=
  (AddEquiv.ofBijective (b.scale p) (b.scale_bijective p)).apply_symm_apply x

lemma coord_pt : b.coord p (b.pt p) = 1 := by rw [← b.scale_one p,coord_scale]

lemma mem_scale (i) : (Mu X n).Global (fun p => b.scale p i) := by
  simp only [scale_val]
  exact ((Mu X n).sec (𝟙 X)).nsmul_mem b.mem _

lemma change (c : Basis X n) (x) :
    b.coord p x = b.coord p (c.pt p) * c.coord p x := by
  conv_lhs =>
    rw [← c.scale_coord p x, c.scale_val, map_nsmul]
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

lemma scale_pull (f : Y ⟶ X) (q : etale.Pt Y) :
    (b.pull f).scale q = b.scale (q.map f) := rfl

lemma coord_pull (f : Y ⟶ X) (q : etale.Pt Y) :
    (b.pull f).coord q = b.coord (q.map f) := rfl

def down (h : m ∣ n) : Basis X m where
  pt p := (Mu.down X h).pt p (b.pt p)
  mem := (Mu.down X h).mem b.mem
  primitive p := by
    rw [read_down]
    exact (b.primitive p).pow (NeZero.pos n) (Nat.div_mul_cancel h).symm

lemma down_pull (h : m ∣ n) (f : Y ⟶ X) :
    (b.pull f).down h = (b.down h).pull f := rfl

lemma down_scale (h : m ∣ n) (i) :
    (Mu.down X h).pt p (b.scale p i) =
      (b.down h).scale p (ZMod.castHom h (ZMod m) i) := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
  rw [scale_intCast,map_zsmul,map_intCast,scale_intCast]
  rfl

lemma coord_down (h : m ∣ n) (x) :
    (b.down h).coord p ((Mu.down X h).pt p x) = ZMod.castHom h (ZMod m) (b.coord p x) := by
  obtain ⟨i,rfl⟩ := (b.scale_bijective p).2 x
  rw [down_scale,coord_scale,coord_scale]

omit b

variable {R S : Type} [CommRing R] [CommRing S]

/-- From a root in a ring, primitive at every geometric point. -/
def ofUnit (r : Rˣ) (h : r^n = 1)
    (hr : ∀ (K : GeoFld) (φ : R →+* K), IsPrimitiveRoot (φ r) n) :
    Basis (spec R) n := by
  let s := Gm.ofBase (𝟙 (spec R)) (.ofMul r)
  have hs : n • s = 0 := by
    unfold s
    rw [← map_nsmul]
    exact (congrArg _ (show n • Additive.ofMul r = 0 from h)).trans (map_zero _)
  have hn : InvertibleOn (spec R) n :=
    fun p => (hr p.probe (ringOfSpec p.x)).neZero'.out
  exact ⟨sectionOf s hs,Mem.sectionOf hn hs hs,fun p => hr p.probe (ringOfSpec p.x)⟩

lemma ext_geo (b c : Basis X n)
    (h : ∀ p, (read n p (b.pt p)).toMul.val = (read n p (c.pt p)).toMul.val) :
    b = c :=
  Basis.ext (funext fun p => read_injective n p (show (read n p _).toMul = (read n p _).toMul
    from Units.ext (h p)))

variable {K L : Type} [Field K] [Field L]

def ofRoot (ζ : K) (h : IsPrimitiveRoot ζ n) : Basis (spec K) n :=
  ofUnit (h.isUnit (NeZero.ne _)).unit (Units.ext h.pow_eq_one)
    (fun _ φ => h.map_of_injective φ.injective)

lemma read_ofRoot (ζ : K) (h : IsPrimitiveRoot ζ n) (p : etale.Pt (spec K)) :
    (read n p ((ofRoot ζ h).pt p)).toMul.val = ringOfSpec p.x ζ := rfl

lemma pull_ofRoot (ζ : K) (h : IsPrimitiveRoot ζ n) (φ : K →+* L) :
    (ofRoot ζ h).pull (sp φ) = ofRoot (φ ζ) (h.map_of_injective φ.injective) := by
  apply ext_geo
  intro p
  change ringOfSpec (p.x ≫ sp φ) ζ = ringOfSpec p.x (φ ζ)
  rw [ringOfSpec_comp,ringOfSpec_sp]
  rfl

lemma down_ofRoot (ζ : K) (h : IsPrimitiveRoot ζ n) (hd : m ∣ n) :
    (ofRoot ζ h).down hd = ofRoot (ζ ^ (n/m))
      (h.pow (NeZero.pos n) (Nat.div_mul_cancel hd).symm) := by
  apply ext_geo
  intro p
  change ringOfSpec p.x ζ ^ (n/m) = ringOfSpec p.x (ζ ^ (n/m))
  rw [map_pow]

end Basis

lemma primitive_exists (n : ℕ) {K : Type} [Field K] [IsAlgClosed K] (hn : (n : K) ≠ 0) :
    ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have : NeZero (n : K) := ⟨hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K n

open Gm Gm.Func in
lemma near_basis (p : etale.Pt X) (hn : (n : p.F) ≠ 0) :
    p.Near (fun {V} _ => Nonempty (Basis V n)) := by
  rcases p with ⟨K,x⟩
  obtain ⟨ζ,h⟩ := primitive_exists n hn
  obtain ⟨U,f,t,s,hf,hu,rfl,hs,e⟩ :=
    rootChart x 1 hn ζ (h.ne_zero (NeZero.ne n)) (by rw [h.pow_eq_one,map_one])
  have hs' : n • s = 0 := by
    change (n • s).toMul = 1
    exact Units.ext (hs.trans (map_one _))
  let q : etale.Pt U := ⟨K,t⟩
  let D := ∏ i ∈ Finset.Ioo 0 n, (s.toMul.val ^ i - 1)
  have hD : Func.geo q D ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun i hi => ?_)
    rw [map_sub,map_pow,map_one,show Func.geo q _ = _ from e]
    exact sub_ne_zero.mpr (((IsPrimitiveRoot.iff (NeZero.pos n)).mp h).2 i
      (Finset.mem_Ioo.mp hi).1 (Finset.mem_Ioo.mp hi).2)
  obtain ⟨V,g,hg,u,v,hv⟩ := near_unit q D hD
  have ht : n • res g s = 0 := by rw [← map_nsmul,hs',map_zero]
  refine ⟨_, g ≫ f, etale.comp hg hf,
    ⟨⟨sectionOf _ ht,Mem.sectionOf (hu.pull g) ht _,?_⟩⟩, v,congrArg (·.map f) hv⟩
  intro a
  change IsPrimitiveRoot (Func.geo (a.map g) s.toMul.val) n
  refine (IsPrimitiveRoot.iff (NeZero.pos n)).mpr ⟨?_,fun i hi hin => ?_⟩
  · rw [← map_pow,hs,map_one,map_one]
  · have : Func.geo (a.map g) D ≠ 0 := (u.map (Func.geo a)).ne_zero
    rw [map_prod] at this
    have := Finset.prod_ne_zero_iff.mp this i (Finset.mem_Ioo.mpr ⟨hi,hin⟩)
    rwa [map_sub,map_pow,map_one,sub_ne_zero] at this

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
