module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineTensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IHomDual
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHomTwist

/-!
# Dual of a vector bundle
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry Function Filter

namespace OAI.NumberTheory.Transcendence.ModSh
variable {X : Scheme.{0}} {M N P : X.Mod} {x : X} {ι : Type}

lemma FreeAt.fdual [Finite ι] (h : M.FreeAt x ι) (p : M.FP) :
    p.fdual.FreeAt x ι := by
  classical
  obtain ⟨U,hU,h⟩ := h
  obtain ⟨s,hs,hb⟩ := freeOn_iff_basis.mp h
  let f y := LinearMap.pi fun i => Module.Dual.eval (X.𝒪 y) (M y) (s i y)
  have hf : p.fdual.HomRegAt (ModSh.pi fun _ : ι => X.𝒪.self) x f :=
    mem_of_superset hU fun _ hy _ ha => regAt_pi_iff.mpr fun i =>
      p.regAt_ihom_iff.mp ha _ (hs i hy)
  have hf' : ∀ᶠ y in nhds x, Bijective (f y) := by
    apply mem_of_superset hU
    intro y hy
    obtain ⟨b,hb⟩ := hb y hy
    have he : ⇑b.dualBasis.equivFun = ⇑(f y) := funext fun l => funext fun i => by
      rw [b.dualBasis_equivFun, hb]
      rfl
    change Bijective (f y)
    exact he ▸ b.dualBasis.equivFun.bijective
  obtain ⟨g,hg,hi⟩ := hf.exists_inverse hf'
  have h0 : (X.𝒪.free ι).FreeAt x ι := ⟨_,univ_mem,RingSh.freeOn_free ..⟩
  exact (h0.of_bijective ((freePi X ι).toHom.homRegAt x)
    (.of_forall fun y => (freePi X ι y).bijective)).of_bijective hg
      (hi.mono fun _ h => ⟨h.2.injective, h.1.surjective⟩)

lemma VB.fdual (h : M.VB) : h.fp.fdual.VB := by
  intro x
  obtain ⟨ι,_,hx⟩ := h x
  exact (hx.fdual h.fp).vbAt

lemma VB.dual (h : M.VB) : M.dual.VB :=
  dual_eq h.fp ▸ h.fdual

lemma VBOfRank.fdual {r : ℕ} (h : M.VBOfRank r) : h.fp.fdual.VBOfRank r :=
  fun x => (h x).fdual h.fp

lemma VBOfRank.dual {r : ℕ} (h : M.VBOfRank r) : M.dual.VBOfRank r :=
  dual_eq h.fp ▸ h.fdual

def Equiv.dual (e : M.Equiv N) : M.dual.Equiv N.dual := by
  classical
  by_cases h : M.FP
  · rw [dual_eq h, dual_eq (h.of_equiv e)]
    exact h.ihomCongr _ e (.refl _)
  · rw [ModSh.dual, ModSh.dual, dite_eq_right h, dite_eq_right (fun k => h (k.of_equiv e.symm))]
    exact .refl _

def VB.bifdual (h : M.VB) : M.Equiv h.fdual.fp.fdual where
  stalk x :=
    letI := (h x).free
    letI := (h x).finite
    Module.evalEquiv (X.𝒪 x) (M x)
  good := (h.fdual.fp.curry (h.fp.eval _).flip).good

def VB.bidual (h : M.VB) : M.Equiv M.dual.dual := by
  rw [dual_eq h.fp, dual_eq h.fdual.fp]
  exact h.bifdual

lemma VB.ihom (h : M.VB) (k : N.VB) : (h.fp.ihom N).VB :=
  (h.dual.tensor k).of_equiv (h.dualTensorEquiv N)

lemma VBOfRank.ihom {r s : ℕ} (h : M.VBOfRank r) (k : N.VBOfRank s) :
    (h.fp.ihom N).VBOfRank (r*s) :=
  (h.dual.tensor k).of_equiv (h.vb.dualTensorEquiv N)

def FP.tensorIHom (h : M.FP) (k : N.FP) (P : X.Mod) :
    ((h.tensor k).ihom P).Equiv (h.ihom (k.ihom P)) where
  stalk _ := (TensorProduct.lift.equiv ..).symm
  good := Sheets.map_of_regAt fun _ _ hf => h.regAt_ihom_iff.mpr fun _ hs =>
    k.regAt_ihom_iff.mpr fun _ ht =>
      (h.tensor k).regAt_ihom_iff.mp hf _ (regAt_tmul hs ht)

def VB.tensorFdual (h : M.VB) (k : N.FP) :
    (h.fp.tensor k).fdual.Equiv (h.fp.fdual.tensor k.fdual) :=
  (h.fp.tensorIHom k _).trans (h.fdualTensorEquiv _).symm

def VB.tensorDual (h : M.VB) (k : N.FP) :
    (M.tensor N).dual.Equiv (M.dual.tensor N.dual) := by
  rw [dual_eq (h.fp.tensor k), dual_eq h.fp, dual_eq k]
  exact h.tensorFdual k

def FP.twistBothIHom (h : M.FP) (N : X.Mod) (L : X.Line) :
    (h.ihom N).Equiv ((h.twist L).ihom (N.twist L)) where
  stalk _ := LinearEquiv.refl _ _
  good := Sheets.map_of_regAt fun x f hf =>
    ((h.twist L).regOn_ihom (N := N.twist L) (U := {x}) (f := f)).mpr (homRegOn_twist_iff.mpr (h.regOn_ihom.mp
      (fun _ hy => by obtain rfl := Set.mem_singleton_iff.mp hy; exact hf)))
        (Set.mem_singleton x)

def FP.twistIHom (h : M.FP) (N : X.Mod) (L : X.Line) :
    ((h.twist L).ihom N).Equiv ((h.ihom N).twist L⁻¹) :=
  ((h.twist L).twistBothIHom N L⁻¹).trans <|
   (((h.twist L).twist L⁻¹).ihomCongr h
     ((M.twistTwist L L⁻¹).trans <| (M.twistCongr (inv_mul_cancel L)).trans M.twistOne)
     (.refl _)).trans (h.ihomTwist N L⁻¹)

abbrev FP.twistFdual (h : M.FP) (L : X.Line) :
    (h.twist L).fdual.Equiv (h.fdual.twist L⁻¹) :=
  h.twistIHom _ L

def FP.twistDual (h : M.FP) (L : X.Line) :
    (M.twist L).dual.Equiv (M.dual.twist L⁻¹) := by
  rw [dual_eq (h.twist L), dual_eq h]
  exact h.twistFdual L

def selfIHom (M : X.Mod) : (X.𝒪.vbOfRank_self.fp.ihom M).Equiv M where
  stalk _ := LinearMap.ringLmapEquivSelf _ _ _
  good := Sheets.map_of_regAt fun x _ hf =>
    X.𝒪.vbOfRank_self.fp.regAt_ihom_iff.mp hf _ (X.𝒪.regAt_one x)

def selfDual (X : Scheme.{0}) : X.𝒪.self.dual.Equiv X.𝒪.self := by
  rw [dual_eq X.𝒪.vbOfRank_self.fp]
  exact selfIHom _

def lineDual (L : X.Line) : L.toMod.dual.Equiv L⁻¹.toMod :=
  (twistSelf L).symm.dual.trans <| (X.𝒪.vbOfRank_self.fp.twistDual L).trans <|
    ((selfDual X).twist L⁻¹).trans (twistSelf L⁻¹)

variable {Q : ι → X.Mod}

def piIHom [Fintype ι] [DecidableEq ι] (h : ∀ i, (Q i).FP) (N : X.Mod) :
    ((FP.pi h).ihom N).Equiv (pi fun i => (h i).ihom N) where
  stalk x := (LinearMap.lsum (X.𝒪 x) (fun i => Q i x) _).symm
  good := (Hom.pi fun i => (h i).precomp (FP.pi h) N (single Q i)).good

def piDual [Finite ι] (h : ∀ i, (Q i).FP) :
    (pi Q).dual.Equiv (pi fun i => (Q i).dual) := by
  classical
  letI := Fintype.ofFinite ι
  rw [dual_eq (FP.pi h), funext (fun i => dual_eq (h i))]
  exact piIHom h _

def freeDual (X : Scheme.{0}) (ι : Type) [Finite ι] :
    (X.𝒪.free ι).dual.Equiv (X.𝒪.free ι) :=
  (freePi X ι).dual.trans <|
    (piDual fun _ : ι => X.𝒪.vbOfRank_self.fp).trans <|
      (Equiv.piCongrRight fun _ => selfDual X).trans (freePi X ι).symm

/-- See `ShortExact.precomp` for explicit maps with `fdual`. -/
lemma ShortExact.dual {u : M.Hom N} {v : N.Hom P} (s : ShortExact u v)
    (h : M.FP) (k : N.FP) (p : P.VB) :
    ∃ a : P.dual.Hom N.dual, ∃ b : N.dual.Hom M.dual, ShortExact a b := by
  rw [dual_eq h, dual_eq k, dual_eq p.fp]
  exact ⟨_, _, s.precomp h k p _⟩

end OAI.NumberTheory.Transcendence.ModSh
