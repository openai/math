module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensor

/-! # Restriction of scalars on filtered complexes -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

variable {K L : Type} [Field K] [Field L]

namespace FinFil

variable (σ : K →+* L) {X : Type*} [AddCommGroup X] [Module L X]

def res (F : FinFil L X) : letI := Module.compHom X σ; FinFil K X :=
  letI := Module.compHom X σ
  { F p :=
      { toAddSubmonoid := (F.F p).toAddSubmonoid
        smul_mem' r _ hx := (F.F p).smul_mem (σ r) hx }
    zero := top_unique fun _ _ => F.all _
    anti _ _ h := fun _ hx => F.anti h hx
    bounded := F.bounded.imp fun _ hp => bot_unique fun _ hx =>
      (Submodule.mem_bot _).mpr
        ((Submodule.mem_bot _).mp (hp.le hx)) }

end FinFil

namespace GMod

def res (σ : K →+* L) (A : GMod L) : GMod K where
  V := A.V
  module i := Module.compHom (A i) σ

variable {σ : K →+* L}

lemma res_smul (A : GMod L) (i : ℕ) (r : K) (x : (A.res σ) i) :
    r • x = σ r • (show A i from x) := rfl

end GMod

namespace FCx

variable (σ : K →+* L) {A B C : FCx L}

def res (σ : K →+* L) (A : FCx L) : FCx K where
  X := A.X.res σ
  flag i := (A.flag i).res σ
  d i := { (A.d i).toAddMonoidHom with map_smul' r x := LinearMap.map_smul (A.d i) (σ r) x }
  d_d := A.d_d
  d_flag i := fun _ _ hx => A.d_flag i hx

def Hom.res (σ : K →+* L) (f : A.Hom B) : (A.res σ).Hom (B.res σ) where
  f i := { (f.f i).toAddMonoidHom with map_smul' r x := LinearMap.map_smul (f.f i) (σ r) x }
  flag i := fun _ _ hx => f.flag i hx
  comm := f.comm

def Pair.res (σ : K →+* L) (p : A.Pair B C) : (A.res σ).Pair (B.res σ) (C.res σ) where
  pair := fun {_ _ _} e => LinearMap.mk₂ K (fun x y => p.pair e x y)
    (fun x x' y => DFunLike.congr_fun (map_add (p.pair e) x x') y)
    (fun r x y => DFunLike.congr_fun (LinearMap.map_smul (p.pair e) (σ r) x) y)
    (fun x y y' => map_add (p.pair e x) y y')
    (fun r x y => LinearMap.map_smul (p.pair e x) (σ r) y)
  d_pair := p.d_pair
  flag := p.flag

lemma Hom.Good.res {f : A.Hom B} (k : f.Good) : (f.res σ).Good :=
  k

lemma res_id (A : FCx K) : A.res (.id K) = A := rfl

end FCx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
