module
public import OAI.NumberTheory.BSD.AG.Rel.EvalKernel
import OAI.NumberTheory.BSD.AG.VB.Detect

/-!
# Relative sections via evaluations

Assembly from geometric presentation, cokernels and constant-rank kernels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


namespace Direct

open Function


def Cokernels (X : Shape) : Prop :=
  ∀ {V W : VB X.sp} {f : V ⟶ᵥ W}, f.Inj → ∃ (U : VB X.sp) (g : W ⟶ᵥ U), VB.SES f g

variable [Basic] [FibAPI]

section
variable [Good X] [Good Y]

namespace Prepared

/-- Construct relative evaluations in the constant vertical
dimension case. -/
theorem ok (p : Prepared Y X) (c : Cokernels (Y ×ₛ X)) (k' : Kernels Y)
    (V : VB (Y ×ₛ X).sp) (d : ℤ) (hd : ∀ y, (Module.finrank k (Vertical V y) : ℤ) = d) :
    OK V := by
  obtain ⟨W,f,hf,hW,-⟩ := p V
  obtain ⟨U,g,hes⟩ := c hf
  exact hW.kernel hes (p.uniform U) k' d hd

variable {L : Line (Y ×ₛ X).sp} {E : VB Y.sp}

theorem isSec (p : Prepared Y X) (c : Cokernels (Y ×ₛ X)) (k' : Kernels Y)
    (d : ℤ) (hd : ∀ y, (Module.finrank k (Γ (fiber L y)) : ℤ) = d) : IsSec L :=
  isSec_iff.mpr (p.ok c k' _ d fun y => by rw [(verticalEquivT L y).finrank_eq,hd y])

/-- Lift from components, using range detection at samples. -/
theorem lift (p : Prepared Y X) (h : IsSec L)
    (g : ∀ t : X.T, E ⟶ᵥ (atPt L t).vb)
    (hg : ∀ s v, (fun t => fib (g t) (Y.pt s) v ()) ∈ Γ (fiber L (Y.pt s))) :
    ∃ f, ∀ t, (secGet L t).comp f = g t := by
  classical
  obtain ⟨A,hA⟩ := uniform_vb_iff.mp (p.uniform L.vb)
  let i := VB.Hom.pi fun a : A => secGet L a
  let j := VB.Hom.pi fun a : A => g a
  have hi (y) : Injective (fib i y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply h.inj y
    rw [map_zero]
    exact hA y (h.mem y w) fun t ht =>
      (fib_secGet t y w ()).symm.trans (congrFun hw ⟨⟨t,ht⟩,()⟩)
  have hw (s v) :
      ∃ w, fib i (Y.pt s) w = fib j (Y.pt s) v ∧
        ∀ t, secRow L (Y.pt s) w t = fib (g t) (Y.pt s) v () := by
    have := hg s v
    rw [← h.range] at this
    obtain ⟨w,hw⟩ := this
    exact ⟨w,funext fun a => (fib_secGet _ _ w _).trans (congrFun hw a.1),congrFun hw⟩
  obtain ⟨f,hf⟩ := FibAPI.lift_tors (FibAPI.inj hi) j (by
    rintro s _ ⟨v,rfl⟩
    obtain ⟨w,e,-⟩ := hw s v
    exact ⟨w,e⟩)
  refine ⟨f,fun t => FibAPI.ext_tors fun s => LinearMap.ext fun v => ?_⟩
  obtain ⟨w,e,r⟩ := hw s v
  have : fib f (Y.pt s) v = w := hi _ (by rw [e, ←fib_comp_apply, hf])
  rw [fib_comp_apply,this]
  exact funext fun _ => (fib_secGet ..).trans (r t)

theorem lift' (p : Prepared Y X) (h : IsSec L)
    (g : ∀ x : X.K, E ⟶ᵥ (atPt' L x).vb)
    (hg : ∀ y v, (fun x => fib (g x) y v ()) ∈ Γ' (fiber L y)) :
    ∃ f, ∀ x, (secGet' L x).comp f = g x := by
  obtain ⟨f,hf⟩ := p.lift h (fun t => g (X.pt t)) (fun _ v => Γ.restrict (hg _ v))
  refine ⟨f, fun x => FibAPI.ext fun y => LinearMap.ext fun v => ?_⟩
  have e := Γ'_ext (h.mem' y (fib f y v)) (hg y v) (fun t => by
    rw [← hf t,fib_comp_apply,fib_secGet]
    rfl)
  rw [fib_comp_apply]
  exact funext fun _ => (fib_secGet' ..).trans (congrFun e x)

theorem liftMap (p : Prepared Y X) (h : IsSec L)
    (g : E.pull Map.fst.hom ⟶ᵥ L.vb) :
    ∃ f : E ⟶ᵥ sec L, (secMap L).comp (f.pull Map.fst.hom) = g := by
  obtain ⟨f,hf⟩ := p.lift' h (atX g) (fun y v => by
    change (fun x => fib (atX g x) y v ()) ∈ _
    simp only [fib_atX, ← verticalEquiv_spec g y v]
    exact (verticalEquiv L y _).property)
  refine ⟨f,FibAPI.ext ?_⟩
  rintro ⟨y,x⟩
  rw [← fib_atX g x y, ← hf]
  exact LinearMap.ext fun v => funext fun i => (fib_secGet' x y (fib f y v) i).symm

variable {Z : Shape} [Good Z]

omit [Good Y] in
/-- Base change: pull the evaluation itself; it remains valid. -/
theorem bc (p : Prepared Z X) (h : IsSec L) (φ : Map Z Y) :
    IsSec (L.pull (φ.prod .id).hom) ∧
    ∃ e : (sec L).pull φ.hom ≃ᵥ sec (L.pull (φ.prod .id).hom),
      ∀ z v, secRow' _ z (fib e.hom z v) = secRow' L (φ z) v := by
  let N := L.pull (φ.prod .id).hom
  let D : SecData N := ⟨(sec L).pull φ.hom, (secMap L).pull (φ.prod .id).hom⟩
  have eb (z : Z.K) : fiber N z = fiber L (φ z) :=
    congrArg (fun f : Map X Y => L.pull (f.pair .id).hom) (φ.comp_const z)
  have hn : IsSec N := ⟨D,fun z => by rw [eb]; exact h.valid (φ z)⟩
  obtain ⟨f,hf⟩ := p.liftMap hn D.map
  have e (z : Z.K) (v : Fib D.E) : secRow' N z (fib f z v) = secRow' L (φ z) v :=
    funext fun x => congrArg (fun g : D.E.pull Map.fst.hom ⟶ᵥ N.vb => fib g (z,x) v ()) hf
  have hb : f.Bij := by
    refine FibAPI.bij fun z =>
      ⟨fun _ _ r => h.inj' (φ z) (by rw [← e,← e,r]),fun w => ?_⟩
    have hm := hn.mem' z w
    rw [eb, ← h.range'] at hm
    obtain ⟨v,hv⟩ := hm
    exact ⟨v,hn.inj' z ((e z v).trans hv)⟩
  exact ⟨hn,hb.iso,e⟩

end Prepared
end

theorem relative_of_prepared
    (p : ∀ (Y X : Shape) [Good Y] [Good X], Prepared Y X)
    (c : ∀ (X : Shape) [Good X], Cokernels X)
    (k' : ∀ (X : Shape) [Good X], Kernels X) :
    Relative where
  isSec := (p _ _).isSec (c _) (k' _)
  finite L _ := uniform_vb_iff.mp ((p _ _).uniform L.vb)
  lift h := (p _ _).lift h
  lift' h := (p _ _).lift' h
  liftMap h := (p _ _).liftMap h
  bc h := (p _ _).bc h

end Direct
end OAI.NumberTheory.BSD.C11.AuxGeom
