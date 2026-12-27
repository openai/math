module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Back
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Coast

/-! # Subobject and reel -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


section
variable {G : Mesh} {X P Y : Cord G}

/-- Odd vectors lie in the mixed Tate kernel (and likewise in a preimage);
one gets all of an odd quotient this way. -/
theorem preimage_onto {k f} (hk : X.Hom P k) (hf : X.Hom Y f)
    (m : ∀ v, P v →ₗ[ℚ] P v →ₗ[ℚ] P v)
    {v} (e : G.E v v) (he : G.wave e = 1) (hs : Surjective (f v))
    (hi : Involutive (X.fly e)) (hy : ∀ y, Y.fly e y = -y)
    (y : Y v) : ∃ x, k v x ∈ P.core m v ∧ f v x = y := by
  let R := ((P.core m v).comap (k v)).map (f v)
  have h : R.baseChange ℂ = ⊤ := by
    unfold R
    rw [BC.bc_map,BC.bc_comap]
    refine top_unique (fun z _ => ?_)
    obtain ⟨x,hx⟩ := (BC.surjective_bc ℂ).mpr hs ((2 : ℂ)⁻¹ • z)
    refine ⟨x - X.fly e x, ?_, ?_⟩
    · rw [SetLike.mem_coe,Submodule.mem_comap]
      apply odd_core _ e he
      rw [← hk.comm,map_sub,hi x,map_sub,map_sub,neg_sub]
    · rw [map_sub, hf.comm, hy, hx, sub_neg_eq_add, ← add_smul]
      norm_num
  have ht : R = ⊤ := by
    apply BC.bc_injective ℂ
    simp [h]
  exact show y ∈ R from ht.symm ▸ Submodule.mem_top

end

open QP Adams
open scoped Common.Analytic

lemma cut_lie {X : Type} [TopologicalSpace X] {a : X} {d h : ℕ} (l : d ≤ h)
    (x : P ℚ h a a) (hx : x ∈ lie) : trunc l x ∈ lie := by
  rw [mem_lie] at hx ⊢
  have e : square ∘ₗ trunc l = trunc l ∘ₗ (square : P ℚ h a a →ₗ[ℚ] _) := by
    apply TruncPath.ext
    intro p
    simp only [LinearMap.comp_apply,trunc_cls,square_cls]
  change (square ∘ₗ trunc l) x = _
  rw [e,LinearMap.comp_apply,hx,map_smul]


variable {d : ℕ} {Y : QP Qbar} {v : meshAlg.V}

def Dark (Y : QP Qbar) : Prop :=
  ∀ v x, Y.rudder.fly (v := v) (.loop .parity) x = -x

namespace Strait
variable (A : Strait (2*d) Y)

abbrev short := A.X.path placeAlg d A.x A.x

def cut (v) : A.raw v →ₗ[ℚ] A.short v :=
  trunc (show d ≤ 2*d by omega) ∘ₗ euler

lemma hom_cut : A.raw.Hom A.short A.cut :=
  (A.X.path_trunc _ _ _ _ _).comp (A.X.path_euler ..)

def pour (v) : A.L v →ₗ[ℚ] A.short v :=
  dropThrough (A.onto v) (A.cut v)

lemma pour_p (x) : A.pour v (A.p v x) = A.cut v x := by
  apply drop_apply (A.onto v)
  intro y e
  have s := (A.tint v).to_length _ ((A.p_zero _).mp e)
  rw [show (2*d+1+1)/2 = d+1 by omega] at s
  exact (mem_length_succ (by omega) _).mp s

lemma hom_pour : A.L.Hom A.short A.pour :=
  A.hom.of_surjective A.onto (A.hom_cut.congr_apply fun _ x => (A.pour_p x).symm)

lemma pour_lie (x) : A.pour v x ∈ lie := by
  obtain ⟨x,rfl⟩ := A.onto v x
  rw [pour_p]
  exact cut_lie (by omega) _ (euler_lie x)

/-- Use the subobject inverse-imaged from the short Lie heart. -/
def N (v) : Submodule ℚ (A.L v) :=
  (A.X.lieHeart placeAlg d A.x v).comap (A.pour v)

lemma stable_N : A.L.Stable A.N :=
  (A.X.stable_lieHeart ..).comap A.hom_pour

lemma onto_N (odd : Dark Y) (v y) :
    ∃ x : A.wake.W 1 v, x.val ∈ A.N v ∧ A.wake.gr 1 v x = A.handle v y := by
  obtain ⟨x,m,rfl⟩ := preimage_onto A.hom_cut (bearing_hom A.π _ A.one)
    (fun _ => TruncPath.comp) (.loop .parity) rfl (A.bearing_onto v)
    (A.X.path_parity _ _ _ _) (odd v) y
  refine ⟨⟨A.p v x,by rw [A.wake.low]; trivial⟩, ⟨?_,A.pour_lie _⟩,(A.handle_p ..).symm⟩
  change A.pour v (A.p v x) ∈ _
  rwa [pour_p]

lemma bearing_pour (hd : 1 ≤ d) (x : A.wake.W 1 v) :
    A.handle v (QP.bearing A.π A.x hd v (A.pour v x.val)) = A.wake.gr 1 v x := by
  obtain ⟨x,m⟩ := x
  obtain ⟨x,rfl⟩ := A.onto v x
  rw [← A.handle_p x m, show (⟨_,m⟩ : A.wake.W 1 v).val = A.p v x from rfl,pour_p]
  unfold cut QP.bearing
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Sing.head_trunc _ A.one]
  exact congrArg _ (A.bearing_euler x)


lemma reaches (hd : 1 ≤ d) (dark : Dark Y) : Reaches A.π A.x hd := by
  intro v y
  obtain ⟨x,xN,g⟩ := A.onto_N dark v y
  exact ⟨⟨_,xN⟩, A.injective_handle v ((A.bearing_pour hd x).trans g)⟩

/-- From the extracted section to a reel. -/
lemma reel (hd : 1 ≤ d)
    {s} (hs : (board (2*d) Y).Reads Y.rudder (A.wake.F 1) s)
    (m : ∀ v p x, (s v p x).val ∈ A.N v)
    (r : ∀ v p x, A.wake.gr 1 v (s v p x) = A.handle v x) :
    Reel A.π A.x hd := by
  have lift := ((hs.post (A.wake.stable 1).subtype).post A.hom_pour).restrict
    (A.X.stable_lieHeart ..) m
  exact ⟨_,lift,fun v p x => A.injective_handle v ((A.bearing_pour hd (s v p x)).trans (r v p x))⟩

end Strait

lemma Coast.reel (dark : Dark Y) (D : Clarity Y.rudder)
    (C : Courier (board (2*d) Y) (2*d) Y.rudder)
    {I : Type} [Fintype I] (K : Coast (2*d) Y I) (ok : C.family K.profile)
    (hd : 1 ≤ d) : Reel K.main.π K.main.x hd := by
  obtain ⟨s,r,m,g⟩ := K.profile.extracted C D ok K.main.stable_N (K.main.onto_N dark)
  exact K.main.reel hd r m g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
