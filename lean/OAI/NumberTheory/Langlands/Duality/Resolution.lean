module

public import OAI.NumberTheory.Langlands.Duality.DFun
public import OAI.NumberTheory.Langlands.FRep.Trivialized
public import OAI.NumberTheory.Langlands.FRep.SelmerMap
public import OAI.NumberTheory.Langlands.FRep.H0
public import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.Invariants

/-!
# The period connecting map

A fundamental exact principle. (0 → k → A → B), exact (no surjectivity implied
at B), equipped with an orbit-continuous projection onto the copy of (k).
The connecting map for (X) runs from the subspace of (D_B(X)) hit from
the whole tensor with (A), to (H^1(X)). Its image is exactly the condition
trivialized by (A). We calculate its rank and record a criterion for lifting.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Function Module DFun

variable {k G : Type} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
variable {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
variable {σ : Representation k G A} {τ : Representation k G B}

structure Resolution (a : A) (e : σ.IntertwiningMap τ) : Prop where
  fixed : ∀ g, σ g a = a
  exact : Exact (LinearMap.toSpanSingleton k A a) e.toLinearMap
  orbit : ∃ l : A →ₗ[k] k, l a = 1 ∧ ∀ y, Continuous (fun g => l (σ g y))

namespace Resolution

variable {a : A} {e : σ.IntertwiningMap τ} (H : Resolution a e)
variable (X : FRep k G)

variable (e) in
def target : Submodule k (X.periods τ) :=
  (right X e.toLinearMap).range.comap (X.periods τ).subtype

omit [TopologicalSpace k] [TopologicalSpace G] in
theorem target_top (h : Surjective e) : target e X = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  exact right_surj X e.toLinearMap h x.val

omit [TopologicalSpace k] [TopologicalSpace G] in
theorem target_ker {C : Type} [AddCommGroup C] [Module k C] {ν : Representation k G C}
    (f : τ.IntertwiningMap ν) (h : Exact e f) :
    target e X = (D X f).ker := by
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  exact (right_exact X e.toLinearMap f.toLinearMap h x.val).symm

include H

theorem unit_inj : Injective (unit X a) := by
  obtain ⟨l, h, _⟩ := H.orbit
  exact (retract_unit X h).injective

theorem zero_unit (x) : right X e.toLinearMap (unit X a x) = 0 :=
  (unit_exact X a _ H.exact _).mpr ⟨x, rfl⟩

variable [IsTopologicalRing k] {X}

omit H in
private theorem cont_ret (hX : X.IsContinuous)
    (l : A →ₗ[k] k) (h : ∀ y, Continuous (fun g => l (σ g y)))
    (z : PT k k X A) (q : X →ₗ[k] k) :
    Continuous (fun g => q (retract X l (X.diag σ g z))) := by
  induction z using PT.induction_on with
  | zero => simp [continuous_const]
  | add _ _ i j => simp only [map_add]; exact i.add j
  | tmul x b =>
    simp only [FRep.diag_tmul, retract_tmul, map_smul, smul_eq_mul]
    exact (h b).mul (hX x q)

variable (a e) in
def Witness (c : X.H1) (w : PT k k X B) : Prop :=
  ∃ (z : PT k k X A) (x : X.Z1), right X e.toLinearMap z = w ∧ X.mkH1 x = c ∧
    ∀ g, unit X a (x g) = X.diag σ g z - z

theorem exists_witness (hX : X.IsContinuous) (w : target e X) :
    ∃ c : X.H1, Witness a e c w.val.val := by
  obtain ⟨l, hl, ho⟩ := H.orbit
  obtain ⟨z, hz⟩ := (show ∃ z, right X e.toLinearMap z = w.val.val from w.prop)
  let x g := retract X l (X.diag σ g z - z)
  have he g : unit X a (x g) = X.diag σ g z - z := by
    have h0 : right X e.toLinearMap (X.diag σ g z - z) = 0 := by
      rw [map_sub, right_diag, hz, w.val.prop g, sub_self]
    obtain ⟨y, hy⟩ := (unit_exact X a _ H.exact _).mp h0
    dsimp only [x]
    rw [← hy, retract_unit X hl y]
  refine ⟨_, z, FRep.Z1.mk x ?_ ?_, hz, rfl, he⟩
  · intro g h
    apply H.unit_inj X
    rw [he, map_add, unit_diag X a H.fixed, he, he, map_mul, map_sub, End.mul_apply]
    abel
  · intro q
    simp only [x, map_sub]
    exact (cont_ret hX _ ho z q).sub continuous_const

theorem witness_unique {c d : X.H1} {w}
    (hc : Witness a e c w) (hd : Witness a e d w) : c = d := by
  obtain ⟨z, x, hz, rfl, hx⟩ := hc
  obtain ⟨v, y, hv, rfl, hy⟩ := hd
  obtain ⟨t, ht⟩ := (unit_exact X a _ H.exact (z-v)).mp (by rw [map_sub, hz, hv, sub_self])
  rw [FRep.mkH1_eq_mkH1]
  use t
  intro g
  apply H.unit_inj X
  rw [map_sub, hx, hy, map_sub, unit_diag X a H.fixed, ht, map_sub]
  abel

/-- Connecting homomorphism. -/
def delta (hX : X.IsContinuous) : target e X →ₗ[k] X.H1 where
  toFun w := (H.exists_witness hX w).choose
  map_add' u v := by
    apply H.witness_unique (H.exists_witness hX (u+v)).choose_spec
    obtain ⟨z, x, hz, h, hx⟩ := (H.exists_witness hX u).choose_spec
    obtain ⟨t, y, ht, i, hy⟩ := (H.exists_witness hX v).choose_spec
    refine ⟨z+t, x+y, by rw [map_add, hz, ht];rfl, by rw [map_add, h, i], ?_⟩
    intro g
    rw [FRep.Z1.add_apply, map_add, hx, hy, map_add]
    abel
  map_smul' r u := by
    apply H.witness_unique (H.exists_witness hX (r • u)).choose_spec
    obtain ⟨z, x, hz, h, hx⟩ := (H.exists_witness hX u).choose_spec
    refine ⟨r • z, r • x, by rw [map_smul, hz]; rfl, by rw [map_smul, h]; rfl, ?_⟩
    intro g
    rw [FRep.Z1.smul_apply, map_smul, hx, map_smul, smul_sub]

variable (hX : X.IsContinuous)

theorem delta_spec (w) : Witness a e (H.delta hX w) w.val.val :=
  (H.exists_witness hX w).choose_spec

theorem range_delta :
    (H.delta hX).range = X.trivialized σ a := by
  ext c
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨z, x, _, h, hx⟩ := H.delta_spec hX w
    exact ⟨x, ⟨z, hx⟩, h⟩
  · rintro ⟨x, ⟨z, h⟩, rfl⟩
    change ∀ g, unit X a (x g) = _ at h
    have hm : right X e.toLinearMap z ∈ X.periods τ := by
      intro g
      rw [← right_diag, ← sub_eq_zero, ← map_sub, ← h, H.zero_unit]
    exact ⟨⟨⟨_, hm⟩, z, rfl⟩, H.witness_unique (H.delta_spec ..) ⟨z, x, rfl, rfl, h⟩⟩

variable (e X) in
def mapD : X.periods σ →ₗ[k] target e X :=
  (D X e).codRestrict _ fun z => ⟨z.val, rfl⟩

theorem ker_delta :
    (H.delta hX).ker = (mapD e X).range := by
  ext w
  rw [LinearMap.mem_ker]
  constructor
  · intro hw
    obtain ⟨z, x, hz, h, hx⟩ := H.delta_spec hX w
    obtain ⟨t, ht⟩ := (FRep.mkH1_eq_zero x).mp (h.trans hw)
    have hm : z - unit X a t ∈ X.periods σ := by
      intro g
      have hs := hx g
      rw [ht, map_sub, unit_diag X a H.fixed] at hs
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mpr hs.symm
    refine ⟨⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact show right X e.toLinearMap (z - unit X a t) = _ by
      rw [map_sub, hz, H.zero_unit, sub_zero]
  · rintro ⟨z, rfl⟩
    exact H.witness_unique (H.delta_spec ..)
      ⟨z.val, 0, rfl, map_zero _, fun g => by rw [FRep.Z1.zero_apply, map_zero, z.prop g, sub_self]⟩

omit [IsTopologicalRing k] in
theorem ker_mapD_dim : finrank k (mapD e X).ker = X.h0 := by
  let f : X.ρ.invariants →ₗ[k] X.periods σ :=
    (unit X a).restrict fun x hx g => by rw [← unit_diag X a H.fixed, hx g]
  have hi : Injective f := fun _ _ h => Subtype.ext (H.unit_inj X (congrArg Subtype.val h))
  rw [FRep.h0, X.homDim_one, ← LinearMap.finrank_range_of_inj hi]
  suffices (mapD e X).ker = f.range by rw [this]
  ext z
  rw [LinearMap.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
  change right X e.toLinearMap z.val = 0 ↔ _
  rw [unit_exact X a _ H.exact]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, fun g => H.unit_inj X (by rw [unit_diag X a H.fixed, hx, z.prop g])⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

include hX in
theorem count [FiniteDimensional k (X.periods σ)] [FiniteDimensional k (X.periods τ)] :
    finrank k (X.trivialized σ a) + finrank k (X.periods σ) =
    finrank k (target e X) + X.h0 := by
  have ht := LinearMap.finrank_range_add_finrank_ker (K := k) (V := X.periods σ) (V₂ := target e X)
    (mapD e X)
  rw [← H.range_delta hX, ← ht,
    ← H.ker_delta hX, H.ker_mapD_dim, ← add_assoc,
    LinearMap.finrank_range_add_finrank_ker (K := k) (V := target e X) (V₂ := X.H1)
      (H.delta hX)]

include hX in
theorem lift {Y : FRep k G} (hY : Y.IsContinuous) (f : Y.Hom X)
    (he : Surjective e) (hd : Surjective (L τ f)) :
    X.trivialized σ a ≤ f.pushH1.range := by
  rw [← H.range_delta hX]
  rintro c ⟨w, rfl⟩
  obtain ⟨v, hv⟩ := hd w.val
  have hv' : v ∈ target e Y := by rw [target_top _ he]; trivial
  obtain ⟨z, x, hz, _, hx⟩ := H.delta_spec hY ⟨v, hv'⟩
  refine ⟨Y.mkH1 x, H.witness_unique ?_ (H.delta_spec hX w)⟩
  refine ⟨left A f z, f.pushZ1 x, ?_, rfl, ?_⟩
  · rw [← left_right, hz]
    exact congrArg Subtype.val hv
  · intro g
    rw [← left_diag, ← map_sub, ← hx]
    rfl

end Resolution
end OAI.NumberTheory.Langlands.Duality
