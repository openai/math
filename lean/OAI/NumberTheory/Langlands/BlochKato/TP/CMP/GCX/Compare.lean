module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Pack
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Large.Joint
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Reel

/-! # Compact cohomology comparison for a Reel -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

section
variable {R X Y : Type} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

def flip : ℕ → (X →ₗ[R] X)
  | 0 => .id
  | i+1 => -flip i

lemma flip_succ (i : ℕ) (x : X) : flip (R := R) (i+1) x = -flip (R := R) i x := rfl

lemma flip_map (f : X →ₗ[R] Y) (i : ℕ) (x : X) :
    f (flip (R := R) i x) = flip (R := R) i (f x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [flip_succ, map_neg, ih, flip_succ]
end

namespace Kit

open GroupTheory.Langlands
open GC (GMod Cx)

variable {E : Point} {W : Nominal E.R}
    {S : Finset VPlace} (K : Kit W) (r : Reel W S)
variable (A B : GMod (GS S)) [Finite A] [DiscreteTopology A] [Finite B] [DiscreteTopology B]

abbrev space := r.geo (coat A)

def roll (i : ℕ) : K.F.obj ((wings A).X i) →ₗ[E.R] space r A :=
  flip i ∘ₗ r.shoot (coat A) i ∘ₗ K.pack A i

lemma roll_apply (i : ℕ) (x) :
    K.roll r A i x = flip (R := E.R) i (r.shoot (coat A) i (K.pack A i x)) := rfl

def ray : Ray K.F ((roomy S).loc A) (space r A) where
  run := K.roll r A
  homog i x := by rw [K.roll_apply, flip_map, r.p]
  d i x := by rw [K.roll_apply, flip_map, r.d, K.roll_apply, K.pack_d, flip_succ, neg_neg]
  kill i x := by rw [K.roll_apply, r.kills _ _ _ (K.pack_loc A i x), map_zero]

def fold : Fold K.F ((roomy S).compact A) ((GS.locs S).compact A) (space r A) :=
  (roomy S).fold (K.ray r A)

abbrev chain {A B : GMod (GS S)} [Finite A] [DiscreteTopology A] [Finite B] [DiscreteTopology B]
    (f : GMod.Hom A B) : DC.Hom (space r A) (space r B) := r.map _ (maps f)

lemma square (f : GMod.Hom A B) :
    Fold.Square (K.fold r A) (K.fold r B) ((roomy S).map f)
      (f.mapCompact (GS.locs S)) (chain r f) := by
  apply Large.square
  intro i x
  change K.roll r B i _ = (r.map _ (maps f)).f (K.roll r A i _)
  rw [K.roll_apply, K.roll_apply, flip_map, K.pack_map, r.natural K.exact]

abbrev alpha (i : ℕ) := (K.fold r A).alpha i

lemma inj_one [Nonempty (↥S)] : Injective (K.alpha r A 1) := by
  apply (K.ray r A).alpha_inj (K.fold r A) rfl ((roomy S).loc_inj A) (r.zero _)
  exact fun y h ↦ K.of_global A 0 y (r.faith _ _ h)

lemma surj_one [Nonempty (↥S)] {b : Album W} {N : Level} {p : ℕ}
    (h : r.Exhibits b N p) (triv : (coat A).TrivialOn N) : Surjective (K.alpha r A 1) := by
  apply (K.ray r A).alpha_surj (K.fold r A) rfl ((roomy S).loc_inj A)
  intro x
  obtain ⟨f,hf,e⟩ := h.recover _ triv x
  obtain ⟨y,rfl⟩ := K.pack_surj A 0 f
  rw [← K.pack_d] at hf
  exact ⟨y,K.of_global A 1 _ hf,e⟩

/-- The part coming from local cohomology. -/
def edge : K.F.obj ((GS.locs S).bd A 2).range →ₗ[E.R] (space r A).H 3 :=
  K.alpha r A 3 ∘ₗ K.F.map ((GS.locs S).bd A 2).range.subtype

lemma edge_hits (f : Packets W (coat A) 2) (hf : Packets.d f = 0) :
    (space r A).cls 3 (r.shoot _ _ f) ∈ LinearMap.range (K.edge r A) := by
  obtain ⟨x,rfl⟩ := K.pack_surj A 2 f
  obtain ⟨z,e⟩ := (roomy S).local_origin (K.ray r A) 2 x (K.pack_inj A _ (by
    rw [K.pack_d, hf, map_zero]))
  refine ⟨z,e.trans (congrArg ((space r A).cls 3) ?_)⟩
  change - -_ = _
  rw [neg_neg]
  rfl

end Kit
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
