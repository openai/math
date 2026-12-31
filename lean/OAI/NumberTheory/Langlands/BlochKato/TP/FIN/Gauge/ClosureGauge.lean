module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
Algebraic completion of a gauge by Cauchy sequences.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

namespace Gauge

open Function Filter

variable {R : Type} [Ring R] {p : ℕ}
  {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]
  (A : Gauge R p X)

def seqs : Submodule R (ℕ → X) where
  carrier := {u | A.Cauchy u}
  add_mem' {u v} hu hv k :=
    ((hu k).and (hv k)).mono fun n ⟨hu,hv⟩ => by
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact (A.ball k).add_mem hu hv
  zero_mem' := (A.to_const 0).cauchy
  smul_mem' r u hu k :=
    (hu k).mono fun n hu => by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
      exact (A.ball k).smul_mem _ hu

def seqBall (k : ℤ) : Submodule R A.seqs where
  carrier := {u | ∀ᶠ n in atTop, u.val n ∈ A.ball k}
  add_mem' hu hv := (Eventually.and hu hv).mono fun _ ⟨hx,hy⟩ => (A.ball k).add_mem hx hy
  zero_mem' := .of_forall fun _ => (A.ball k).zero_mem
  smul_mem' _ _ h := Eventually.mono h fun _ hx => (A.ball k).smul_mem _ hx

def seqZero : Submodule R A.seqs := ⨅ k : ℤ, A.seqBall k

abbrev Hat := A.seqs ⧸ A.seqZero

def pack : A.seqs →ₗ[R] A.Hat := A.seqZero.mkQ


lemma pack_surj : Surjective A.pack := A.seqZero.mkQ_surjective

lemma pack_zero {u} : A.pack u = 0 ↔ ∀ k, ∀ᶠ n in atTop, u.val n ∈ A.ball k := by
  rw [← LinearMap.mem_ker, pack, Submodule.ker_mkQ, seqZero, Submodule.mem_iInf]
  rfl

lemma gain_scale (i : ℤ) : A.Gain A i (A.scale i).toLinearMap := by
  intro x hx
  change A.scale i x ∈ A.ball i
  rwa [A.scale_mem_ball_iff, sub_self, ball_zero]

def seqScale (i : ℤ) (u : A.seqs) : A.seqs :=
  ⟨_, Cauchy.map u.property (A.gain_scale i).bound⟩

private lemma pack_scale_nat (k : ℕ) (u) :
    A.pack (A.seqScale k u) = p^k • A.pack u := by
  rw [← map_nsmul]
  congr 1
  ext n
  exact A.scale_nat k _

lemma hat_inv : Bijective (fun x : A.Hat => p • x) := by
  have key (u) (k : ℤ) : p • A.pack (A.seqScale k u) = A.pack (A.seqScale (k+1) u) := by
    rw [← map_nsmul]
    congr 1
    ext n
    change p • A.scale k _ = A.scale (k+1) _
    rw [add_comm, A.scale_add, A.scale_one]
  constructor
  · suffices ∀ z : A.Hat, p • z = 0 → z = 0 from
      fun x y h => sub_eq_zero.mp <| this _ (by exact (smul_sub p x y).trans (sub_eq_zero.mpr h))
    intro z hz
    obtain ⟨u,rfl⟩ := A.pack_surj z
    rw [← map_nsmul, pack_zero] at hz

    rw [pack_zero]
    intro k
    refine (hz (k+1)).mono fun n hn => ?_
    change p • u.val n ∈ _ at hn
    rwa [← A.scale_one, A.scale_mem_ball_iff, add_sub_cancel_right] at hn
  · intro x
    obtain ⟨u,rfl⟩ := A.pack_surj x
    refine ⟨A.pack (A.seqScale (-1) u), ?_⟩
    refine (key _ _).trans ?_
    rw [neg_add_cancel]
    simpa using A.pack_scale_nat 0 u

def hat : Gauge R p A.Hat where
  inv := A.hat_inv
  unit := (A.seqBall 0).map A.pack
  cover x := by
    obtain ⟨u,rfl⟩ := A.pack_surj x
    obtain ⟨n,h⟩ := eventually_atTop.mp (u.property 0)
    obtain ⟨k,hk⟩ := A.cover (u.val n)
    refine ⟨k, p^k • u, ?_, map_nsmul _ _ _⟩
    refine (eventually_ge_atTop n).mono fun m hm => ?_
    have hh := chain_ball h m hm
    rw [ball_zero] at hh ⊢
    have h2 := A.unit.toAddSubmonoid.nsmul_mem hh (p^k)
    rw [smul_sub] at h2
    simpa using A.unit.add_mem h2 hk

lemma pack_unit (u) : A.pack u ∈ A.hat.unit ↔ ∀ᶠ n in atTop, u.val n ∈ A.ball 0 := by
  constructor
  · rintro ⟨v,hv,he⟩
    rw [← sub_eq_zero, ← map_sub, pack_zero] at he
    refine ((he 0).and hv).mono fun n ⟨hn,hv⟩ => ?_
    simpa using (A.ball 0).sub_mem hv hn
  · exact fun hu => ⟨_, hu,rfl⟩

lemma pack_scale (i : ℤ) (u) : A.pack (A.seqScale i u) = A.hat.scale i (A.pack u) := by
  have pos (n : ℕ) (v) : A.pack (A.seqScale n v) = A.hat.scale n (A.pack v) := by
    rw [scale_nat]
    exact A.pack_scale_nat n v
  rcases i with n | n
  · exact pos _ _
  · change A.pack (A.seqScale (-↑(n+1)) _) = A.hat.scale (-↑(n+1)) _
    apply (A.hat.scale (↑(n+1))).injective
    rw [scale_right, ← pos]
    congr 1
    ext
    exact A.scale_right _ _

lemma pack_ball (u k) : A.pack u ∈ A.hat.ball k ↔ ∀ᶠ n in atTop, u.val n ∈ A.ball k := by
  rw [mem_ball, ← pack_scale, pack_unit, ball_zero]
  rfl

def seqConst : X →ₗ[R] A.seqs where
  toFun x := ⟨fun _ => x,(A.to_const x).cauchy⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inc : X →ₗ[R] A.Hat := A.pack ∘ₗ A.seqConst

lemma iso_inc : A.IsoBall A.hat A.inc := by
  intro x
  change A.pack (A.seqConst x) ∈ _ ↔ _
  rw [pack_unit, ball_zero]
  change (∀ᶠ _ : ℕ in atTop, x ∈ A.unit) ↔ _
  exact eventually_const


lemma to_pack (u) : A.hat.To (A.inc ∘ u.val) (A.pack u) := by
  intro k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (u.property k)
  refine (eventually_ge_atTop N).mono fun n hn => ?_
  change A.pack _ - _ ∈ _
  rw [← map_sub, pack_ball]
  refine (eventually_ge_atTop n).mono fun m hm => ?_
  change u.val n - u.val m ∈ _
  simpa using (A.ball k).sub_mem (chain_ball hN _ hn) (chain_ball hN _ (hn.trans hm))

lemma approx (y : A.Hat) (k) : ∃ x, y - A.inc x ∈ A.hat.ball k := by
  obtain ⟨u,rfl⟩ := A.pack_surj y
  obtain ⟨n,h⟩ := (A.to_pack u k).exists
  exact ⟨u.val n, by simpa using (A.hat.ball k).neg_mem h⟩

lemma hat_sep : A.hat.Sep := by
  intro x hx
  obtain ⟨u,rfl⟩ := A.pack_surj x
  rw [pack_zero]
  exact fun k => (A.pack_ball u k).mp (hx k)

lemma hat_complete : A.hat.Complete := by
  intro u hu
  choose x hx using fun n => A.approx (u n) n
  have ho (k : ℤ) : ∀ᶠ n in atTop, (u n - A.inc (x n) ∈ A.hat.ball k) ∧
      (u (n+1) - A.inc (x (n+1)) ∈ A.hat.ball k) := by

    refine (eventually_ge_atTop k.toNat).mono fun n hn => ?_
    exact ⟨A.hat.ball_mono (by omega) (hx n), A.hat.ball_mono (by omega) (hx (n+1))⟩
  have cx : A.Cauchy x := by
    intro k
    refine ((hu k).and (ho k)).mono fun n ⟨h,h0,h1⟩ => ?_
    rw [← A.iso_inc.ball, map_sub]
    have h2 := (A.hat.ball k).sub_mem h1 h0
    rw [sub_sub_sub_comm] at h2
    simpa using (A.hat.ball k).sub_mem h h2
  let w : A.seqs := ⟨x,cx⟩
  refine ⟨A.pack w, fun k => ?_⟩
  refine ((ho k).and (A.to_pack w k)).mono fun n ⟨⟨h0,_⟩,h⟩ => ?_
  change A.inc (x n) - _ ∈ _ at h
  simpa using (A.hat.ball k).add_mem h0 h


variable {A} {B : Gauge R p Y} {f : X →ₗ[R] Y}

lemma exists_lift (cb : B.Complete) (sb : B.Sep) (hf : A.Bound B f) :
    ∃ g : A.Hat →ₗ[R] Y, A.hat.Bound B g ∧ ∀ x, g (A.inc x) = f x := by
  choose F hF using fun u : A.seqs => cb _ (Cauchy.map u.property hf)
  let Fₗ : A.seqs →ₗ[R] Y :=
    { toFun := F
      map_add' := by
        intro u v
        refine (hF (u+v)).unique ?_ sb
        simpa [Function.comp_def] using (hF u).add (hF v)
      map_smul' := by
        intro r u
        refine (hF (r • u)).unique (fun k => ?_) sb
        refine (hF u k).mono fun n h => ?_
        change f (r • u.val n) - r • F u ∈ _
        rw [map_smul, ← smul_sub]
        exact (B.ball k).smul_mem _ h }
  obtain ⟨k,hf⟩ := hf
  have bound (u) (i) (h : A.pack u ∈ A.hat.ball i) : F u ∈ B.ball (k+i) :=
    ((hF u).ball_iff _).mp <| ((A.pack_ball _ _).mp h).mono fun _ h => hf.ball h

  have le : A.seqZero ≤ LinearMap.ker Fₗ := by
    intro u hu
    have hz : A.pack u = 0 := by rwa [← LinearMap.mem_ker, pack, Submodule.ker_mkQ]
    change F u = 0
    refine sb _ fun j => ?_
    rw [show j = k + (j-k) by omega]
    apply bound
    rw [hz]; exact Submodule.zero_mem _
  refine ⟨A.seqZero.liftQ Fₗ le, ⟨k, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := A.pack_surj x
    change F u ∈ B.ball k
    rw [← ball_zero] at hx
    simpa using bound u _ hx
  · intro x
    exact (hF (A.seqConst x)).unique (B.to_const (f x)) sb

/-- Extension along completion. Totalized to zero if necessary. -/
def extend (A : Gauge R p X) (B : Gauge R p Y) (f : X →ₗ[R] Y) : A.Hat →ₗ[R] Y := by
  classical
  exact if h : B.Complete ∧ B.Sep ∧ A.Bound B f then (exists_lift h.1 h.2.1 h.2.2).choose else 0

lemma extend_spec (cb : B.Complete) (sb : B.Sep) (hf : A.Bound B f) :
    A.hat.Bound B (A.extend B f) ∧ ∀ x, A.extend B f (A.inc x) = f x := by
  rw [extend, dite_eq_left (show B.Complete ∧ B.Sep ∧ A.Bound B f from ⟨cb,sb,hf⟩)]
  exact (exists_lift cb sb hf).choose_spec


variable {F G : A.Hat →ₗ[R] Y}

lemma hat_ext (sb : B.Sep) (hF : A.hat.Bound B F) (hG : A.hat.Bound B G)
    (h : ∀ x, F (A.inc x) = G (A.inc x)) (x) : F x = G x := by
  obtain ⟨u,rfl⟩ := A.pack_surj x
  apply To.unique ((A.to_pack u).map hF) _ sb
  simpa [Function.comp_def,h] using (A.to_pack u).map hG

lemma gain_hat (hF : A.hat.Bound B F) {k} (h : A.Gain B k (F ∘ₗ A.inc)) :
    A.hat.Gain B k F := by
  intro x hx
  obtain ⟨u,rfl⟩ := A.pack_surj x
  rw [← ((A.to_pack u).map hF).ball_iff]
  rw [pack_unit, ball_zero] at hx
  exact hx.mono fun _ hx => h hx

/-- Map on completions induced by a bounded map. -/
def map (A : Gauge R p X) (B : Gauge R p Y) (f : X →ₗ[R] Y) : A.Hat →ₗ[R] B.Hat :=
  A.extend B.hat (B.inc ∘ₗ f)

lemma Bound.map (h : A.Bound B f) : A.hat.Bound B.hat (A.map B f) :=
  (extend_spec B.hat_complete B.hat_sep (B.iso_inc.gain.bound.comp h)).1

lemma map_inc (h : A.Bound B f) (x) : A.map B f (A.inc x) = B.inc (f x) :=
  (extend_spec B.hat_complete B.hat_sep (B.iso_inc.gain.bound.comp h)).2 _


lemma Gain.map {k} (h : A.Gain B k f) : A.hat.Gain B.hat k (A.map B f) := by
  apply gain_hat h.bound.map
  intro x hx
  rw [LinearMap.comp_apply, map_inc h.bound, B.iso_inc.ball]
  exact h hx

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
