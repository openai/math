module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Dust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Veil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RapidCut

/-!
# Completing the probe by the incidence differential
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open RList

section

variable {X Y Z U V : RList}

lemma assoc_L (f : RM W (Z*V) U) (g : RM W Y Z) (h : RM W X Y) :
    f * g.L V * h.L V = f * (g*h).L V := by
  rw [RM.mul_assoc,RM.mul_L]

lemma assoc_LUnit (f : RM W (Z*V) U) (g : RM W Y Z) (h : RM W 1 Y) :
    f * g.L V * h.LUnit V = f * (g*h).LUnit V := by
  rw [RM.mul_assoc,RM.mul_LUnit]

lemma through_L {g : RM W X Y} {h : RM W Z V} (hc : g.Comm h) (f : RM W (Y*V) U) :
    f * g.L V * h.R X = f * h.R Y * g.L Z := by
  rw [RM.mul_assoc,hc.exchange,RM.mul_assoc]

end

namespace Portico

variable {I : Type} [Finite I] {Z : RList} {L : I → RList}

section
variable (W L)

def inj (i : I) : RM W (L i) (sigma L) :=
  RM.push W (fun x => ⟨i,x⟩) (.of_eq fun _ => rfl)

def proj (i : I) : RM W (sigma L) (L i) :=
  (inj W L i).t

lemma inj_bits (i : I) : (inj W L i).Bits :=
  RM.push_bits _ _ _

lemma proj_bits (i : I) : (proj W L i).Bits :=
  (inj_bits W L i).t

lemma proj_inj (i : I) : proj W L i * inj W L i = 1 :=
  RM.push_left_inv _ _ _ (sigma_mk_injective (β := fun i => (L i).ι) (i := i))

end

lemma proj_apply (f : RM W Z (sigma L)) (i x y) :
    (proj W L i * f) x y = f ⟨i,x⟩ y :=
  RM.t_push_mul_apply ..

lemma mul_inj_apply (f : RM W (sigma L) Z) (i x y) :
    (f * inj W L i) x y = f x ⟨i,y⟩ :=
  RM.mul_push_apply ..

lemma proj_inj_ne (W : C) (L : I → RList) {i j : I} (h : i ≠ j) :
    proj W L i * inj W L j = 0 := by
  classical
  apply RM.ext
  intro x y
  rw [proj_apply,inj,RM.push_apply,_root_.ite_eq_right (fun e => h (congrArg Sigma.fst e)),RM.zero_apply]

lemma proj_same (i : I) (f : RM W Z (L i)) :
    proj W L i * (inj W L i * f) = f := by
  rw [← RM.mul_assoc,proj_inj,RM.one_mul]

lemma proj_ne {i j : I} (h : i ≠ j) (f : RM W Z (L j)) :
    proj W L i * (inj W L j * f) = 0 := by
  rw [← RM.mul_assoc,proj_inj_ne _ _ h,RM.zero_mul]

lemma proj_ext {f g : RM W Z (sigma L)}
    (h : ∀ i, proj W L i * f = proj W L i * g) : f = g := by
  apply RM.ext
  rintro ⟨i,x⟩ y
  rw [← proj_apply,h,proj_apply]

lemma proj_inj_sum {J : Type} [Fintype J] {e : J → I} (he : Function.Injective e)
    (f : ∀ j, RM W Z (L (e j))) (i : J) :
    proj W L (e i) * (∑ j, inj W L (e j) * f j) = f i := by
  rw [RM.mul_sum, Finset.sum_eq_single i, proj_same]
  · exact fun _ _ hj => proj_ne (he.ne hj.symm) _
  · simp

lemma supp_inj (S : Subalgebra ℝ (End W)) (i : I) :
    (inj W L i).Supported S :=
  (inj_bits W L i).supported _

lemma supp_proj (S : Subalgebra ℝ (End W)) (i : I) :
    (proj W L i).Supported S :=
  (proj_bits W L i).supported _

end Portico

section

variable {I : Type} [Fintype I] {L : I → RList} {Z : RList}

def tileGrid (G : ∀ i, Grid (L i)) : Grid (sigma L) where
  a x := (G x.1).a x.2
  b x := (G x.1).b x.2
  max_eq x := (G x.1).max_eq x.2
  card := by
    choose c hc using fun i => (G i).card
    refine ⟨∑ i, c i, fun m n => ?_⟩
    let s (i) := {x | (G i).a x = m ∧ (G i).b x = n}
    let t := {x : sigma L | x.2 ∈ s x.1}
    let e : t ≃ (Σ i, s i) := ⟨fun x => ⟨_, x.val.2,x.prop⟩,
      fun x => ⟨⟨_, x.2.val⟩,x.2.prop⟩, fun _ => rfl, fun _ => rfl⟩
    have : ∀ i, Finite (s i) := fun i => (G i).fin m n
    change t.ncard ≤ _
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
    exact Finset.sum_le_sum (fun i _ => (Nat.card_coe_set_eq _).trans_le (hc i m n))


end

/-- Incidence and transition data of a probe. -/
structure Loom (W : C) where
  S : RList
  E : RList
  T : RM W S S
  T' : RM W E E
  h : RM W 1 S
  δ : RM W S E
  v : Veil W
  A : Subalgebra ℝ (End W)
  ready : v.Ready A
  grid : Grid S
  fringe : Grid E
  faint_T : T.Faint A
  faint_T' : T'.Faint A
  faint_h : h.Faint A
  supp_δ : δ.Supported A
  hued_δ : δ.Hued
  comm : δ * T = T' * δ
  cyc : δ * h = 0

open Portico

namespace Loom

variable (q : Loom W)

@[instance_reducible] def slot : Bool → RList
  | false => q.S
  | true => q.E

abbrev R := sigma q.slot

abbrev ι : RM W q.S q.R := inj W q.slot false
abbrev κ : RM W q.E q.R := inj W q.slot true
abbrev π : RM W q.R q.S := proj W q.slot false
abbrev ε : RM W q.R q.E := proj W q.slot true

def U : RM W q.R q.R := q.ι * (q.T * q.π) + q.κ * (q.T' * q.ε)
def Δ : RM W q.S q.R := q.ι * (1-q.T) + q.κ * q.δ
def α : RM W 1 q.R := q.ι * q.h

lemma π_Δ : q.π * q.Δ = 1-q.T := by
  rw [Δ, RM.mul_add, proj_same, proj_ne (by decide), add_zero]

lemma ε_Δ : q.ε * q.Δ = q.δ := by
  rw [Δ, RM.mul_add, proj_same, proj_ne (by decide), zero_add]

lemma π_α : q.π * q.α = q.h := proj_same ..

lemma ε_α : q.ε * q.α = 0 := proj_ne (by decide) _

lemma U_mul {Z : RList} (f : RM W Z q.R) :
    q.U * f = q.ι * (q.T * (q.π*f)) + q.κ * (q.T' * (q.ε*f)) := by
  simp only [U, RM.add_mul, RM.mul_assoc]

lemma comm_Δ : q.Δ * q.T = q.U * q.Δ := by
  rw [q.U_mul,q.π_Δ,q.ε_Δ,Δ, RM.add_mul, RM.mul_assoc, RM.mul_assoc, q.comm]
  rw [RM.sub_mul, RM.one_mul, RM.mul_sub q.T, RM.mul_one]

lemma cyc_Δ : q.Δ * q.h = (1-q.U) * q.α := by
  rw [RM.sub_mul, RM.one_mul, q.U_mul,q.π_α,q.ε_α, RM.mul_zero,RM.mul_zero, add_zero,
    Δ, RM.add_mul, RM.mul_assoc, RM.mul_assoc, q.cyc, RM.mul_zero, add_zero,
    RM.sub_mul, RM.one_mul,RM.mul_sub]
  rfl

lemma faint_U : q.U.Faint q.A :=
  let c := q.ready.closed
  ((q.faint_T.pre (supp_proj _ false) c).post (supp_inj _ false) c).add
    ((q.faint_T'.pre (supp_proj _ true) c).post (supp_inj _ true) c)

lemma faint_α : q.α.Faint q.A :=
  q.faint_h.post (supp_inj _ _) q.ready.closed

lemma supp_Δ : q.Δ.Supported q.A :=
  ((supp_inj _ false).mul (.sub .one q.faint_T.supp) q.ready.closed).add
    ((supp_inj _ true).mul q.supp_δ q.ready.closed)

lemma hued_Δ : q.Δ.Hued :=
  ((inj_bits _ _ false).hued.mul (.sub .one q.faint_T.flat.hued)).add
    ((inj_bits _ _ true).hued.mul q.hued_δ)

/-- Probe before secondary coordinate change. -/
@[instance_reducible] def interim : Detector W where
  S := q.S
  R := q.R
  T := q.v.hide q.T
  U := q.v.hide q.U
  h := q.v.hide q.h
  Δ := q.v.hide q.Δ
  α := q.v.hide q.α
  p := q.v.p
  tame := q.v.tame
  idem := q.v.idem
  comm := by rw [q.ready.mul q.supp_Δ, q.ready.mul q.faint_U.supp, q.comm_Δ]
  delta_h := by
    rw [q.ready.mul q.supp_Δ, q.cyc_Δ, RM.sub_mul, RM.sub_mul, RM.one_mul,
      RM.one_mul, q.v.hide_sub, q.ready.mul q.faint_U.supp]
  flat_T := q.v.hide_flat q.faint_T.flat
  flat_U := q.v.hide_flat q.faint_U.flat
  rapid_h := RM.rapid_column _

lemma interim_unscaled : Unscaled q.interim where
  flat_h := q.v.hide_flat q.faint_h.flat
  flat_α := q.v.hide_flat q.faint_α.flat
  hued_Δ := q.v.hide_hued q.hued_Δ
  corner_T := q.ready.corner q.faint_T.supp
  corner_U := q.ready.corner q.faint_U.supp
  corner_h := q.ready.corner q.faint_h.supp
  corner_α := q.ready.corner q.faint_α.supp
  corner_Δ := q.ready.corner q.supp_Δ

lemma interim_supported : q.interim.Supported q.A where
  T := q.ready.support q.faint_T.supp
  U := q.ready.support q.faint_U.supp
  h := q.ready.support q.faint_h.supp
  Δ := q.ready.support q.supp_Δ
  α := q.ready.support q.faint_α.supp
  p := q.ready.mem

def slotGrid : (b : Bool) → Grid (q.slot b)
  | false => q.grid
  | true => q.fringe

def dust : Dust q.R := Dust.ofGrid (tileGrid q.slotGrid)

abbrev detector := tune q.interim q.dust

lemma fine : q.detector.Fine :=
  fine_tune _ q.interim_unscaled (Dust.thick_ofGrid _)

lemma supported_detector : q.detector.Supported q.A :=
  support_tune _ q.interim_supported

variable {l : ℤ → RList}

/-- Return invariant under the transition up to incidence and homotopy;
also normalized up to homotopy on the input column. -/
def Closes (B : Subalgebra ℝ (End W)) (k : ℤ)
    (d : ∀ i, RM W (l i) (l (i+1))) (P : ∀ i, RM W (l i) (l i)) : Prop :=
  ∃ f : ∀ i, RM W (q.S * l i) (l i),
  ∃ L : ∀ i, RM W (q.S * l (i+1)) (l i),
  ∃ J : ∀ i, RM W (q.E * l i) (l i),
  ∃ H : ∀ i, RM W (l (i+1)) (l i),
    (∀ i, (f i).Faint B) ∧ (∀ i, (L i).Faint B) ∧
    (∀ i, (J i).Faint B) ∧ (∀ i, (H i).Faint B) ∧
    (∀ i, i+1 ≤ k →
      f (i+1) * (1-q.T).L _ = d i * L i + L (i+1) * (d (i+1)).R _ +
        J (i+1) * q.δ.L _) ∧
    ∀ i, i+1 ≤ k →
      f (i+1) * q.h.LUnit _ - q.v.hide (P (i+1)) = d i * H i + H (i+1) * d (i+1)

theorem recover {k : ℤ} {X : Aim W k} {B : Subalgebra ℝ (End W)}
    (hb : q.v.Ready B) (hd : ∀ i, (X.d i).Supported B) (hp : ∀ i, (X.P i).Supported B)
    (hc : q.Closes B k X.d X.P) :
    ∃ c : Recovery q.detector X, c.Supported B := by
  suffices ∃ c : Recovery q.interim X, c.Supported B by
    obtain ⟨c,hc⟩ := this
    exact ⟨tuneRecovery (q := q.interim) q.dust c, support_tuneRecovery (q := q.interim) q.dust hc⟩
  obtain ⟨f,L,J,H,hf,hL,hJ,hH,hT,hα⟩ := hc
  let r i := f i * q.π.L _ - J i * q.ε.L _
  have hr i : (r i).Faint B :=
    ((hf i).pre ((supp_proj _ false).L _) hb.closed).sub
      ((hJ i).pre ((supp_proj _ true).L _) hb.closed)
  refine ⟨{
    r := fun i => q.v.hide (r i)
    H := fun i => q.v.hide (H i)
    L := fun i => q.v.hide (L i)
    flat_r := fun i => q.v.hide_flat (hr i).flat
    flat_H := fun i => q.v.hide_flat (hH i).flat
    flat_L := fun i => q.v.hide_flat (hL i).flat
    corner_r := fun i => hb.corner (hr i).supp
    corner_H := fun i => hb.corner (hH i).supp
    corner_L := fun i => hb.corner (hL i).supp
    alpha := ?_
    delta := ?_ }, ?_⟩
  · intro i hi
    dsimp only [interim]
    rw [q.v.hide_LUnit, hb.mul (hr _).supp, hb.flip (hp _),
      hb.mul_hide (hd _), q.v.hide_mul, ← q.v.hide_add, ← hα i hi, q.v.hide_sub, q.v.hide_hide]
    dsimp only [r]
    rw [RM.sub_mul, assoc_LUnit, assoc_LUnit, q.π_α, q.ε_α, RM.zero_LUnit, RM.mul_zero, sub_zero]
  · intro i hi
    dsimp only [interim]
    rw [q.v.hide_L, hb.mul (hr _).supp, hb.mul_hide (hd _), q.v.hide_mul, ← q.v.hide_add]
    dsimp only [r]
    rw [RM.sub_mul, assoc_L, assoc_L, q.π_Δ, q.ε_Δ, hT i hi, add_sub_cancel_right]
  · exact ⟨fun i => hb.support (hr i).supp, fun i => hb.support (hH i).supp,
      fun i => hb.support (hL i).supp⟩

end Loom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
