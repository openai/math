module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.Hem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl

/-!
# Integral marking on paths

A curve from 0 to the prescribed endpoint, with full periods.
The label is the vector recording the lifted logarithm (and mark-boundary).
Division transport identifies its Galois actions.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel
open Common TruncPath CategoryTheory
open scoped Analytic _root_.Matrix
variable {Y : GS ℚ} {X : Sch ℚ}

abbrev horizon (Y : GS ℚ) := Y.bc (algebraMap ℚ ℂ)

def scope (f : X ⟶ Y.space) (e : ℚ →+* ℂ) :
    C(X.pt e, (horizon Y).pt (.id ℂ)) :=
  ⟨_, (Y.space.continuous_map (.id ℂ)
    (Subsingleton.elim ((RingHom.id ℂ).comp e) (algebraMap ℚ ℂ))
    continuous_id).comp (f.continuous_app e)⟩

lemma scope_eq (f : X ⟶ Y.space) :
    scope f (algebraMap ℚ ℂ) = view f (algebraMap ℚ ℂ) :=
  ContinuousMap.ext fun _ => Y.map_id _

lemma scope_mor (f : X ⟶ Y.space) (e : ℚ →+* ℂ) :
    ∃ j : X.bc e ⟶ (horizon Y).space, ∀ x, scope f e x = j.onPts ℂ x := by
  rw [Subsingleton.elim e (algebraMap ℚ ℂ), scope_eq]
  exact ⟨f.bc (algebraMap ℚ ℂ), fun _ => rfl⟩

lemma scope_geo (f : X ⟶ Y.space) (e : ℚ →+* ℂ) (a : X.pts ℚ) :
    scope f e (X.geometric e a) = Y.extend ℚ ℂ (f.onPts _ a) := by
  rw [Subsingleton.elim e (algebraMap ℚ ℂ), scope_eq, view_geometric]; rfl

lemma scope_after (f : X ⟶ Y.space) (e d : ℚ →+* ℂ) (x : X.pt e) :
    scope f d (X.map (.id ℂ) (Subsingleton.elim ..) x) = scope f e x := by
  rw [Subsingleton.elim d e, X.map_id]

variable [Y.IsSemiAV] {s : Shape}

structure Post (M : OneMotive Y s) (u : s → ℤ) where
  X : Sch ℚ
  [curve : X.IsAffineCurve]
  a : X.pts ℚ
  b : X.pts ℚ
  f : X ⟶ Y.space
  left : f.onPts ℚ a = (0 : Y.pts ℚ)
  right : f.onPts ℚ b = M.points u
  full : Full (scope f incQ) (cx X a)

attribute [instance] Post.curve

lemma has_post (M : OneMotive Y s) (u : s → ℤ) : ∃ D : Post M u, D.a ≠ D.b := by
  obtain ⟨X,_,f,a,b,_,ne,left,right,-,-,h⟩ := slice (algebraMap ℚ ℂ) (M.points u) 0
  refine ⟨⟨X,a,b,f,left,right,?_⟩,ne⟩
  rw [cx, Subsingleton.elim incQ (algebraMap ℚ ℂ), scope_eq]
  exact h

namespace Post

variable {M : OneMotive Y s} {u : s → ℤ} (D : Post M u)

abbrev Arc := RatArc D.X D.a D.b

abbrev image := scope D.f incQ

lemma origin : D.image (cx D.X D.a) = 0 := by
  rw [image, cx, scope_geo, D.left, map_zero]

lemma last : D.image (cx D.X D.b) = Y.extend ℚ ℂ (M.points u) := by
  rw [image, cx, scope_geo, D.right]

private lemma logarithm (p : D.Arc) :
    Y.expOver ℂ (turn D.image p) = Y.extend ℚ ℂ (M.points u) :=
  (exp_turn D.image p).trans (by rw [D.origin,sub_zero,D.last])

def value (p : D.Arc) : M.cof.ι → ℤ :=
  M.vec u (turn D.image p)

lemma perZ_value (p : D.Arc) : M.perZ (D.value p) = turn D.image p :=
  M.perZ_vec (D.logarithm p)

lemma proj_value (p : D.Arc) : M.proj (D.value p) = u :=
  M.proj_vec (D.logarithm p)

lemma attained (v : M.cof.ι → ℤ) (hv : M.proj v = u) :
    ∃ p : D.Arc, D.value p = v := by
  have := curve_pathConnected_impl D.X incQ
  have e : (horizon Y).exp (M.perZ v) =
      D.image (cx D.X D.b) - D.image (cx D.X D.a) :=
    (M.exp_perZ v).trans (by rw [D.origin, D.last, sub_zero, hv])
  obtain ⟨p,hp⟩ := D.full.attains _ e
  exact ⟨p,M.ext_perZ ((D.proj_value p).trans hv.symm) ((D.perZ_value p).trans hp)⟩

lemma order_value : Order 2 D.value := by
  refine (order_succ 1).mpr fun g => (order_succ 0).mpr fun h => order_zero.mpr fun p =>
    sub_eq_zero.mpr (M.ext_perZ ?_ ?_)
  · rw [map_sub,map_sub,D.proj_value,D.proj_value,D.proj_value,D.proj_value]
  · rw [map_sub,map_sub,D.perZ_value,D.perZ_value,D.perZ_value,D.perZ_value]
    simp only [turn_trans, add_sub_cancel_right]

def label : Label 1 (cx D.X D.a) (cx D.X D.b) M.cof.ι :=
  ⟨lift ℤ 1 D.value D.order_value⟩

lemma label_cls (p : D.Arc) : D.label.z (cls ℤ 1 p) = D.value p :=
  lift_cls ℤ 1 _ D.order_value _

section Walk

private abbrev sail : base D.X ⟶ (Y.bc (algebraMap ℚ Ω)).space :=
  D.f.bc _

private lemma sail_left :
    D.sail.onPts Ω (basept D.X D.a) = (0 : Y.pts Ω) := by
  apply (D.f.naturality _ _ _).trans
  change Y.extend ℚ Ω (D.f.onPts _ D.a) = _
  rw [D.left, map_zero]

private abbrev start (n : ℕ+) := Travel.origin D.sail n D.sail_left

private abbrev watch (n : ℕ+) (e : Ω →+* ℂ) (p : D.Arc) : Y.pts Ω :=
  ((div D.sail n).walk (sent e p) (D.start n)).1.1.2

private lemma formula (n : ℕ+) (e : Ω →+* ℂ) (p : D.Arc) :
    Y.mapPts qbarComplex (M.endpoint n (D.value p)) =
      Y.map e (Subsingleton.elim ..) (D.watch n e p) := by
  rw [M.map_endpoint, D.perZ_value]
  let d := e.comp (algebraMap ℚ Ω)
  let j : (Y.bc (algebraMap ℚ Ω)).pt e →+ (horizon Y).pt (.id ℂ) :=
    Y.map (.id ℂ) (Subsingleton.elim _ _)
  let F : C((base D.X).pt e, (horizon Y).pt (.id ℂ)) := scope D.f d
  have h := division D.sail n D.sail_left (sent e p) j
    (Y.space.continuous_map _ _ continuous_id) F (fun _ => rfl)

  have ht : turn F (sent e p) = turn D.image p :=
    turn_send F ⟨_,(sect D.X e).continuous⟩
      (sect_basept D.X D.a e) (sect_basept D.X D.b e) p D.image (scope_after D.f incQ d)
  rw [ht] at h
  exact h.symm.trans (Y.map_map e _ (.id ℂ) _ (D.watch n e p))

private lemma follow (n : ℕ+) (g : GalAbs ℚ) (p : D.Arc) :
    ∃ q : D.Arc, RatFinite.move D.X 1 n D.a D.b baseEmb (emb g) (cls _ 1 p) = cls _ 1 q ∧
      M.Transform g n (D.value p) (D.value q) := by
  obtain ⟨q,h,hq⟩ := RatFinite.realize (d:=1) (m:=n) (e:=baseEmb) (f:=emb g)
    (div D.sail n) (D.start n) p
  refine ⟨q,hq, (D.proj_value q).trans (D.proj_value p).symm, ?_⟩
  have e : D.watch n (emb g) q = M.endpoint n (D.value p) := by
    have first : D.watch n (emb g) q = D.watch n baseEmb p := by unfold watch; rw [h]
    rw [first]
    exact (Y.mapPts_injective qbarComplex (D.formula n baseEmb p)).symm
  apply Y.mapPts_injective qbarComplex
  rw [D.formula n (emb g), e]
  exact (Y.map_map g.toAlgHom.toRingHom _ baseEmb _ _).symm

open Spool

private lemma solid (ℓ : Nat.Primes) (g : GalAbs ℚ) (p : D.Arc) :
    D.label.read _ (RatIntegral.move D.X 1 D.a D.b ℓ baseEmb (emb g) (cls _ 1 p)) =
      M.cof.act ℓ g *ᵥ D.label.read _ (cls _ 1 p) := by
  have eq : D.label.read ℤ_[ℓ] (cls _ 1 p) = fun i => (D.value p i : ℤ_[ℓ]) := by
    ext; rw [Label.read_cls,D.label_cls]
  rw [eq]
  ext i
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  obtain ⟨q,h,t⟩ := D.follow ⟨ℓ.val ^ k, pow_pos ℓ.prop.pos _⟩ g p
  rw [((OneMotive.transform_iff ℓ).mp t).2 i]
  change algebraMap ℤ_[ℓ] (B ℓ k) _ = _
  rw [← Label.read_extend,RatIntegral.mod_eq,extend_cls]
  erw [h,Label.read_cls,D.label_cls]

end Walk

lemma gal (ℓ : Nat.Primes) (g : GalAbs ℚ) (x) :
    D.label.read _ (galQ D.X 1 D.a D.b ℓ g x) =
      M.cof.actQ ℓ g *ᵥ D.label.read _ x := by
  induction x using P.inductionOn with
  | zero => simp
  | add _ _ h h' => rw [map_add,map_add,map_add,Matrix.mulVec_add,h,h']
  | smul _ _ h => rw [map_smul,map_smul,map_smul,Matrix.mulVec_smul,h]
  | cls p =>
    rw [← extend_cls (R:=ℤ_[ℓ]), RatIntegral.gal_ext, Coeff.actQ_apply]
    ext i
    have e : D.label.read _ (extend ℚ_[ℓ] (cls ℤ_[ℓ] 1 p)) =
        (algebraMap ℤ_[ℓ] ℚ_[ℓ]) ∘ D.label.read _ (cls _ 1 p) :=
      funext fun _ => D.label.read_extend ..
    rw [e, Label.read_extend, D.solid, RingHom.map_mulVec]

lemma proj_label (x) :
    M.proj (D.label.z x) = aug x • u := by
  induction x with
  | cls p => rw [D.label_cls, D.proj_value, aug_cls, one_smul]
  | zero => rw [map_zero,map_zero,map_zero,zero_smul]
  | smul _ _ h => rw [map_smul,map_smul,map_smul, h, smul_assoc]
  | add _ _ h h' => rw [map_add,map_add,map_add,h,h',add_smul]

lemma per_label (x) :
    M.per (D.label.read ℂ x) = drift D.image x := by
  induction x with
  | cls p =>
    rw [drift_cls, ← D.perZ_value, M.perZ_eq]
    exact congrArg M.per ((funext (D.label.read_cls _ p)).trans (by rw [D.label_cls]; rfl))
  | zero => rw [map_zero,map_zero,map_zero]
  | smul _ _ h => rw [map_smul,map_smul,map_smul,h]
  | add _ _ h h' => rw [map_add,map_add,map_add,h,h']

@[expose] def parcel (p : D.Arc) : Coeff.Parcel M.cof where
  X := D.X
  a := D.a
  b := D.b
  d := 1
  arc := p
  label := D.label
  gal ℓ g _ := D.gal ℓ g
  F := shade D.image (cx D.X D.a)
  good := by
    obtain ⟨j,hj⟩ := scope_mor D.f incQ
    exact good D.image j hj D.full

end Post

theorem low (M : OneMotive Y s) (v : M.cof.ι → ℤ) :
    ∃ P : Coeff.Parcel M.cof,
      P.value P.arc = v ∧
      (∀ x, M.proj (P.label.z x) = aug x • M.proj v) ∧
      (∀ x ∈ P.F (cx P.X P.b), M.per (P.label.read ℂ x) = 0) := by
  obtain ⟨D,-⟩ := has_post M (M.proj v)
  obtain ⟨p,hp⟩ := D.attained v rfl
  exact ⟨D.parcel p, (D.label_cls p).trans hp, D.proj_label,
    fun x hx => (D.per_label x).trans ((mem_shade ..).mp hx)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel
