module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Box
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Crystalline
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.EtaleAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Stroke
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Stencil

/-! The crystal map and corresponding stencil. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open CategoryTheory Inf

lemma rigid_cache {X : Spc} {M : Ab} : Rigid (cache X M) := by
  intro Y u
  have e : (cache X M).ρ u = (Cx.one M).id := by ext i x; cases i <;> rfl
  rw [e]
  exact Cx.Hom.id_qi

private lemma packExists {X : Spc} {M : Ab} {A : Coeff X} (f : (Cx.one M).Hom A.Ob) :
    ∃ g : (cache X M).Hom A, g.atX = f := by
  refine ⟨pack (f.f 0) (fun x => f.cocycle (by rfl)), ?_⟩
  ext i x
  cases i with
  | zero => exact item_pack ..
  | succ i =>
    rw [show x = 0 from Subsingleton.elim (α := (Cx.one M).X _) _ _, map_zero,map_zero]

variable (p : ℕ) [Fact p.Prime]

abbrev center := spec (Inte p)
abbrev hub := sp (coeff p)

abbrev Pot (d : ℕ) := inkpot (Raw 0 d) (hub p)

abbrev level (n : ℕ) := (p : ℤ_[p]) ^ (n+1)
abbrev fade (d n : ℕ) := unload (dvd_zero (level p n)) (le_refl d)

variable {p} [PeriodRings] [PeriodRingModel]

namespace Realizer

variable (r : Realizer p) (d n : ℕ)

abbrev inscribe : (Cx.one (r.ink d n)).Hom (box (level p n) d (coeff p)) :=
  (r.crystal (n+1)).includeQ d _ (r.q_surj d n) (r.q_ker d n)

abbrev token (x : r.B) : r.ink d n := ULift.up (r.q d n x)

lemma token_surj : Function.Surjective (r.token d n) :=
  fun y => (r.q_surj d n y.down).imp fun _ h => ULift.ext _ _ h

lemma token_mix (x y) :
    r.mix d n (r.token d n x) (r.token d n y) = r.token d n (x*y) :=
  ULift.ext _ _ (map_mul (r.q d n) x y).symm

@[no_expose] def nib : (cache (center p) (r.ink d n)).Hom ((Raw (level p n) d).pull (hub p)) :=
  (packExists ((loadBox _ _ _).comp (r.inscribe d n))).choose

lemma nib_atX : (r.nib d n).atX = (loadBox _ _ _).comp (r.inscribe d n) :=
  (packExists (A := (Raw ..).pull (hub p)) _).choose_spec

lemma nib_token (x) : item (r.nib d n) (r.token d n x) =
    (loadBox _ _ _).f 0 ((r.crystal (n+1)).put d x) := by
  rw [item,nib_atX,Cx.Hom.comp_f,AddMonoidHom.comp_apply]
  exact congrArg _ ((r.crystal (n+1)).includeQ_q ..)

def stencil (a : AffineAPI) (cl : CrystalLocal p) :
    Stencil (hub p) (fade p d n) (r.ink d n) where
  pen := r.nib d n
  hit := by
    apply cl r.toPrism (n+1) d _ rigid_cache
    change (Cx.Hom.comp _ (r.nib d n).atX).QI
    rw [nib_atX]
    exact (a (level p n) d (coeff p)).comp ((r.crystal (n+1)).includeQ_qi d _ _ _)

lemma nib_mult :
    (knit (center p) (r.mix d n)).Comm (((Inf.prod (level p n) d).extend).pull (hub p))
      (r.nib d n) (r.nib d n) (r.nib d n) := by
  apply knit_comm
  intro x y
  obtain ⟨x,rfl⟩ := r.token_surj d n x
  obtain ⟨y,rfl⟩ := r.token_surj d n y
  rw [token_mix,nib_token,nib_token,nib_token]
  erw [load_mul,(r.crystal (n+1)).cup_put]

end Realizer

abbrev swing (g : Gp p) : center p ⟶ center p := sp (rot g)

omit [PeriodRings] [PeriodRingModel] in
lemma swing_hub (g : Gp p) : swing g ≫ hub p = hub p :=
  congrArg sp (show (rot g).comp (coeff p) = _ from RingHom.ext (rot_coeff g))

namespace Realizer

variable (r : Realizer p) {d e n m : ℕ} (l : e ≤ d) (h : m ≤ n) (g : Gp p)

lemma nib_change (x) :
    ((unload (show level p m ∣ level p n from pow_dvd_pow _ (by omega)) l).app (hub p)).f 0
      (((Raw (level p n) d).res (swing g) (swing_hub g)).f 0 (item (r.nib d n) x)) =
        item (r.nib e m) (r.wash l h g x) := by
  obtain ⟨x,rfl⟩ := r.token_surj d n x
  have w : r.wash l h g (r.token d n x) = r.token e m (r.act g x) := r.wash_q ..
  rw [w, nib_token,nib_token]
  have hl := Nat.succ_le_succ h
  exact (load_pass (pow_dvd_pow _ hl) l _ _ _ (rot_coeff g) (swing_hub g) 0 _).trans
    (congrArg ((loadBox (level p m) e (coeff p)).f 0)
      ((r.crystal (n+1)).step_put (r.crystal (m+1)) _ _ _
        (r.act g) (r.act_σ g) (r.theta_act g hl) l x))

end Realizer
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
