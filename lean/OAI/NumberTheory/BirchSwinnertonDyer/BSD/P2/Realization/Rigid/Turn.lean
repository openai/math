module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchAction

/-!
# Transport of stability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)


open Box
variable {R} (g : R.Γ) {D E F : R.Rect} {U V : R.sat.C}

local notation "σ" => R.ρUp g
local notation "π" => reindex (g none)
local notation "S" => R.symmUp g
local notation "τ" => R.upArchAction.act g
local notation "T" => R.archIso g

private theorem send (x : (R.V D).arch.obj U) :
    forgetBox R (π D) ((T D).app x) = (τ).app (forgetBox R D x) :=
  (Relabel.Iso.conj_eq_iff_app ..).mp (R.conj_archEmbed g D) x

private theorem carry (x : R.q.up.WR U) (h : (rGroup R D).part x) :
    (rGroup R (π D)).part ((τ).app x) := by
  obtain ⟨y,rfl⟩ := (Subobject.part_apply ..).mp h
  rw [show (τ).app ((rGroup R D).arrow y) = _ from (send g y).symm]
  exact Subobject.arrow_part ..

private def spin (l : Lens R D) : Lens R (π D) :=
  { l with
    d := {l.d with i := g none l.d.i}
    here := by simpa using l.here }

private theorem cut_spin (l : Lens R D) {x y : R.q.up.WR U} (h : l.Cut x y) :
    (spin g l).Cut ((τ).app x) ((τ).app y) := by
  have a : (spin g l).low = π l.low := (reindex_update ..).symm
  have b : (spin g l).high = π l.high := (reindex_update ..).symm
  rw [Lens.Cut,a,b,← map_sub]
  exact ⟨carry g _ h.1, carry g _ h.2⟩

variable {l : Lens R D} (m : l.Tint U)

private def tint : (spin g l).Tint ((σ).obj U) where
  x := (S).act m.x
  small _ := m.small _
  read := by
    rw [show (spin g l).inlet = π l.inlet from (reindex_update ..).symm]
    exact ((R.symmUp_maps_rect g _).read _).mpr m.read

private theorem cls (y : R.B.up.RL V) :
    (τ).app (R.q.up.Rcls y) = R.q.up.Rcls ((S).Ract y) :=
  (R.symmUp_maps_q g).Riso_Rcls y

private theorem tint_product (a : V ⟶ U) (y : R.B.up.RL V) :
    (tint g m).product ((σ).map a) ((S).Ract y) = (τ).app (m.product a y) := by
  simp only [Lens.Tint.product,tint,cls]
  erw [← (S).Ract_toRL m.x,← (S).Ract_pull a]
  rfl

private theorem tint_run (a : V ⟶ U) (x : (R.V D).arch.obj V) :
    (tint g m).real.hom ((σ).map a) ((T D).app x) =
      (T D).app (m.real.hom a x) := by
  apply (R.V _).arch.obj.sheaf.sep
  rw [(σ).loc_iff]
  refine (R.q.up.loc_Rcls (forgetBox R D x)).mono ?_
  rintro W b ⟨y,e⟩
  erw [(tint g m).real.hom.natural, Relabel.Iso.natural, Relabel.Iso.natural,
    m.real.hom.natural, ← Relabel.map_comp, ← RAb.app_eq_iff (forgetBox R (π D)),send]
  rw [(forgetBox R D).natural] at e
  refine ((tint g m).represents_real _ ((S).Ract y) _ (by rw [send, ← e, cls]) _).mp ?_
  rw [tint_product]
  exact cut_spin g l ((m.represents_real _ _ _ e.symm _).mpr rfl)

private theorem rotate {n} {f : RealMove R U D E} (p : BitPath n f) :
    ∃ f' : RealMove R ((σ).obj U) (π D) (π E), BitPath n f' ∧
      ∀ ⦃V⦄ (a : V ⟶ U) (x), f'.hom ((σ).map a) ((T D).app x) =
        (T E).app (f.hom a x) := by
  induction p with
  | @inc D E h =>
    let e := reindex_mono (g none) h
    refine ⟨_,.inc e,fun V a x => ?_⟩
    rw [← RAb.app_eq_iff (forgetBox R (π E)), send]
    exact (forget_rise e _ _).trans ((send g x).trans
      (congrArg (fun z => (τ).app z) (forget_rise h a x).symm))
  | @proj i D E F s =>
    refine ⟨_,.proj (s.reindex (g none)),fun V a x => ?_⟩
    rw [← RAb.app_eq_iff (forgetBox R (π E)), send]
    obtain ⟨u,v⟩ := (projection_iff s x _).mp rfl
    refine (projection_iff (s.reindex (g none)) _ _).mpr ⟨carry g _ u, ?_⟩
    rw [send, ← map_sub]
    exact carry g _ v
  | @mask D l b m k =>
    exact ⟨(tint g m).real,.mask (l := spin g l) (m := tint g m) b (fun u => k (((S).homeo U).symm u)),
      fun _ => tint_run g m⟩
  | comp _ _ ih jh =>
    obtain ⟨x,hx,s⟩ := ih
    obtain ⟨y,hy,t⟩ := jh
    exact ⟨_,.comp hx hy,fun _ a z =>
      (congrArg (fun u => y.hom ((σ).map a) u) (s a z)).trans (t a _)⟩

private theorem pull {Z : R.W.arch.Space} (h : PathStable (R.archAction.spacePerm g Z)) :
    PathStable Z := by
  intro U f n p hn V a x hx
  obtain ⟨f',p',s⟩ := rotate g p
  have mem (z : R.W.arch.obj V) :
      (R.archAction.spacePerm g Z).part ((T base).app z) ↔ Z.part z :=
    (Relabel.Iso.part_eq_iff ..).mp ((T base).part_space Z).symm z
  rw [← mem, ← s]
  exact h p' hn _ ((mem x).mpr hx)

theorem turn {Z : R.W.arch.Space} (h : PathStable Z) :
    PathStable (R.archAction.spacePerm g Z) := by
  apply pull g⁻¹
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
