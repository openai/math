module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Shape.Parameter.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Shape.Parameter.Incline

/-!
# Sheets as interior points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common ProbeField IsLocalRing
open scoped LocalIntAlgebra

variable {q : Nat.Primes}

lemma ProbeField.bridge_tide (x : DiskPos q) :
    bridge q (tide x) = (DiskPos.eval (arg q) x).val :=
  (bridge_boundary ..).trans (interior_pos x)

namespace Shape.Parameter

variable {s : Shape q} {f : s.R} (p : s.Parameter f)

lemma base_inj (g : s.R →+* ProbeField q)
    (e : ∀ x, g (p.base x) = tide x) : Function.Injective g := by
  let := p.base.toRingHom.toAlgebra
  have : Algebra.IsIntegral (DiskPos q) s.R := ⟨p.integral⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  refine _root_.Ideal.eq_bot_of_under_eq_bot (R := DiskPos q) (eq_bot_iff.mpr fun x hx => ?_)
  exact (map_eq_zero_iff _ tide_injective).mp ((e x).symm.trans hx)

lemma base_local (g : s.R →ₐ[ballCp q] LocalInt (ProbeField q))
    (e : g.comp p.base = DiskPos.eval (arg q)) :
    IsLocalHom g := by
  have h : IsLocalHom (g.comp p.base).toRingHom := by
    rw [e]
    exact ⟨IsLocalHom.map_nonunit (f := DiskPos.eval (q := q) (arg q))⟩
  suffices IsLocalHom g.toRingHom from ⟨fun _ => this.map_nonunit _⟩
  apply (local_hom_TFAE g.toRingHom |>.out 5 1).mp
  apply eq_maximalIdeal
  apply _root_.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ p.integral
  have he := (local_hom_TFAE _ |>.out 1 5).mp h
  exact (show (Ideal.comap (g.comp p.base).toRingHom (maximalIdeal _)).IsMaximal
    by rw [he]; infer_instance)

namespace Sheet

variable {p} (u : p.Sheet)

lemma readout :
    ∃ P : s.Point, ∀ x, bridge q (u.map (s.j x)) = P.readout x := by
  let g := (bridge q).toRingHom.comp (u.map.toRingHom.comp s.j)
  have e (x) : g (p.base x) = (DiskPos.eval (arg q) x).val :=
    (congrArg (bridge q) (u.base_eq x)).trans (bridge_tide x)
  have bound (x) : ‖g x‖ ≤ 1 := by
    let := (g.comp p.base.toRingHom).toAlgebra
    refine norm_le_of_integral (R := DiskPos q) (fun y => ?_) ((p.integral x).map g)
    change ‖g (p.base y)‖ ≤ 1
    rw [e]; exact (DiskPos.eval (arg q) y).property
  let j : s.R →ₐ[ballCp q] LocalInt (ProbeField q) :=
    { g.codRestrict (localSubring _) bound with
      commutes' := fun a => Subtype.ext (by
        change g (algebraMap _ _ a) = _
        rw [← p.base.commutes,e,AlgHom.commutes]) }
  exact ⟨⟨j,p.base_local _ (DFunLike.ext _ _ fun x => Subtype.ext (e x))⟩,fun _ => rfl⟩

def x := u.map (s.j s.X)

lemma x_injective : Function.Injective (x (p := p)) := by
  intro u v h
  obtain ⟨P,a⟩ := u.readout
  obtain ⟨Q,b⟩ := v.readout
  cases P.ext Q ((a _).symm.trans ((congrArg (bridge q) h).trans (b _)))
  exact ext (DFunLike.congr_fun (s.alg_ext fun y =>
    (bridge q).injective ((a y).trans (b y).symm)))

lemma takes_iff {h} (hh : Fixes (E q) h) (v : p.Sheet) :
    Takes h u v ↔ h u.x = v.x := by
  refine ⟨fun c => c _,fun e => ?_⟩
  obtain ⟨w,c⟩ := u.post hh
  exact x_injective ((c _).symm.trans e) ▸ c

end Sheet
end Shape.Parameter

namespace SpotChart

open Shape.Parameter

variable (D : SpotChart q)

lemma attached_exists :
    ∃ u : D.parameter.Sheet, ∀ y,
      bridge q (u.map (D.shape.j y)) = D.point.readout y := by
  let g := (bridge q).symm.toRingHom.comp D.point.readout
  have h (x) : g (D.parameter.base x) = tide x := by
    apply (bridge q).symm_apply_eq.mpr
    rw [bridge_tide, D.point.readout_eval]
    exact congrArg Subtype.val (DiskPos.map_eval D.point.eval
      (⟨_,D.parameter.mem⟩) (arg q) (Subtype.ext D.value) x)
  obtain ⟨j,e⟩ := D.shape.extend g (D.parameter.base_inj g h) (fun a => by
    rw [← D.parameter.base.commutes,h]; exact tide.commutes a)
  exact ⟨⟨j,fun x => (e _).trans (h x)⟩, fun y =>
    (congrArg (bridge q) (e y)).trans ((bridge q).apply_symm_apply _)⟩

def attached := D.attached_exists.choose

lemma attached_j (y) :
    bridge q (D.attached.map (D.shape.j y)) = D.point.readout y :=
  D.attached_exists.choose_spec y

lemma attached_x : bridge q D.attached.x = D.point.x := D.attached_j _

lemma post {h} (hh : ProbeCore 1 h) :
    ∃ u : D.parameter.Sheet, ∀ y,
      h (D.point.readout y) = bridge q (u.map (D.shape.j y)) := by
  obtain ⟨u,c⟩ := D.attached.post (Runs.one_iff.mp (Runs.ofInterior hh))
  refine ⟨u,fun y => ?_⟩
  rw [← D.attached_j]
  exact (bridge q).symm_apply_eq.mp (c _)

lemma conjugate_impl {h} (hh : ProbeCore 1 h) :
    ∃ P : D.shape.Point, ∀ z, h (D.point.readout z) = P.readout z := by
  obtain ⟨u,e⟩ := D.post hh
  obtain ⟨P,a⟩ := u.readout
  exact ⟨P,fun y => (e y).trans (a y)⟩

lemma orbit_set :
    D.orbit = Set.range (fun u : D.parameter.Sheet => bridge q u.x) := by
  ext y
  constructor
  · rintro ⟨h,hh,rfl⟩
    obtain ⟨u,e⟩ := D.post hh
    exact ⟨u,(e _).symm⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨g,c⟩ := D.attached.conjugate u
    refine ⟨_,(Runs.one_iff.mpr c.fixes).toInterior,congrArg (bridge q) ?_⟩
    change g ((bridge q).symm D.point.x) = _
    rw [← D.attached_x,RingEquiv.symm_apply_apply]; exact c _

lemma orbit_size_impl :
    D.orbit.ncard = D.shape.total D.f := by
  rw [orbit_set, Set.ncard_range_of_injective, D.parameter.card_sheet]
  exact (bridge q).injective.comp Sheet.x_injective

end SpotChart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
