module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Object
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Ocean

/-!
# Testing arithmetic tides

Finite precision and cutoff towers. This file is the minimal interface for
cutoff-independent formulas, also the objects of the functors for Shore.

`bay`: meromorphic globals. `wave`: Laurent locals. `reef`: disk slot.
`shingle`: depths in the wave, labeled with a cutoff and an absolute depth.

The towers do *not* require the buoyancy hypothesis; that hypothesis makes
a single cutoff stage compute the whole wave, also bay (when p is open)
and reef (at places away from p), hence many formulas can be read off
a single Wide cutoff stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Shore
open P2 Wide SharedCat Sound

variable {R : Realization} (X : Shore R) (p : Nat.Primes)

/-- Evaluation at one coefficient precision. -/
abbrev test (n : ℕᵒᵖ) := X.toTide.push ((powerEval R p).obj n)

def Buoyant : Prop :=
  ∀ n, (X.test p n).Anchored (.finite p)

/-- Wide coefficient diagram at one cutoff. -/
abbrev fluid (r : ℝ) : ℕᵒᵖ ⥤ Wide (Place ℚ) R.sat.RAb :=
  { Wide.pushFamily (powerEval R p) (fun _ => X.toTide.canPush _ r) with
    obj n := (X.test p n).X r }

lemma strict (r : ℝ) : WStrict (X.fluid p r) := pushFamily_strict ..

variable (S : Set (Place ℚ)) (v : Place ℚ) (k : ℝ) {r s : ℝ}

/-- At a cutoff, global tower. -/
abbrev horizon (r : ℝ) : ℕᵒᵖ ⥤ R.sat.RAb :=
  { (X.strict p r).mero S with
    obj n := ((X.test p n).X r).M S }

/-- At a cutoff, Laurent tower. -/
abbrev swell (r : ℝ) : ℕᵒᵖ ⥤ R.sat.RAb :=
  { X.fluid p r ⋙ takeBand _ v ⋙ Band.laurent _ with
    obj n := (((X.test p n).X r).band v).L }

/-- At a cutoff, jet tower. -/
abbrev foam (r : ℝ) : ℕᵒᵖ ⥤ R.sat.RAb :=
  { ((X.strict p r).band v).jet k with
    obj n := (((X.test p n).X r).band v).J k }

abbrev flow (h : r ≤ s) : X.fluid p r ⟶ X.fluid p s :=
  Wide.Hom.pushFamilyHom (powerEval R p)
    (fun _ => X.toTide.canPush _ r) (fun _ => X.toTide.canPush _ s) (X.inc h)

def bayNet : Net R.sat.RAb where
  obj := X.horizon p S
  map {r s} f := WStrict.mapMero (X.strict p r) (X.strict p s) (X.flow p (leOfHom f))
    (fun n => ((X.test p n).fits _).integral _)
  map_id r := NatTrans.ext <| funext fun n =>
    (Wide.Hom.congr_mapM ((X.test p n).inc_refl r) _).trans (Wide.Hom.mapM_id ..)
  map_comp f g := NatTrans.ext <| funext fun n =>
    (Wide.Hom.congr_mapM ((X.test p n).inc_inc (leOfHom f) (leOfHom g)).symm _).trans
      (Wide.Hom.mapM_mapM ..).symm

def waveNet : Net R.sat.RAb where
  obj := X.swell p v
  map f := Functor.whiskerRight (X.flow p (leOfHom f)) (takeBand _ v ⋙ Band.laurent _)
  map_id t := NatTrans.ext <| funext fun n =>
    (congrArg (takeBand _ v ⋙ Band.laurent _).map ((X.test p n).inc_refl t)).trans
      ((takeBand _ v ⋙ Band.laurent _).map_id _)
  map_comp f g := NatTrans.ext <| funext fun n =>
    (congrArg (takeBand _ v ⋙ Band.laurent _).map
      ((X.test p n).inc_inc (leOfHom f) (leOfHom g)).symm).trans
      ((takeBand _ v ⋙ Band.laurent _).map_comp ..)

def foamNet : Net R.sat.RAb where
  obj := X.foam p v k
  map {t u} f := Band.BStrict.mapJet ((X.strict p t).band v) ((X.strict p u).band v)
    (Functor.whiskerRight (X.flow p (leOfHom f)) (takeBand _ v))
    (fun n => ((X.test p n).fits _ v).refl k)
  map_id t := NatTrans.ext <| funext fun n =>
    (Band.Hom.congr_mapJ (congrArg (Wide.Hom.localMap · v) ((X.test p n).inc_refl t)) _).trans
      (Band.Hom.mapJ_id_self ..)
  map_comp f g := NatTrans.ext <| funext fun n =>
    (Band.Hom.congr_mapJ (congrArg (Wide.Hom.localMap · v)
      ((X.test p n).inc_inc (leOfHom f) (leOfHom g)).symm) _).trans
      (Band.Hom.mapJ_mapJ ..).symm

abbrev bay := pool (X.bayNet p S)
abbrev wave := pool (X.waveNet p v)
abbrev reef := pool (X.foamNet p v 0)

abbrev bayι (t) : X.horizon p S t ⟶ X.bay p S := poolι (X.bayNet p S) t
abbrev waveι (t) : X.swell p v t ⟶ X.wave p v := poolι (X.waveNet p v) t
abbrev reefι (t) : X.foam p v 0 t ⟶ X.reef p v := poolι (X.foamNet p v 0) t

@[reassoc] lemma bayι_comm (n) (h : r ≤ s) :
    ((X.test p n).inc h).mapM (((X.test p n).fits h).integral S) ≫
      (X.bayι p S s).app n = (X.bayι p S r).app n :=
  pool_compat (X.bayNet p S) h n

@[reassoc] lemma waveι_comm (n) (h : r ≤ s) :
    (((X.test p n).inc h).localMap v).mapL ≫
      (X.waveι p v s).app n = (X.waveι p v r).app n :=
  pool_compat (X.waveNet p v) h n

@[reassoc] lemma reefι_comm (n) (h : r ≤ s) :
    (((X.test p n).inc h).localMap v).mapJ (((X.test p n).fits h v).refl 0) ≫
      (X.reefι p v s).app n = (X.reefι p v r).app n :=
  pool_compat (X.foamNet p v 0) h n

abbrev rinse (t : ℝ) {m n} (f : m ⟶ n) :
    (X.test p m).X t ⟶ (X.test p n).X t :=
  (X.fluid p t).map f

lemma rinse_fits (t : ℝ) {m n} (f : m ⟶ n) : (X.rinse p t f).Fits 1 :=
  (X.strict p t).fits f

@[reassoc] lemma rinse_bayι (t) {m n} (f : m ⟶ n) :
    (X.rinse p t f).mapM ((X.rinse_fits p t f).integral S) ≫ (X.bayι p S t).app n =
      (X.bayι p S t).app m ≫ (X.bay p S).map f :=
  (X.bayι p S t).naturality f

@[reassoc] lemma rinse_waveι (t) {m n} (f : m ⟶ n) :
    ((X.rinse p t f).localMap v).mapL ≫ (X.waveι p v t).app n =
      (X.waveι p v t).app m ≫ (X.wave p v).map f :=
  (X.waveι p v t).naturality f

@[reassoc] lemma rinse_reefι (t) {m n} (f : m ⟶ n) :
    ((X.rinse p t f).localMap v).mapJ ((X.rinse_fits p t f v).refl 0) ≫ (X.reefι p v t).app n =
      (X.reefι p v t).app m ≫ (X.reef p v).map f :=
  (X.reefι p v t).naturality f

def locNet : X.bayNet p S ⟶ X.waveNet p v where
  app t := (X.strict p t).loc S v
  naturality _ _ f := NatTrans.ext <| funext fun n =>
    ((X.test p n).inc (leOfHom f)).mapM_loc _ v

abbrev loc : X.bay p S ⟶ X.wave p v :=
  poolMap (X.locNet p S v)

@[reassoc] lemma bayι_loc (t) (n) :
    (X.bayι p S t).app n ≫ (X.loc p S v).app n =
      ((X.test p n).X t).loc S v ≫ (X.waveι p v t).app n :=
  pool_map (X.locNet p S v) t n

instance (n) : Mono ((X.loc p S v).app n) :=
  pool_map_mono (X.locNet p S v) n (fun t =>
    inferInstanceAs (Mono (((X.test p n).X t).loc S v)))

def jetNet : X.foamNet p v k ⟶ X.waveNet p v where
  app t :=
    { app := fun n => (((X.test p n).X t).band v).jetι k
      naturality := fun _ _ f => ((((X.fluid p t).map f).localMap v).jetι_mapL
        (((X.strict p t).fits f v).refl k)).symm }
  naturality _ _ f := NatTrans.ext <| funext fun n =>
    ((((X.test p n).inc (leOfHom f)).localMap v).jetι_mapL _).symm

abbrev submerge : X.reef p v ⟶ X.wave p v :=
  poolMap (X.jetNet p v 0)

@[reassoc] lemma reefι_submerge (t) (n) :
    (X.reefι p v t).app n ≫ (X.submerge p v).app n =
      (((X.test p n).X t).band v).jetι 0 ≫ (X.waveι p v t).app n :=
  pool_map (X.jetNet p v 0) t n

instance (n) : Mono ((X.submerge p v).app n) :=
  pool_map_mono (X.jetNet p v 0) n (fun t =>
    inferInstanceAs (Mono ((((X.test p n).X t).band v).jetι 0)))

def shingle (t d : ℝ) (n : ℕᵒᵖ) : Subobject ((X.wave p v).obj n) :=
  ((((X.test p n).X t).band v).depth d).push ((X.waveι p v t).app n)

variable {S} {T : Set (Place ℚ)} (h : S ⊆ T)

def bayGrowNet : X.bayNet p S ⟶ X.bayNet p T where
  app t :=
    { app := fun n => ((X.test p n).X t).enlarge h
      naturality := fun _ _ f => ((X.fluid p t).map f).mapM_enlarge _ h }
  naturality _ _ f := NatTrans.ext <| funext fun n =>
    ((X.test p n).inc (leOfHom f)).mapM_enlarge _ h

abbrev bayGrow (h : S ⊆ T) : X.bay p S ⟶ X.bay p T :=
  poolMap (X.bayGrowNet p h)

@[reassoc] lemma bayι_bayGrow (t) (n) :
    (X.bayι p S t).app n ≫ (X.bayGrow p h).app n =
      ((X.test p n).X t).enlarge h ≫ (X.bayι p T t).app n :=
  pool_map (X.bayGrowNet p h) t n

lemma bay_ext {S : Set (Place ℚ)} {n} {U : R.sat.RAb}
    {f g : (X.bay p S).obj n ⟶ U}
    (h : ∀ t, (X.bayι p S t).app n ≫ f = (X.bayι p S t).app n ≫ g) :
    f = g :=
  pool_ext _ h

lemma wave_ext {v : Place ℚ} {n} {U : R.sat.RAb}
    {f g : (X.wave p v).obj n ⟶ U}
    (h : ∀ t, (X.waveι p v t).app n ≫ f = (X.waveι p v t).app n ≫ g) :
    f = g :=
  pool_ext _ h

lemma reef_ext {v : Place ℚ} {n} {U : R.sat.RAb}
    {f g : (X.reef p v).obj n ⟶ U}
    (h : ∀ t, (X.reefι p v t).app n ≫ f = (X.reefι p v t).app n ≫ g) :
    f = g :=
  pool_ext _ h

@[reassoc] lemma bayGrow_loc (n) :
    (X.bayGrow p h).app n ≫ (X.loc p T v).app n = (X.loc p S v).app n := by
  refine bay_ext _ _ fun t => ?_
  rw [bayι_bayGrow_assoc, bayι_loc, bayι_loc, enlarge_loc_assoc]

abbrev portTest (n) : (X.test p n).Port (.infinite ()) :=
  (X.toXTide.push ((powerEval R p).obj n)).port

lemma waveι_arch (t) : IsIso (X.waveι p (.infinite ()) t) := by
  refine pool_iso _ (fun h n => ?_) t
  have := (Tide.port_inc_strict (X.portTest p n) h).isIso
  exact inferInstanceAs (IsIso ((Band.laurent _).map
    (((X.test p n).inc h).localMap (.infinite ()))))

namespace Buoyant

variable {X p v} (b : X.Buoyant p)
include b

lemma bayι_iso (hp : .finite p ∈ S) (t) : IsIso (X.bayι p S t) :=
  pool_iso _ (fun h n => (b n h).mero_iso hp) t

lemma waveι_iso (v) (t) : IsIso (X.waveι p v t) :=
  pool_iso _ (fun h n => (b n h).laur_iso v) t

lemma reefι_iso (e : v ≠ .finite p) (t) : IsIso (X.reefι p v t) :=
  pool_iso _ (fun h n => ((b n h).away e).jet_iso _) t

end Buoyant
end BSD.P4.Shore

end OAI.NumberTheory.BirchSwinnertonDyer
