module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geographic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Bridge for Survey geography and masks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

set_option autoImplicit false

open Common
open BSDSpec SAC Laurent
open TopologicalSpace

variable {S : Finset Nat.Primes}
variable {K : Type} [Field K] [NumberField K] [Places K]

theorem unram_iff : Unram S K ↔ FieldUnram ℚ K S := by
  constructor
  · intro h v hv
    exact (not_dvd_discr_iff_ramificationIdx K _).mp (h v.p hv) v rfl
  · intro h p hp
    apply (not_dvd_discr_iff_ramificationIdx K _).mpr
    rintro v rfl
    exact h v hp

theorem trivial_iff {g : G} : Laurent.Trivial S g ↔ g ∈ GalRam.subgroup ℚ S := by
  constructor
  · intro h
    rw [← GalRam.proj_ker]
    by_contra hne
    change GalS.proj ℚ S g ≠ 1 at hne
    obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isClosed_singleton (x := GalS.proj ℚ S g)).isOpen_compl hne.symm
    obtain ⟨L,_,_,_,A,i,u,e,-⟩ := GalRam.exists_extension U.toSubgroup U.isOpen
    have : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    subst A
    obtain ⟨t, ht⟩ := (GalAbs.mem_range_restrict i g).mpr
      (h L (unram_iff.mpr u) (GalAbs.embedding i))
    exact hU (e.le ⟨GalS.proj L S t, (GalRam.restrict_proj S i t).trans (congrArg _ ht)⟩) rfl
  · intro h L _ _ u j
    let := Places.canonical L
    exact (fieldUnram_iff_subgroup S j).mp (unram_iff.mp u) g h

/-! ## Transport of references

Given an embedding K → Qbar (presented by an embedding i of
closures, in the opposite direction) and a system r of reference
embeddings of the closure of K at all places of K, we get absolute
places above each place of K; all choices are realized.
-/

open P2 (AbsPlace PlaceOver)
open P2.PlaceOver
open GalAbs (embedding restrict)
open Ref

namespace Prolong

variable (i : Qbar →ₐ[ℚ] AlgebraicClosure K)
variable (r : Ref K) (w : BSD.Place K)

/-- Translator from reference of ℚ to chosen place above w. -/
def path := translator i (canon ℚ) r (w := w) rfl

def above : AbsPlace :=
  (path i r w • origin (w.below ℚ)).val

theorem above_abs (x) : (above i r w).abs (embedding i x) = w.abs x := by
  rw [above, val_smul, P2.AbsPlace.abs_smul, P2.AbsPlace.abs_origin, ← placeOver_abs]
  rw [path, placeOver_translator]

theorem loc_iff (g : GalAbs K) :
    g ∈ Set.range (r.loc w) ↔ restrict i g • above i r w = above i r w := by
  rw [above, ← val_smul, Subtype.val_inj, ← inv_smul_eq_iff, ← mul_smul, ← mul_smul,
    smul_origin_eq_iff]
  constructor
  · rintro ⟨τ,rfl⟩
    refine ⟨localRestrict rfl τ, ?_⟩
    rw [mul_assoc, path, translator_comm, inv_mul_cancel_left]
    rfl
  · rintro ⟨d,hd⟩
    rw [mul_assoc] at hd
    obtain ⟨τ,hτ,-⟩ := ((Above.fiber K _).mackey i (canon ℚ) r).lift
      g ⟨w,rfl⟩ d (inv_mul_eq_iff_eq_mul.mp hd.symm)
    exact ⟨τ,hτ⟩

theorem exists_move (u : AbsPlace) (hu : ∀ x, u.abs (embedding i x) = w.abs x) :
    ∃ g, restrict i g • above i r w = u := by
  let o := origin (w.below ℚ)
  have hh : u.base = w.below ℚ := Place.ext_abs fun x => by
    rw [← u.abs_base, ← w.abs_algebraMap, ← hu, AlgHom.commutes]
    simp
  obtain ⟨g, hg⟩ := P2.AbsPlace.exists_smul_eq (o.prop.trans hh.symm)
  subst u
  have hh : placeOver i (w.below ℚ) g = w := Place.ext_abs fun x => by
    rw [← hu, P2.AbsPlace.abs_smul, placeOver_abs]
    exact (P2.AbsPlace.abs_origin _ _).symm
  obtain ⟨a, d, rfl⟩ := (placeOver_eq_iff i r rfl g).mp hh
  refine ⟨a, ?_⟩
  rw [above, ← val_smul, ← mul_smul, ← val_smul _ o, mul_smul (_*_)]
  rw [loc_smul_origin]
  rfl

theorem above_surj (u : SPlace K S → AbsPlace)
    (hu : ∀ w x, (u w).abs (embedding i x) = w.val.abs x) :
    ∃ r, ∀ w, above i r w.val = u w := by
  choose g hg using fun w => exists_move i (canon K) _ (u w) (hu w)
  let f : Place K → GalAbs K := Function.extend Subtype.val g 1
  let r : Ref K := fun w => (canon K w).comp (f w).symm.toAlgHom
  refine ⟨r, fun w => ?_⟩
  have he : (canon K).transport r w.val = g w := by
    rw [← show f w.val = g w from Subtype.val_injective.extend_apply ..]
    apply transport_unique
    intro x
    exact congrArg _ ((f _).symm_apply_apply x)
  have hm : path i r w.val = restrict i (g w) * path i (canon K) w.val := by
    rw [← he, path, path, ← translator_transport, transport_self, mul_one]
  rw [← hg, above, hm, mul_smul, val_smul]
  rfl

end Prolong

/-! ## World -/

def here : SPlace K S ≃ Here S K :=
  places.subtypeEquiv <| by
    intro v
    cases v with
    | finite w =>
      have hw := at_finite w
      refine ⟨fun h => Or.inr ⟨w.p, h, hw⟩, ?_⟩
      rintro (a|⟨p,h,k⟩)
      · exact (hw.not_arch a).elim
      have : w.p = p := Subtype.ext (hw.unique k)
      exact (finite_mem_Splaces w).mpr (this ▸ h)
    | infinite w =>
      exact ⟨fun _ => Or.inl (at_infinite w), fun _ => trivial⟩

lemma base_here (v : SPlace K S) :
    base (here v).val = (v.val.below ℚ).abs :=
  base_places _

lemma base_here_rat (v : SPlace ℚ S) : base (here v).val = v.val.abs := rfl

lemma shift_absolute (x : AbsPlace) (g : G) :
    shift (absolute x) g = absolute (g • x) :=
  Subtype.ext <| DFunLike.ext _ _ fun t => (P2.AbsPlace.abs_smul g x t).symm

namespace Globe

variable {v : Place ℚ}

def star (v : Place ℚ) := absolute (origin v).val

lemma base_star (v : Place ℚ) : base (star v) = v.abs := by
  rw [star, base_absolute, (origin v).prop]

lemma shift_star (v : Place ℚ) (g : G) :
    shift (star v) g = absolute (g • origin v).val :=
  shift_absolute ..

theorem exists_zone (U : Zone (star v)) :
    ∃ s : Clopens (PlaceOver v), ∀ g : G, g • origin v ∈ s ↔ U.test g := by
  let f (g : G) := g • origin v
  have hc : Continuous f := continuous_id.smul continuous_const
  have q := hc.isClosedMap.isQuotientMap hc (MulAction.exists_smul_eq G _)
  let t := {g | U.test g}
  have e : f ⁻¹' (f '' t) = t := Set.Subset.antisymm (by
    rintro g ⟨h, hh, he⟩
    have he' : shift (star v) h = shift (star v) g := by
      rw [shift_star, shift_star]
      exact congrArg (fun x => absolute x.val) he
    exact (U.invariant he').mp hh) (Set.subset_preimage_image _ _)
  have k : IsClopen t :=
    ⟨isOpen_compl_iff.mp (U.lc {p | ¬ p}), U.lc {p | p}⟩
  refine ⟨⟨_, q.isClopen_preimage.mp (e.symm ▸ k)⟩, fun g => ?_⟩
  exact Set.ext_iff.mp e g

def area (U : Zone (star v)) : Clopens (PlaceOver v) := (exists_zone U).choose

lemma mem_area (U : Zone (star v)) (g : G) : g • origin v ∈ area U ↔ U.test g :=
  (exists_zone U).choose_spec g

def pin (U : Zone (star v)) : Pole :=
  (poles_surjective (P2.Pole.sector v (area U))).choose

lemma pin_spec (U : Zone (star v)) : poles (pin U) = P2.Pole.sector v (area U) :=
  (poles_surjective _).choose_spec

end Globe

open Globe

abbrev world (S : Finset Nat.Primes) : World S where
  V := SPlace ℚ S
  place := here
  ref v := star v.val
  base_ref v := (base_star _).trans (base_here_rat v).symm
  pin _ U := pin U
  onZone v U g := by
    classical
    rw [shift_star]
    change poles (pin U) (g • origin v.val).lab = _
    rw [pin_spec, P2.Pole.sector_lab]
    simp [mem_area, Set.indicator]
  offZone v U u := by
    obtain ⟨x,rfl⟩ := absolute.surjective u
    rw [base_absolute, base_star]
    intro h
    change poles (pin U) (.inl x) = _
    rw [pin_spec]
    apply P2.Pole.sector_off
    rintro ⟨_, hx, e⟩
    cases e
    exact h (congrArg (fun v : Place ℚ => (v.abs : ℚ → ℝ)) hx)
  tick v U := by
    rw [← poles_pin, pin_spec]
    intro z
    apply P2.Pole.sector_off
    rintro ⟨_, _, e⟩
    cases e
  nonneg v U := by
    rw [← poles_nonneg, pin_spec]
    exact P2.Pole.sector_nonneg _ _

section

variable {v : (world S).V}

def zone (U : Zone ((world S).ref v)) : Clopens (PlaceOver v.val) :=
  area U

theorem mem_zone (U : Zone ((world S).ref v)) (g : G) :
    g • origin v.val ∈ zone U ↔ U.test g :=
  mem_area U g

theorem zone_compl (U : Zone ((world S).ref v)) : zone (Uᶜ) = (zone U)ᶜ := by
  apply SetLike.ext
  intro x
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G (origin v.val) x
  change _ ↔ g • origin v.val ∉ zone U
  rw [mem_zone, mem_zone]
  rfl

theorem zone_top : zone (v := v) ⊤ = ⊤ := by
  apply SetLike.ext
  intro x
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G (origin v.val) x
  rw [mem_zone]
  exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem pin_eq (U : Zone ((world S).ref v)) :
    poles ((world S).pin v U) = P2.Pole.sector v.val (zone U) :=
  pin_spec U

theorem pin_top_eq :
    poles ((world S).pin v ⊤) = P2.Pole.atBase v.val := by
  rw [pin_eq, zone_top, P2.Pole.sector_top]

end

/-! ## Nation -/

open Prolong

section

variable (i : Qbar →ₐ[ℚ] AlgebraicClosure K)
  (h : FieldUnram ℚ K S) (r : Ref K)

def survey (S : Finset Nat.Primes) (i : Qbar →ₐ[ℚ] AlgebraicClosure K)
    (r : Ref K) : Survey S K where
  j := embedding i
  ref v := absolute (above i r (here.symm v).val)
  extends_ref w x := by
    obtain ⟨w,rfl⟩ := here.surjective w
    rw [here.symm_apply_apply]
    exact above_abs ..

lemma survey_ref (w : SPlace K S) :
    (survey S i r).ref (here w) = absolute (above i r w.val) := by
  dsimp only [survey]
  rw [here.symm_apply_apply]

lemma survey_exists (s : Survey S K) :
    ∃ i r, survey S i r = s := by
  obtain ⟨j,ref,he⟩ := s
  obtain ⟨i,rfl⟩ := GalAbs.embedding_surjective j
  have hu (w : SPlace K S) (x) :
      (absolute.symm (ref (here w))).abs (embedding i x) = w.val.abs x := by
    change (absolute (absolute.symm _)).val _ = _
    rw [absolute.apply_symm_apply]
    exact he _ _
  obtain ⟨r,hr⟩ := above_surj i _ hu
  have e : (survey S i r).ref = ref := funext fun v => by
    obtain ⟨w,rfl⟩ := here.surjective v
    rw [survey_ref, hr, absolute.apply_symm_apply]
  subst ref
  exact ⟨i,r,rfl⟩

omit [Places K] in
lemma survey_nonempty : Nonempty (Survey S K) :=
  letI := Places.canonical K
  ⟨survey S (GalAbs.lift ℚ K) (canon K)⟩

abbrev nation
    (i : Qbar →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) : Nation (world S) K where
  survey := survey S i r
  V := SPlace K S
  place := here
  down := SPlace.below ℚ
  below w := base_here w
  H := ⟨GalAbs K⟩
  Q := ⟨GalS K S⟩
  D w := ⟨GalAbs w.val.Completion⟩
  emb := restrict i
  emb_inj := GalAbs.restrict_injective i
  emb_range := GalAbs.mem_range_restrict i
  proj := GalS.proj K S
  proj_surj := GalRam.proj_surjective K S
  proj_ker g := by
    rw [trivial_iff, ← GalRam.proj_ker]
    change _ ↔ GalRam.proj ℚ S (restrict i g) = 1
    rw [← GalRam.restrict_proj S i, map_eq_one_iff _ (GalRam.restrict_injective i h)]
  loc w := r.loc w.val
  loc_inj w := loc_injective_of_canon r w.val w.val.loc_injective
  loc_range w g := by
    rw [survey_ref, shift_absolute, absolute.injective.eq_iff]
    exact loc_iff ..

lemma nation_exists (s : Survey S K) :
    ∃ i r, (nation i h r).survey = s := survey_exists s

variable {F : Finset ℝ} {x : Paint}

open Raw.Geo (inverse restrict_inverse)

theorem global_iff {g : ℝ → GalS K S} :
    (nation i h r).Global F x g ↔ (Raw.geographic i h r).glob.Tags F x g := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, trivial, fun j hj => ?_⟩
    obtain ⟨t,ht,he⟩ := hu j hj
    refine ⟨⟨t,ht⟩, Eq.trans ?_ he⟩
    exact congrArg (GalS.proj K S) (GalAbs.restrict_injective i
      ((restrict_inverse i _).trans ht.symm))
  · rintro ⟨u,-,hu⟩
    refine ⟨u, fun j hj => ?_⟩
    obtain ⟨ht,he⟩ := hu j hj
    exact ⟨inverse i ⟨_,ht⟩, restrict_inverse i _, he⟩

theorem local_iff {w : SPlace K S} {g : ℝ → GalAbs K} :
    (nation i h r).Local w F x g ↔ ((Raw.geographic i h r).laur w.val).Tags F x g := by
  apply exists_congr
  intro u
  apply and_congr
  · change shift ((survey S i r).ref (here w)) u = star (w.val.below ℚ) ↔ _
    rw [survey_ref, shift_absolute, Globe.star, absolute.injective.eq_iff, above, ← val_smul,
      Subtype.val_inj, ← mul_smul, smul_origin_eq_iff]
    rfl
  · refine forall₂_congr fun j _ => ⟨fun e => ⟨⟨g j,e⟩, ?_⟩, ?_⟩
    · exact GalAbs.restrict_injective i ((restrict_inverse i _).trans e.symm)
    · rintro ⟨ht,he⟩
      rw [← he]
      exact restrict_inverse i _

end

/-! ## Modes and stars -/

abbrev node : Mode (world S) → Raw.Node
  | .glob => .glob S
  | .laur v => .laur v.val

variable {m : Mode (world S)} {F : Finset ℝ}

theorem agree_iff {a b : G} : m.Agree a b ↔ (node m).Agree a b := by
  cases m with
  | glob => exact trivial_iff
  | laur => exact Raw.Node.Agree.laur_iff.symm

theorem dec_iff {g : G} : m.Dec g ↔ g ∈ (node m).dec := by
  cases m with
  | glob => rfl
  | laur v =>
    change shift (star v.val) g = star _ ↔ _
    rw [shift_star, Globe.star, absolute.injective.eq_iff,
      Subtype.val_inj, smul_origin_eq_iff]
    rfl

theorem rel_iff {x y : Paint} : m.Rel F x y ↔ (node m).Rel F x y := by
  simp only [Mode.Rel, agree_iff, dec_iff, Raw.Node.Rel]

variable {X : Type*}

theorem label_iff {f : Paint → X} : m.Label F f ↔ (node m).Label F f :=
  ⟨fun h => ⟨h.lc, fun k => h.eq_of (rel_iff.mpr k)⟩,
   fun h => ⟨h.lc, fun k => h.eq_of (rel_iff.mp k)⟩⟩

theorem hue_iff {f : G → X} : m.Hue f ↔ (node m).Hue f :=
  ⟨fun h => ⟨h.lc, fun k => h.eq_of (agree_iff.mpr k)⟩,
   fun h => ⟨h.lc, fun k => h.eq_of (agree_iff.mp k)⟩⟩

open Stars
variable {I : Finset ℝ} {a b : Laurent.Shape I}

abbrev spokes (a : Laurent.Shape I) : Raw.Spokes where
  face := a.face
  root := a.root
  root_mem := a.root_mem
  wind i g := {
    toFun := a.wind i g
    nonneg' := fun t => a.nonneg i (t,g)
    smooth' := (seams (a.seam i)).smooth.contDiff g
    compact' := by
      obtain ⟨M,h⟩ := a.compact i
      exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc <| fun t ht =>
        abs_le.mp (h t g ht)
  }

theorem spokes_le : spokes a ≤ spokes b ↔ a ≤ b :=
  ⟨fun h => ⟨h.1, fun t d x => @h.2 ⟨t,d,x⟩⟩,
    fun h => ⟨h.1, fun z => h.2 z.t z.a z.g⟩⟩

lemma window_inj : Function.Injective Window.toFun := fun _ _ => Window.ext

theorem good_iff {x : Paint} : a.Good x ↔ Raw.Good (spokes a) x :=
  forall₂_congr fun i _ => window_inj.ne_iff (x := (spokes a).wind i (x i * (x a.root)⁻¹)) (y := 0)

lemma spoke_lc (a : Laurent.Shape I) (i) : IsLocallyConstant ((spokes a).wind i) := by
  obtain ⟨L,hL⟩ := (a.seam i).level
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [L.continuous_res.continuousAt.eventually
    (show Filter.Eventually (· = L.res g) _ by simp [nhds_discrete])] with g' hg
  apply window_inj
  funext t
  exact @hL ⟨t,g'⟩ ⟨t,g⟩ (congrArg (P2.TimeType.mk t) hg)

lemma hue_wind {i} : m.Hue (a.wind i) ↔ (node m).Hue ((spokes a).wind i) := by
  rw [hue_iff]
  exact ⟨fun h => ⟨spoke_lc a i, fun e => window_inj (h.eq_of e)⟩,
    fun h => h.map Window.toFun⟩

theorem ok_iff {L : Set ℝ} (live : ↑I ⊆ L) :
    m.Ok a ↔ (node m).Ok L (spokes a) := by
  have s : ↑a.face ⊆ L := (Finset.coe_subset.mpr a.sub).trans live
  cases m with
  | glob =>
    exact ⟨fun h => ⟨⟨s, fun i => hue_wind.mp (h.1 i)⟩, h.2⟩,
      fun h => ⟨fun i => hue_wind.mpr (h.hue i), h.2⟩⟩
  | laur =>
    exact ⟨fun _ => ⟨s, fun i => Raw.Node.Hue.laur (spoke_lc a i)⟩,
      fun _ => trivial⟩

theorem spoke_seam (a : Laurent.Shape I) (i) :
    seams (a.seam i) = ((spokes a).spoke i).seam := by
  have h : ((spokes a).spoke i).Valid := Raw.lc_level (spoke_lc a i)
  ext z
  exact (h.apply z).symm

theorem exists_spokes {L : Set ℝ} {s : Raw.Spokes}
    (ok : (node m).Ok L s) (sub : s.face ⊆ I) :
    ∃ a : Laurent.Shape I, spokes a = s := by
  choose w e using fun i => seams_surjective (s.spoke i).seam
  let a : Laurent.Shape I := {
    face := s.face
    sub := sub
    root := s.root
    root_mem := s.root_mem
    seam := w
    compact i := by
      rw [← seams_compact, e]
      exact (s.spoke i).compact
    nonneg i := by
      rw [← seams_nonneg, e]
      exact (s.spoke i).seam_nonneg
  }
  refine ⟨a, Aster.ext rfl rfl ?_⟩
  funext i g
  apply window_inj
  funext t
  have h : (s.spoke i).Valid := Raw.lc_level (ok.hue i).lc
  change seams (w i) ⟨t,g⟩ = _
  rw [e]
  exact h.apply _

theorem spokes_injective : Function.Injective (spokes (I := I)) := by
  intro a b e
  have hf : a.face = b.face := congrArg Aster.face e
  have hr : a.root = b.root := congrArg Aster.root e
  have hs : a.seam = b.seam := funext fun i => seams_injective (by rw [spoke_seam, spoke_seam, e])
  cases a; cases b; cases hf; cases hr; cases hs
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
