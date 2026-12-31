module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Delivery of a mist dispatch

`deliver` extends the carrier on PP using density. Density is
elementary here because in almost every year every object is a
subquotient of a beacon wire; lifting this presentation uses
all variable inventories (`Straws`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist

open Filter LatticeModifications Icarus WireSys
open scoped Ac ENNReal _root_.Topology

variable {I J : Type} {K : Ac.{0}} [Tensor K]
variable {U : UFrame I} {V : UFrame J}

variable {S : Beacon K U} {T : Beacon K V} {b : U.Branch V} {θ : Dispatch S T b}
variable {X : Straws I K}

private theorem combine {A : Type*} [TopologicalSpace A]
    (b : U.Branch V) {x : A} {f : I → A} (g : I → J → A)
    (ho : Tendsto f U.f (𝓝 x))
    (hi : ∀ᶠ i in U.f, Tendsto (g i) (b.over i).f (𝓝 (f i))) :
    Tendsto (fun j => g (b.base j) j) V.f (𝓝 x) := by
  intro s hs
  change ∀ᶠ j in V.f, g (b.base j) j ∈ s
  apply b.eventually_iff.mpr
  have hx : ∀ᶠ i in U.f, s ∈ 𝓝 (f i) := ho.eventually (eventually_mem_nhds_iff.mpr hs)
  filter_upwards [hx, hi] with i hs hi
  filter_upwards [hi hs, b.back i] with j hj e
  rwa [e]

namespace Beacon
variable (S)

private theorem bill (i) {A : K} (x y : Sb (S.f i A)) :
    (S.plan.weight i).eGap x y =
      ENNReal.ofReal (S.stipend i * gap ((S.p i).tag x) ((S.p i).tag y)) := by
  rw [Porthole.gap_tag, stipend, mul_assoc, mul_div_cancel₀ _ (S.p i).pos.ne',
      ENNReal.ofReal_mul (S.bulk.nonneg i)]
  exact (congrArg (ENNReal.ofReal (S.bulk.factor i) * ·)
    ((len _).en_eGap x y) :)

variable [Serre.Available.{0}]

private theorem tendsto_bill (x y : S.Cuts X) :
    Tendsto (fun i => ENNReal.ofReal
      (S.stipend i * gap ((S.p i).tag (x i)) ((S.p i).tag (y i)))) U.f
        (𝓝 ((elen _).eGap (S.fuse x) (S.fuse y))) :=
  (S.plan.transfers.eGap (S.send X) x y).congr' (.of_forall fun i => S.bill i (x i) (y i))

end Beacon

variable [Serre.Available.{0}]

namespace Valid

variable (hv : Valid θ)
variable {x x' : S.Cuts X} {y y' : T.Cuts (cull b K X)}
include hv

theorem isometry (t : Tracks θ x y) (t' : Tracks θ x' y') :
    (elen _).eGap (T.fuse y) (T.fuse y') = (elen _).eGap (S.fuse x) (S.fuse x') := by
  refine tendsto_nhds_unique (T.tendsto_bill y y') ?_
  obtain ⟨w,rfl,h⟩ := t
  obtain ⟨w',rfl,h'⟩ := t'
  refine combine b (fun i j => ENNReal.ofReal
      (T.stipend j * gap ((T.p j).tag (w i j)) ((T.p j).tag (w' i j))))
    (S.tendsto_bill x x') ?_
  filter_upwards [h,h',θ.valid,hv.stip] with i u v hi hs
  exact ENNReal.tendsto_ofReal (hs.mul (hi.tendsto_gap u v))

theorem fuse_le_iff (t : Tracks θ x y) (t' : Tracks θ x' y') :
    T.fuse y ≤ T.fuse y' ↔ S.fuse x ≤ S.fuse x' := by
  rw [← (elen_faithful T.world).eGap_eq_zero, ← (elen_faithful S.world).eGap_eq_zero, hv.isometry t t']

theorem fuse_eq_iff (t : Tracks θ x y) (t' : Tracks θ x' y') :
    T.fuse y = T.fuse y' ↔ S.fuse x = S.fuse x' := by
  rw [le_antisymm_iff, hv.fuse_le_iff t t', hv.fuse_le_iff t' t, ← le_antisymm_iff]

-- Keep the validity argument here to have a single scope for access to ship.
omit hv in
theorem descends (_hv : Valid θ) (s : Sb (S.send X)) :
    ∃ v, ∃ (x : S.Cuts X) (y : T.Cuts (cull b K X)),
      Tracks θ x y ∧ S.fuse x = s ∧ T.fuse y = v := by
  obtain ⟨x,hx⟩ := S.plan.sub_surjective (S.send X) s
  obtain ⟨y,hy⟩ := θ.lifts (X := X) x
  exact ⟨_,x,y,hy,hx,rfl⟩

def ship (s : Sb (S.send X)) : Sb (T.send (cull b K X)) :=
  (hv.descends s).choose

theorem tracks_ship (s : Sb (S.send X)) :
    ∃ (x : S.Cuts X) (y : T.Cuts (cull b K X)),
      Tracks θ x y ∧ S.fuse x = s ∧ T.fuse y = hv.ship s :=
  (hv.descends s).choose_spec

theorem ship_fuse (t : Tracks θ x y) :
    hv.ship (S.fuse x) = T.fuse y := by
  obtain ⟨_,_,t',hx,hy⟩ := hv.tracks_ship (S.fuse x)
  exact hy.symm.trans ((hv.fuse_eq_iff t' t).mpr hx)

theorem ship_defect (s u : Sb (S.send X)) :
    (elen _).eGap (hv.ship s) (hv.ship u) = (elen _).eGap s u := by
  obtain ⟨_,_,t,rfl,_⟩ := hv.tracks_ship s
  obtain ⟨_,_,t',rfl,_⟩ := hv.tracks_ship u
  rw [hv.ship_fuse t,hv.ship_fuse t']
  exact hv.isometry t t'

end Valid

namespace Beacon
variable (S) {Y : Straws I K}

theorem fuse_top (X) : S.fuse (⊤ : S.Cuts X) = ⊤ := S.plan.sub_top (S.send X)

theorem fuse_bot (X) : S.fuse (⊥ : S.Cuts X) = ⊥ := S.plan.sub_bot (S.send X)

theorem fuse_inf (x x' : S.Cuts X) : S.fuse (x ⊓ x') = S.fuse x ⊓ S.fuse x' :=
  S.plan.sub_inf (S.send X) x x'

theorem fuse_sup (x x' : S.Cuts X) : S.fuse (x ⊔ x') = S.fuse x ⊔ S.fuse x' :=
  S.plan.sub_sup (S.send X) x x'

theorem fuse_push (f : Mor X Y) (x : S.Cuts X) :
    S.fuse (S.push f x) = (S.send.map f).push (S.fuse x) :=
  S.plan.sub_push (S.send X) (S.send Y) (fun i => (S.f i).map ((Ac.eval _ i).map f)) x

theorem fuse_pull (f : Mor Y X) (x : S.Cuts X) :
    S.fuse (S.pull f x) = (S.send.map f).pull (S.fuse x) :=
  S.plan.sub_pull (S.send Y) (S.send X) (fun i => (S.f i).map ((Ac.eval _ i).map f)) x

end Beacon

namespace Valid
variable (hv : Valid θ) {Y : Straws I K}

theorem ship_top (X) : hv.ship (⊤ : Sb (S.send X)) = ⊤ := by
  rw [← S.fuse_top X,hv.ship_fuse (θ.top X),T.fuse_top]

theorem ship_bot (X) : hv.ship (⊥ : Sb (S.send X)) = ⊥ := by
  rw [← S.fuse_bot X,hv.ship_fuse (θ.bot X),T.fuse_bot]

theorem ship_inf (s u : Sb (S.send X)) :
    hv.ship (s ⊓ u) = hv.ship s ⊓ hv.ship u := by
  obtain ⟨_,_,t,rfl,_⟩ := hv.tracks_ship s
  obtain ⟨_,_,t',rfl,_⟩ := hv.tracks_ship u
  rw [← S.fuse_inf, hv.ship_fuse (θ.inf t t'), hv.ship_fuse t, hv.ship_fuse t', T.fuse_inf]

theorem ship_sup (s u : Sb (S.send X)) :
    hv.ship (s ⊔ u) = hv.ship s ⊔ hv.ship u := by
  obtain ⟨_,_,t,rfl,_⟩ := hv.tracks_ship s
  obtain ⟨_,_,t',rfl,_⟩ := hv.tracks_ship u
  rw [← S.fuse_sup, hv.ship_fuse (θ.sup t t'), hv.ship_fuse t, hv.ship_fuse t', T.fuse_sup]

theorem ship_push (f : Mor X Y) (s : Sb (S.send X)) :
    hv.ship ((S.send.map f).push s) =
      (T.send.map ((cull b K).map f)).push (hv.ship s) := by
  obtain ⟨_,_,t,rfl,_⟩ := hv.tracks_ship s
  rw [← S.fuse_push, hv.ship_fuse (θ.push f t), hv.ship_fuse t, T.fuse_push]

theorem ship_pull (f : Mor Y X) (s : Sb (S.send X)) :
    hv.ship ((S.send.map f).pull s) =
      (T.send.map ((cull b K).map f)).pull (hv.ship s) := by
  obtain ⟨_,_,t,rfl,_⟩ := hv.tracks_ship s
  rw [← S.fuse_pull, hv.ship_fuse (θ.pull f t), hv.ship_fuse t, T.fuse_pull]

def carrier : S.send.pp.Hom ((cull b K).seq T.send).pp where
  app := hv.ship
  app_top := hv.ship_top _
  app_bot := hv.ship_bot _
  app_inf := hv.ship_inf
  app_sup := hv.ship_sup
  app_map := hv.ship_push
  app_pre := hv.ship_pull

end Valid

theorem Beacon.dense (S : Beacon K U)
    (hs : ∀ᶠ i in U.f, (S.f i).SubquotDense) :
    S.send.SubquotDense := by
  intro W
  let Y := W.rep
  have hx (i) : ∃ (A : K) (Z : (S.c i).H.C) (f : Mor Z (S.f i A)) (k : Mor Z (Y i)),
      (S.f i).SubquotDense → f.Monic ∧ k.Epic := by
    by_cases hi : (S.f i).SubquotDense
    · obtain ⟨A,Z,f,k,u⟩ := hi (Y i)
      exact ⟨A,Z,f,k,fun _ => u⟩
    · exact ⟨0,0,0,0,fun h => (hi h).elim⟩
  choose A Z f k h using hx
  let V := S.bulk.obj Z
  exact ⟨A,V,S.plan.map V (S.send A) f,S.plan.map V W k,
    S.plan.map_monic V (S.send A) (hs.mono (fun i hi => (h i hi).1)),
    S.plan.map_epic V W (hs.mono (fun i hi => (h i hi).2))⟩

omit [Serre.Available] in
private theorem span {C : Ac} [Abel C] [EMeasured C] {Y Z W : C}
    {i : Mor Z Y} {p : Mor Z W} (hi : i.Monic) (hp : p.Epic) :
    elen _ W = (elen _).eGap i.range (i.push p.ker) := by
  rw [Length.eGap_eq_sb, ← Mor.range_seq]
  let k := i ≫ₐ (i.push p.ker).proj
  have e : p.ker = k.ker := by
    rw [Mor.ker_seq, Sb.ker_proj, hi.pull_push]
  exact (elen C).iso ((hp.iso k.ker.proj_epic (by rw [Sb.ker_proj]; exact e)).trans k.quotKerIsoRange)

variable [HasDenseExtensions.{0}]

public theorem deliver (θ : Dispatch S T b) (hv : Valid θ) : Nonempty (Link θ) := by
  have ds := S.dense hv.spans
  obtain ⟨α,hα,η,e⟩ := ds.exists_extension hv.carrier
  change ∀ {X} (s : Sb (S.send X)), (η.app X).hom.push (α.sub s) = hv.ship s at e
  refine ⟨⟨α,hα,?_,η,fun t => (e _).trans (hv.ship_fuse t)⟩⟩
  intro W
  obtain ⟨A,Z,i,p,hi,hp⟩ := ds W
  let i' := α.map i ≫ₐ (η.app A).hom
  let p' := α.map p
  have hi' : i'.Monic := (hα.map_monic hi).seq (η.app A).hom_monic
  have hp' : p'.Epic := hα.map_epic hp
  rw [span hi hp, span hi' hp',
      ← hv.ship_defect, ← e, ← e, hα.sub_range, hα.sub_push, hα.sub_ker]
  rw [Mor.range_seq, Mor.seq_push]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
