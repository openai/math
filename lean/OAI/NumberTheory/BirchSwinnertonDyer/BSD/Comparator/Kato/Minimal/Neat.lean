module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Statement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eventual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTHighExcision
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Module

/-!
# Neat pairs

Representatives for étale classes on a fixed support.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function
open Common P6.Length Cabinet
open BirchSwinnertonDyer.BSDSpec.Kato (Shelf Γ)
open Nat (Primes)

variable {S : Finset Primes} {R : Type} [CommRing R] {p : Primes}

@[expose] public section
variable (M : CRep R (GalS ℚ S))

abbrev generic := M.res (GalS.proj ℚ S)

abbrev Eto (s : Shelf p) := Et s (generic M) 2

abbrev infla (i : ℕ) : M.Cochain i →ₗ[R] (generic M).Cochain i :=
  CRep.mapCochain (GalS.proj ℚ S) (𝟙 _) i

theorem infla_d (i : ℕ) (c : M.Cochain i) :
    (generic M).d i (infla M i c) = infla M (i+1) (M.d i c) :=
  CRep.d_map ..

theorem injective_infla (i : ℕ) : Injective (infla M i) := by
  intro x y h
  ext g
  choose a ha using fun j => GalRam.proj_surjective ℚ ↑S (g j)
  rw [← funext ha]
  exact DFunLike.congr_fun h a

abbrev here (q : Primes) (i : ℕ) : M.Cochain i →ₗ[R] (localAt M q).Cochain i :=
  CRep.mapCochain (GalS.loc S (.canon ℚ) (.finite (ratPlace q))) (𝟙 _) i

theorem here_d (q : Primes) (i : ℕ) (c : M.Cochain i) :
    (localAt M q).d i (here M q i c) = here M q (i+1) (M.d i c) :=
  CRep.d_map ..

variable {q : Primes}

def White {A : Type} [TopologicalSpace A] (b : C(Fin 1 → GroupAt q, A)) : Prop :=
  ∀ g ∈ inertia q, b (fun _ => g) = b (fun _ => 1)

theorem White.sub {A : Type} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
    {b b' : C(Fin 1 → GroupAt q, A)}
    (h : White b) (h' : White b') : White (b - b') := by
  intro g hg
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, h g hg, h' g hg]

theorem inertia_triv (hq : q ∉ S) (g) (hg : g ∈ inertia q) (x : M) :
    (localAt M q).ρ g x = x := by
  have e : GalS.loc S (.canon ℚ) (.finite (ratPlace q)) g = 1 :=
    GalRam.inertia_le_ker_loc _ _ hq hg
  change M.ρ (GalS.loc S (.canon ℚ) (.finite (ratPlace q)) g) x = x
  rw [e, map_one]
  rfl

theorem white_here (hq : q ∉ S) (c : M.Cochain 1) :
    White (here M q 1 c) := by
  intro g hg
  let u := GalS.loc S (.canon ℚ) (.finite (ratPlace q))
  change c (fun _ => u g) = c (fun _ => u 1)
  have e : u g = 1 := GalRam.inertia_le_ker_loc _ _ hq hg
  rw [e, map_one]

abbrev Entries := M.Cochain 2 × ((q : Primes) → (localAt M q).Cochain 1)

def Neat (p : Primes) (M : CRep R (GalS ℚ S)) : Submodule R (Entries M) where
  carrier := {x | M.d 2 x.1 = 0 ∧
    (∀ q, q ≠ p → (localAt M q).d 1 (x.2 q) = here M q 2 x.1) ∧
    ∀ q, q ∉ S → White (x.2 q)}
  zero_mem' := ⟨map_zero _, fun _ _ => by simp, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨dx,bx,wx⟩ ⟨dy,by',wy⟩
    refine ⟨by rw [Prod.fst_add, map_add, dx, dy, add_zero], fun q h => ?_,
      fun q h g hg => ?_⟩
    · rw [Prod.snd_add, Pi.add_apply, map_add, bx q h, by' q h, Prod.fst_add, map_add]
    · rw [Prod.snd_add, Pi.add_apply, ContinuousMap.add_apply, ContinuousMap.add_apply,
        wx q h g hg, wy q h g hg]
  smul_mem' := by
    rintro r x ⟨dx,bx,wx⟩
    refine ⟨by rw [Prod.smul_fst,map_smul,dx,smul_zero], fun q h => ?_,fun q h g hg => ?_⟩
    · rw [Prod.smul_snd, Pi.smul_apply, map_smul, bx q h, Prod.smul_fst,map_smul]
    · rw [Prod.smul_snd, Pi.smul_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        wx q h g hg]

variable {M}

/-- Interpret a neat pair on the absolute group. -/
def raw : Neat p M →ₗ[R] Pairs p (generic M) where
  toFun x := ⟨(infla M 2 x.val.1,x.val.2),
    by rw [infla_d,x.property.1,map_zero],
    fun q h => x.property.2.1 q h,
    Filter.mem_of_superset (Filter.mem_cofinite.mpr
      (show ((S : Set Primes)ᶜ)ᶜ.Finite from by simp))
      (fun q h => x.property.2.2 q h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {s : Shelf p}

def stamp [Finite M] [DiscreteTopology M]
    (r : Reading R s) : Neat p M →ₗ[R] Eto M s :=
  (r.two (generic M)).comp raw

/-- Principal neat pair from a cochain. -/
def principal (p : Primes) (c : M.Cochain 1) : Neat p M :=
  ⟨(M.d 1 c,fun q => here M q 1 c),
    CRep.d_sq _, fun _ _ => here_d .., fun _ h => white_here _ h c⟩

theorem stamp_principal [Finite M] [DiscreteTopology M]
    (r : Reading R s) (c : M.Cochain 1) :
    stamp r (principal p c) = 0 := by
  apply (r.two_zero _).mpr
  refine ⟨infla M 1 c, infla_d M 1 c, fun q _ => ⟨0, fun g _ => ?_⟩⟩
  rw [map_zero, sub_self, sub_eq_zero]
  rfl

variable {N : CRep R (GalS ℚ S)} (f : M ⟶ N)

abbrev etoMap (s : Shelf p) (f : M ⟶ N) : Eto M s →ₗ[R] Eto N s :=
  transfer s 2 (f.res (GalS.proj ℚ S))

abbrev hand {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : CRep R G} (f : X ⟶ Y) :=
  CRep.mapCochain (ContinuousMonoidHom.id _) (M := X) f

abbrev localMap (f : M ⟶ N) (q : Primes) : localAt M q ⟶ localAt N q :=
  f.res _

def neatMap (x : Neat p M) : Neat p N :=
  ⟨(hand f 2 x.val.1,fun q => hand (localMap f q) 1 (x.val.2 q)),
    by rw [CRep.d_map,x.property.1,map_zero],
    fun q h => by rw [CRep.d_map,x.property.2.1 q h]; rfl,
    fun q h g hg => congrArg f (x.property.2.2 q h g hg)⟩

theorem stamp_map [Finite M] [DiscreteTopology M] [Finite N] [DiscreteTopology N]
    (r : Reading R s) (x : Neat p M) :
    stamp r (neatMap f x) = etoMap s f (stamp r x) :=
  (r.two_transfer (f.res _) (raw x)).symm

open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

theorem minimal_mem (x : M.H 2) :
    x ∈ minimal p M ↔ ∀ q : Away p S, restriction M q 2 x = 0 :=
  funext_iff

theorem restriction_map (x : M.H 2) (q : Primes) :
    restriction N q 2 (f.H 2 x) = (localMap f q).H 2 (restriction M q 2 x) := by
  let v := Place.finite (ratPlace q)
  change homologyMap (N.locAt (.canon ℚ) v) 2 (homologyMap f.cochains 2 x) =
    homologyMap (localMap f q).cochains 2 (homologyMap (M.locAt (.canon ℚ) v) 2 x)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← homologyMap_comp, ← homologyMap_comp]
  rfl

def minimalMap : minimal p M →ₗ[R] minimal p N :=
  (f.H 2).hom.restrict (fun x hx => (minimal_mem _).mpr fun q => by
    rw [restriction_map,(minimal_mem x).mp hx q,map_zero])

theorem minimal_cls (w : M.Cochain 2) (dw : M.d 2 w = 0) :
    M.cochains.cls 2 w dw ∈ minimal p M ↔
    ∀ q : Away p S, ∃ b, (localAt M q).d 1 b = here M q 2 w := by
  rw [minimal_mem]
  refine forall_congr' fun q => ?_
  change homologyMap (M.locAt (.canon ℚ) _) 2 _ = 0 ↔ _
  rw [homologyMap_cls,cls_eq_zero_iff]
  rfl

/-- Galois class associated to a neat pair. -/
def file : Neat p M →ₗ[R] minimal p M where
  toFun x := ⟨M.cochains.cls 2 x.val.1 x.property.1,
    (minimal_cls ..).mpr fun q => ⟨_,x.property.2.1 q q.property.2⟩⟩
  map_add' _ _ := Subtype.ext (M.cochains.cls_add ..)
  map_smul' _ _ := Subtype.ext (M.cochains.cls_smul ..)

theorem file_zero (x : Neat p M) :
    file x = 0 ↔ ∃ c, M.d 1 c = x.val.1 :=
  Subtype.ext_iff.trans (M.cochains.cls_eq_zero_iff ..)

theorem file_map (x : Neat p M) :
    file (neatMap f x) = minimalMap f (file x) :=
  Subtype.ext (homologyMap_cls f.cochains ..).symm


local notation "π" => GalS.proj ℚ S

/-- Factorization criterion: the fibers form a multiplicative congruence. -/
private theorem factor {A : Type} [TopologicalSpace A] [T2Space A]
    (k : Γ → A) (hc : Continuous k)
    (hm : ∀ ⦃g g' h h'⦄, k g = k g' → k h = k h' → k (g*h) = k (g'*h'))
    (hi : ∀ q, q ∉ S → ∀ g ∈ inertia q, k (loc q g) = k 1) :
    FactorsThrough k π := by
  let H : Subgroup Γ :=
    { carrier := {g | k g = k 1}
      one_mem' := rfl
      mul_mem' := fun {g h} eg eh => (hm eg eh).trans (congrArg k (one_mul 1))
      inv_mem' := by
        intro g eg
        change k g⁻¹ = _
        simpa using (hm (g := g⁻¹) rfl eg).symm }
  have : H.Normal := ⟨by
    intro g eg h
    change k (h*g*h⁻¹) = k 1
    calc
      _ = k (h*1*h⁻¹) := hm (hm rfl eg) rfl
      _ = _ := by simp⟩
  have le : (π).ker ≤ H := by
    rw [GalRam.proj_ker]
    apply GalRam.subgroup_le (isClosed_eq hc continuous_const)
    rintro v hv _ ⟨g,hg,rfl⟩
    exact hi v.p hv g hg
  intro g h e
  have t : k (g*h⁻¹) = k 1 :=
    le (show π (g*h⁻¹) = 1 by rw [map_mul, map_inv, e, mul_inv_cancel])
  simpa using hm t (rfl : k h = k h)

/-- A global cochain with inflated differential, white outside S, descends. -/
theorem descend [T2Space M] (c : (generic M).Cochain 1) (w : M.Cochain 2)
    (dc : (generic M).d 1 c = infla M 2 w)
    (hi : ∀ q, q ∉ S → ∀ g ∈ inertia q, c (fun _ => loc q g) = c (fun _ => 1)) :
    ∃ a, infla M 1 a = c := by
  let b : C(Γ,M) := ⟨fun g => c (fun _ => g),
    c.continuous.comp (show Continuous (fun g : Γ => fun _ : Fin 1 => g) by fun_prop)⟩
  have formula (g h : Γ) :
      b (g*h) = M.ρ (π g) (b h) + b g - w ![π g, π h] := by
    have d := CRep.d_one c ![g,h]
    rw [dc] at d
    change w (π ∘ ![g,h]) = M.ρ (π g) (b h) - b (g*h) + b g at d
    rw [show ![π g, π h] = π ∘ ![g,h] by ext i; fin_cases i <;> rfl, d]
    abel
  have fct : FactorsThrough (fun g => (π g, b g)) π := by
    apply factor (fun g => (π g, b g)) ((π).continuous.prodMk b.continuous)
    · intro g g' h h' e e'
      obtain ⟨pg,bg⟩ := Prod.mk.inj e
      obtain ⟨ph,bh⟩ := Prod.mk.inj e'
      rw [formula g h, formula g' h', map_mul,map_mul,pg,ph,bg,bh]
    · refine fun q h g hg => Prod.ext ?_ (hi q h g hg)
      change π _ = _
      rw [map_one]
      exact GalRam.inertia_le_ker_loc (.canon ℚ) (ratPlace q) h hg
  let pr := (π).toContinuousMap
  have hp : Topology.IsQuotientMap pr := GalRam.isQuotientMap_proj ..
  have fb : FactorsThrough b pr := fun _ _ h => (Prod.mk.inj (fct h)).2
  let y := hp.lift b fb
  refine ⟨⟨fun g => y (g 0), y.continuous.comp (continuous_apply 0)⟩, ?_⟩
  ext g
  calc
    _ = b (g 0) := DFunLike.congr_fun (hp.lift_comp b fb) (g 0)
    _ = c g := congrArg c (funext fun i => by fin_cases i; rfl)

theorem ker_stamp_le [Finite M] [DiscreteTopology M]
    (hp : p ∈ S) (r : Reading R s) :
    LinearMap.ker (stamp (M := M) r) ≤ LinearMap.ker file := by
  intro x hx
  obtain ⟨c,dc,hc⟩ := (r.two_zero (raw x)).mp hx
  obtain ⟨a,ha⟩ : ∃ a, infla M 1 a = c := by
    apply descend c x.val.1 dc
    intro q h g hg
    obtain ⟨t,ht⟩ := hc q (ne_of_mem_of_not_mem hp h).symm
    have e (i) (hi : i ∈ inertia q) :
        c (fun _ => loc q i) = x.val.2 q (fun _ => i) := by
      rw [← sub_eq_zero]
      exact (ht i hi).trans (sub_eq_zero.mpr (inertia_triv M h i hi t))
    erw [e g hg,x.property.2.2 q h g hg,← e 1 (one_mem _),map_one]
  exact (file_zero x).mpr ⟨a,injective_infla M 2 (by rw [← infla_d,ha]; exact dc)⟩

end

/-! ### Existence of neat representatives; lifting Galois classes -/

variable {q : Primes}
local notation "r" => Ref.canon ℚ
local notation "v" => ratPlace q

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open CochainComplex.mappingFiber in
theorem find
    {X Y Z W : CochainComplex (ModuleCat.{0} R) ℤ}
    {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {j : Z ⟶ W}
    {s : CommSq f g i j} (h : s.HCart)
    (z : Z.X 2) (b : W.X 1)
    (dz : Z.d 2 3 z = 0) (db : W.d 1 2 b = j.f 2 z) :
    ∃ (x : X.X 2) (y : Y.X 1) (c : Z.X 1) (t : W.X 0),
      z - Z.d 1 2 c = g.f 2 x ∧ b - j.f 1 c = i.f 1 y - W.d 0 1 t := by
  have : QuasiIso s.fiberMap := h
  have onto := (ModuleCat.epi_iff_surjective (homologyMap s.fiberMap 2)).mp inferInstance
  have dc : (mappingFiber j).d 2 3 (pair j 2 1 rfl z b) = 0 := by
    rw [d_pair j 2 3 1 rfl rfl,dz,db,sub_self,pair_zero_zero]
  obtain ⟨a,ha⟩ := onto ((mappingFiber j).cls 2 _ dc)
  obtain ⟨u,du,rfl⟩ := exists_cls _ _ a
  rw [homologyMap_cls,eq_comm,cls_eq_iff' _ 2 _ _ 1 rfl] at ha
  obtain ⟨l,dl⟩ := ha
  refine ⟨fst f 2 u, snd f 2 1 rfl u, fst j 1 l, snd j 1 0 rfl l, ?_, ?_⟩
  · rw [← fst_d,dl,map_sub,fst_pair,CommSq.fiberMap,fst_map_f,sub_sub_cancel]
  · have e := congrArg (snd j 2 1 rfl) dl
    rw [snd_d j 1 2 0 rfl rfl,map_sub,snd_pair,CommSq.fiberMap,snd_map_f] at e
    exact sub_eq_sub_iff_sub_eq_sub.mpr e.symm

variable (M : CRep R (GalS ℚ S)) {s : Shelf p}

theorem white_unram (hq : q ∉ S) (b : (M.unram r v).Cochain 1) :
    White (q:=q) ((M.unramInflate r v hq).f 1 b) := by
  intro g hg
  let a := localDegreeMap ℚ_[q]
  have e : a g = 1 := show g ∈ a.ker by rw [ker_localDegreeMap]; exact hg
  change b (fun _ => a g) = b (fun _ => a 1)
  rw [e,map_one]

theorem white_d (hq : q ∉ S) (t : (localAt M q).Cochain 0) :
    White ((localAt M q).d 0 t) := by
  intro g hg
  erw [CRep.d_zero,CRep.d_zero,inertia_triv M hq g hg,inertia_triv M hq 1 (one_mem _)]

variable [Finite M] [DiscreteTopology M]

theorem lift_outside (hq : q ∉ S) (w : M.Cochain 2) (dw : M.d 2 w = 0) :
    ∃ b, (localAt M q).d 1 b = here M q 2 w ∧ White b := by
  let f := M.unramAt r v
  let i := M.unramInflate r v hq
  have hz := d_f_zero f 2 w dw
  obtain ⟨b,hb⟩ := (cls_eq_zero_iff' _ 2 1 rfl _ hz).mp
    (((M.unram r v).subsingleton_H_zhat 2 (by decide)).allEq ..)
  refine ⟨i.f 1 b, (d_f_apply i 1 2 b).trans ?_,white_unram M hq b⟩
  rw [hb]
  change (M.unramAt r v ≫ M.unramInflate r v hq).f 2 w = _
  rw [CRep.unramAt_inflate]
  rfl

public theorem file_onto : Surjective (file (p:=p) (M:=M)) := by
  rintro ⟨a,ha⟩
  obtain ⟨w,dw,rfl⟩ := M.cochains.exists_cls 2 a
  have aux (q : Primes) :
      ∃ b, (q ≠ p → (localAt M q).d 1 b = here M q 2 w) ∧ (q ∉ S → White b) := by
    by_cases h : q ∈ S
    · by_cases e : q = p
      · exact ⟨0,fun ne => (ne e).elim, fun nh => (nh h).elim⟩
      · obtain ⟨b,hb⟩ := (minimal_cls ..).mp ha ⟨q,h,e⟩
        exact ⟨b,fun _ => hb, fun nh => (nh h).elim⟩
    · obtain ⟨b,hb,wb⟩ := lift_outside M h w dw
      exact ⟨b,fun _ => hb,fun _ => wb⟩
  choose b hb wb using aux
  exact ⟨⟨(w,b),dw,hb,wb⟩,rfl⟩

variable (rd : Reading R s)

/-- Criterion on absolute pairs. No choice of descent of the action. -/
def Tidy (U : Finset Primes) {B : CRep R Γ} (x : Pairs p B) : Prop :=
  (∃ w : C(Fin 2 → GalS ℚ U,B), ∀ g, w (GalS.proj ℚ U ∘ g) = x.val.1 g) ∧
  (∀ q, q ∉ U → White (x.val.2 q))

theorem of_tidy (x : Pairs p (generic M)) (hx : Tidy S x) :
    ∃ y : Neat p M, stamp rd y = rd.two _ x := by
  obtain ⟨⟨w,hw⟩,h⟩ := hx
  have e : infla M 2 w = x.val.1 := ContinuousMap.ext hw
  have dw : M.d 2 w = 0 := injective_infla M (2+1) (by
    rw [← infla_d,e,x.property.1,map_zero])
  have db (q : Primes) (hne : q ≠ p) :
      (localAt M q).d 1 (x.val.2 q) = here M q 2 w := by
    refine (x.property.2.1 q hne).trans ?_
    rw [← e]
    rfl
  exact ⟨⟨(w,x.val.2),dw,db,h⟩, congrArg (rd.two _) (Subtype.ext (Prod.ext e rfl))⟩

local notation "up" => Finset.subset_insert q S
local notation "N" => M.enlargeS up

/-- Remove one extraneous prime by excision. -/
theorem remove (hq : q ∉ S) (hne : q ≠ p) (hm : Admissible S M)
    (x : Neat p N) : ∃ y : Neat p M, stamp rd y = stamp rd x := by
  obtain ⟨w,b,c,t,e,e'⟩ := find (M.discSquare_hCart hm r v hq).flip
    x.val.1 (x.val.2 q) x.property.1 (x.property.2.1 q hne)
  let z : Neat p N := x - principal p c
  have ew : z.val.1 = (M.enlargeMap up).f 2 w := e
  have white : White (z.val.2 q) := by
    have eq : z.val.2 q = (M.unramInflate r v hq).f 1 b - (localAt M q).d 0 t := e'
    rw [eq]
    exact (white_unram M hq b).sub (white_d M hq t)
  have tz : Tidy S (raw z) := by
    refine ⟨⟨w, fun g => ?_⟩, fun a ha => ?_⟩
    · change _ = z.val.1 _
      rw [ew]
      rfl
    · by_cases eq : a = q
      · cases eq; exact white
      · exact z.property.2.2 a (by simpa [eq])
  obtain ⟨y,hy⟩ := of_tidy M rd ((raw (M:=N)) z) tz
  exact ⟨y,hy.trans (show stamp rd z = stamp rd x by
    rw [show z = x - principal p c from rfl, map_sub, stamp_principal, sub_zero])⟩

theorem many (hp : p ∈ S) (hm : Admissible S M)
    (U : Finset Primes) (x : Pairs p (generic M)) (hx : Tidy (U ∪ S) x) :
    ∃ y : Neat p M, stamp rd y = rd.two _ x := by
  induction U using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.empty_union] at hx
    exact of_tidy M rd x hx
  | @insert a U _ ih =>
    rw [Finset.insert_union, ← Finset.union_insert] at hx
    by_cases ha : a ∈ S
    · rw [Finset.insert_eq_of_mem ha] at hx
      exact ih M hp hm x hx
    · have sub := Finset.subset_insert a S
      obtain ⟨z,hz⟩ := ih (M.enlargeS sub) (sub hp) (hm.mono sub) x hx
      obtain ⟨y,hy⟩ := remove M rd ha (ne_of_mem_of_not_mem hp ha).symm hm z
      exact ⟨y,hy.trans hz⟩

open Filter

theorem tidy_eventually {B : CRep R Γ} [DiscreteTopology B] (x : Pairs p B) :
    ∀ᶠ U in atTop, Tidy U x := by
  have fin : Set.Finite {q | ¬ White (x.val.2 q)} := x.property.2.2
  filter_upwards [eventually_ge_atTop fin.toFinset, GalS.eventually_factor_tuple x.val.1]
    with U h ⟨w,hw⟩
  refine ⟨⟨w,fun g => (hw g).symm⟩, fun q hq => ?_⟩
  by_contra hn
  exact hq (h ((fin.mem_toFinset).mpr hn))

public theorem stamp_onto (hp : p ∈ S) (hm : Admissible S M) :
    Surjective (stamp (M:=M) rd) := by
  intro a
  obtain ⟨x,rfl⟩ := rd.two_onto (generic M) a
  obtain ⟨U,t,h⟩ := ((tidy_eventually x).and (eventually_ge_atTop S)).exists
  exact many M rd hp hm U x (by rw [Finset.union_eq_left.mpr h]; exact t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal
