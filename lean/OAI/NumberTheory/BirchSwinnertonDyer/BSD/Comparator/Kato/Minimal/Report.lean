module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Statement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal.Neat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Report to minimal classes and passage to limits
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal

open _root_.CategoryTheory CategoryTheory Function
open Common P6.Length Cabinet
open BSDSpec.Kato (Shelf Γ)
open Nat (Primes)

variable {S : Finset Primes} {R : Type} [CommRing R] {p : Primes}

variable {M N : CRep R (GalS ℚ S)} {s : Shelf p}

/-- Local cocycles at primes away from p. -/
abbrev Notes (p : Primes) (M : CRep R (GalS ℚ S)) :=
  ∀ q : Away p S, (localAt M q).Z1

abbrev notesMap (p : Primes) (f : M ⟶ N) : Notes p M → Notes p N :=
  fun x q => (localMap f q).Z1 (x q)

def wire (q : Primes) : Notes p M →ₗ[R] (localAt M q).Z1 :=
  if h : q ∈ S ∧ q ≠ p then ⟨⟨(fun x => x ⟨q,h⟩), fun _ _ => rfl⟩,fun _ _ => rfl⟩ else 0

def send (q : Primes) : Notes p M →ₗ[R] (localAt M q).Cochain 1 :=
  (localAt M q).to1.comp (wire q)

def panel : Notes p M →ₗ[R] Entries M :=
  LinearMap.prod 0 (LinearMap.pi send)

def scratch : Notes p M →ₗ[R] Neat p M := panel.codRestrict _ fun x =>
  ⟨map_zero _,
   fun q _ => ((localAt M q).d_to1 (wire q x)).trans (map_zero (here M q 2)).symm,
   fun q h => by
     change White ((localAt M q).to1 (wire q x))
     have hn : ¬ (q ∈ S ∧ q ≠ p) := fun e => h e.1
     rw [wire,_root_.dite_eq_right hn,LinearMap.zero_apply,map_zero]
     intro _ _; rfl⟩

theorem scratch_map (f : M ⟶ N) (x : Notes p M) :
    neatMap f (scratch x) = scratch (notesMap p f x) := by
  refine Subtype.ext (Prod.ext (map_zero _) (funext fun q => ?_))
  change hand (localMap f q) 1 ((localAt M q).to1 (wire q x)) =
    (localAt N q).to1 (wire q (notesMap p f x))
  unfold wire
  split
  · rfl
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero, map_zero]

section
variable [Finite M] [DiscreteTopology M] (r : Reading R s)

/-- Principal on inertia. -/
def Soft (q : Primes) (b : (localAt M q).Cochain 1) : Prop :=
  ∃ t, ∀ g ∈ inertia q, b (fun _ => g) = (localAt M q).ρ g t - t

omit [Finite M] [DiscreteTopology M] in
theorem soft_white (q : Primes) (b : (localAt M q).Cochain 1)
    (db : (localAt M q).d 1 b = 0) (w : White b) : Soft q b := by
  refine ⟨0,fun g hg => ?_⟩
  rw [map_zero,sub_zero]
  refine (w g hg).trans ?_
  exact ((localAt M q).from1 b db).one

theorem stamp_zero (x : Neat p M) (e : x.val.1 = 0)
    (h : ∀ q : Away p S, Soft q (x.val.2 q)) : stamp r x = 0 := by
  apply (r.two_zero (raw x)).mpr
  refine ⟨0, ?_, fun q ne => ?_⟩
  · change _ = infla M 2 x.val.1
    rw [e,map_zero,map_zero]
  obtain ⟨t,ht⟩ : Soft q (x.val.2 q) := by
    by_cases hq : q ∈ S
    · exact h ⟨q,hq,ne⟩
    · exact soft_white _ _ (by rw [x.property.2.1 q ne,e,map_zero]) (x.property.2.2 q hq)
  refine ⟨-t,fun g hg => ?_⟩
  change 0 - x.val.2 q _ = (localAt M q).ρ g _ - _
  rw [zero_sub,ht g hg,map_neg]
  abel

/-- Local cocycle contributions. -/
def whisper : Notes p M →ₗ[R] Eto M s := (stamp r).comp scratch

theorem whisper_map [Finite N] [DiscreteTopology N]
    (f : M ⟶ N) (x : Notes p M) :
    etoMap s f (whisper r x) = whisper r (notesMap p f x) := by
  change etoMap s f (stamp r (scratch x)) = stamp r (scratch _)
  rw [← stamp_map,scratch_map]

omit [Finite M] [DiscreteTopology M] in
theorem scratch_apply (x : Notes p M) (q : Away p S) :
    (scratch x).val.2 q = (localAt M q).to1 (x q) := by
  change (localAt M q).to1 (wire q x) = _
  rw [wire,_root_.dite_eq_left q.property]
  rfl

theorem whisper_zero (x : Notes p M)
    (h : ∀ q : Away p S, Soft q ((localAt M q).to1 (x q))) : whisper r x = 0 :=
  stamp_zero r (scratch x) rfl (fun q => by rw [scratch_apply]; exact h q)

theorem whisper_lift (x : Neat p M) (e : x.val.1 = 0) :
    ∃ y, whisper r y = stamp r x := by
  let y : Notes p M := fun q => (localAt M q).from1 (x.val.2 q)
    (show (localAt M q).d 1 (x.val.2 q) = 0 by rw [x.property.2.1 q q.property.2,e,map_zero])
  refine ⟨y,?_⟩
  change stamp r (scratch y) = _
  rw [← sub_eq_zero,← map_sub]
  refine stamp_zero r _ (sub_eq_zero.mpr e.symm) (fun q => ?_)
  change Soft q ((scratch y).val.2 q - x.val.2 q)
  rw [scratch_apply,CRep.to1_from1,sub_self]
  exact ⟨0,by simp⟩

end

theorem lift {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    {f : X →ₗ[R] Y} {g : X →ₗ[R] Z} (hf : Surjective f)
    (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ l : Y →ₗ[R] Z, ∀ x, l (f x) = g x := by
  let e := f.quotKerEquivOfSurjective hf
  refine ⟨(f.ker.liftQ g h).comp e.symm.toLinearMap,fun x => ?_⟩
  change f.ker.liftQ g h (e.symm (e (Submodule.Quotient.mk x))) = _
  rw [e.symm_apply_apply]
  rfl

section
variable [Algebra ℤ_[p] R] [Finite M] (hp : p ∈ S)
include hp

theorem adm : Admissible S M := by
  intro q hd
  by_contra n
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' q.val hd
  have hu : IsUnit (q.val : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,Nat.coprime_primes p.prop q.prop]
    exact fun e => ne_of_mem_of_not_mem hp n (Subtype.ext e)
  have u := hu.map (algebraMap _ R)
  rw [map_natCast] at u
  have z : x = 0 := by
    rw [← u.smul_eq_zero,Nat.cast_smul_eq_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero,hx]
  rw [z,addOrderOf_zero] at hx
  exact q.prop.ne_one hx.symm

variable [DiscreteTopology M] (r : Reading R s)

def report : Eto M s →ₗ[R] minimal p M :=
  (lift (stamp_onto M r hp (adm hp)) (ker_stamp_le hp r)).choose

theorem report_stamp (x : Neat p M) :
    report hp r (stamp r x) = file x :=
  (lift (stamp_onto M r hp (adm hp)) (ker_stamp_le hp r)).choose_spec x

theorem report_onto : Surjective (report (M:=M) hp r) := by
  intro y
  obtain ⟨x,rfl⟩ := file_onto M y
  exact ⟨_,report_stamp hp r x⟩

theorem report_map [Finite N] [DiscreteTopology N]
    (f : M ⟶ N) (a : Eto M s) :
    report hp r (etoMap s f a) = minimalMap f (report hp r a) := by
  obtain ⟨x,rfl⟩ := stamp_onto M r hp (adm hp) a
  rw [← stamp_map,report_stamp,report_stamp,file_map]

theorem exact_report : Function.Exact (whisper (M:=M) r) (report hp r) := by
  intro a
  constructor
  · obtain ⟨x,rfl⟩ := stamp_onto M r hp (adm hp) a
    rw [report_stamp,file_zero]
    rintro ⟨c,hc⟩
    have t := whisper_lift r (x - principal p c) (sub_eq_zero.mpr hc.symm)
    rw [map_sub,stamp_principal,sub_zero] at t
    exact t
  · rintro ⟨b,rfl⟩
    change report hp r (stamp r (scratch b)) = _
    rw [report_stamp,file_zero]
    exact ⟨0,map_zero _⟩

end

/-! ### Limit argument -/

/-- A right exact sequence W → X → Y of towers, W levelwise finite with zero
map on limits. Given a model for lim Y, it is also a model for lim X. -/
theorem limitStep
    {W X Y : ℕ → Type}
    [∀ n, Finite (W n)] [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
    [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
    (a : ∀ n, W (n+1) → W n) {b : ∀ n, X (n+1) →ₗ[R] X n}
    {c : ∀ n, Y (n+1) →ₗ[R] Y n}
    {L : Type} [AddCommGroup L] [Module R L] {pr : ∀ n, L →ₗ[R] Y n}
    (lim : IsTowerLimit (fun n => c n) (fun n => pr n))
    (i : ∀ n, W n →ₗ[R] X n) (j : ∀ n, X n →ₗ[R] Y n)
    (hi : ∀ n w, b n (i (n+1) w) = i n (a n w))
    (hj : ∀ n x, j n (b n x) = c n (j (n+1) x))
    (onto : ∀ n, Surjective (j n)) (ex : ∀ n, Function.Exact (i n) (j n))
    (nil : ∀ w : ∀ n, W n, (∀ n, a n (w (n+1)) = w n) → ∀ n, i n (w n) = 0) :
    ∃ f : ∀ n, L →ₗ[R] X n, IsTowerLimit (fun n => b n) (fun n => f n) := by
  let thread := fun x : ∀ n, X n => ∀ n, b n (x (n+1)) = x n
  have inj {x y} (hx : thread x) (hy : thread y) (e : ∀ n, j n (x n) = j n (y n)) :
      ∀ n, x n = y n := by
    let H (n) := {w // i n w = x n - y n}
    have (n : ℕ) : Nonempty (H n) := by
      obtain ⟨w, hw⟩ := (ex n _).mp (show j n (x n - y n) = 0 by rw [map_sub,e,sub_self])
      exact ⟨w,hw⟩
    obtain ⟨w,hw⟩ := exists_thread_finite (X:=H) fun n z =>
      ⟨a n z, by rw [← hi,z.property,map_sub,hx,hy]⟩
    exact fun n => sub_eq_zero.mp ((w n).property.symm.trans
      (nil (fun k => (w k).1) (fun k => congrArg Subtype.val (hw k)) n))
  have surj (l : L) : ∃ x, thread x ∧ ∀ n, j n (x n) = pr n l := by
    choose x hx using fun n => onto n (pr n l)
    choose d hd using fun n => (ex n (x n - b n (x (n+1)))).mp
      (by rw [map_sub,hj,hx,hx,lim.comm,sub_self])
    obtain ⟨w,hw⟩ := exists_solution_finite a d
    refine ⟨fun n => x n - i n (w n),fun n => ?_, fun n => ?_⟩
    · rw [map_sub,hi,eq_comm,sub_eq_sub_iff_sub_eq_sub,← hd,← map_sub,hw]
    · rw [map_sub,hx,(ex n _).mpr ⟨_,rfl⟩,sub_zero]
  choose s hs e using surj
  let g (n) : L →ₗ[R] X n :=
    { toFun := fun l => s l n
      map_add' := fun l k => inj (y:=fun n => s l n + s k n) (hs _)
        (fun m => by rw [map_add,hs,hs])
        (fun m => by rw [map_add,e,e,e,map_add]) n
      map_smul' := fun r l => inj (y:=fun n => r • s l n) (hs _)
        (fun m => by rw [map_smul,hs])
        (fun m => by rw [map_smul,e,e,map_smul]) n }
  refine ⟨g,fun n l => hs l n, fun h => lim.ext fun n => ?_, fun x hx => ?_⟩
  · rw [← e,← e]
    exact congrArg _ (h n)
  · obtain ⟨l,hl⟩ := lim.exists_lift (fun n => j n (x n)) (fun n => by rw [← hj,hx])
    exact ⟨l,inj (hs l) hx (fun n => (e l n).trans (hl n))⟩

theorem notesFinite (p : Primes) (M : CRep R (GalS ℚ S)) [Finite M] [DiscreteTopology M] :
    Finite (Notes p M) := by
  have : Finite (Away p S) := Finite.of_injective
    (fun q => (⟨q.val,q.property.1⟩ : S)) (fun _ _ h => Subtype.ext (congrArg (fun a : S => a.val) h))
  have (q : Away p S) : Finite (localAt M q).Z1 := by
    have := CRep.finite_H1_local (F := ℚ_[q.val.val]) (localAt M q)
    exact CRep.finite_Z1 _
  infer_instance

theorem lift_z {G : Type} [Group G] [TopologicalSpace G]
    {X : CRep R G} [CompactSpace X] (sp : X.Spool)
    (x : ∀ n, (sp.obj n).Z1)
    (hx : ∀ n, (sp.t n).Z1 (x (n+1)) = x n) :
    ∃ z : X.Z1, ∀ n, (sp.f n).Z1 z = x n := by
  have := sp.disc
  choose y hy using fun g => sp.limit.exists_lift (fun n => x n g)
    (fun n => congrArg (fun z => z g) (hx n))
  refine ⟨.mk y ?_ ?_,fun n => CRep.Z1.ext (fun g => hy g n)⟩
  · rw [sp.limit.continuous_iff (fun n => (sp.f n).cont)]
    intro n
    exact (x n).continuous.congr (fun g => (hy g n).symm)
  · exact fun g h => sp.limit.ext (fun n => by rw [map_add,(sp.f n).comm,hy,hy,hy,(x n).mul])

variable [CompactSpace M] (sp : M.Spool)

abbrev localSpool (q : Primes) : (localAt M q).Spool :=
  sp.res (GalS.loc S (.canon ℚ) (.finite (ratPlace q)))

theorem soft_thread (u : FullyUnram p M)
    (w : ∀ n, Notes p (sp.obj n))
    (hw : ∀ n, notesMap p (sp.t n) (w (n+1)) = w n) (n : ℕ) (q : Away p S) :
    Soft q ((localAt (sp.obj n) q).to1 (w n q)) := by
  obtain ⟨z,hz⟩ := lift_z (localSpool sp q) (fun k => w k q) (fun k => congrFun (hw k) q)
  obtain ⟨x,hx⟩ := u q q.property.2 z
  let f := localMap (sp.f n) q
  rw [← show f.Z1 z = w n q from hz n]
  refine ⟨f x,fun g hg => ?_⟩
  change f (z g) = _
  rw [hx g hg,map_sub,f.comm]

theorem localLimit (q : Primes) :
    IsTowerLimit (fun n => (localMap (sp.t n) q).H 2) (fun n => (localMap (sp.f n) q).H 2) :=
  have := sp.finite
  have := sp.disc
  (localSpool sp q).hLimit 2
    (fun n => CRep.finite_H_local (F := ℚ_[q]) (localAt (sp.obj n) q) _)

variable [Algebra ℤ_[p] R] (hp : p ∈ S)
include hp

theorem minimalLimit :
    IsTowerLimit (fun n => minimalMap (p:=p) (sp.t n)) (fun n => minimalMap (sp.f n)) := by
  have := sp.finite
  have := sp.disc
  have h := sp.hLimit 2 (fun n => CRep.finite_H_global _ (adm hp) _)
  refine ⟨fun n x => Subtype.ext (h.comm n x), fun e =>
    Subtype.ext (h.ext (fun n => congrArg Subtype.val (e n))), fun x e => ?_⟩
  obtain ⟨y,hy⟩ := h.exists_lift (fun n => (x n).val) (fun n => congrArg Subtype.val (e n))
  refine ⟨⟨y,(minimal_mem _).mpr fun q => (localLimit sp q).ext (fun n => ?_)⟩,
    fun n => Subtype.ext (hy n)⟩
  rw [← restriction_map,hy,map_zero]
  exact (minimal_mem _).mp (x n).property q

public theorem etLimit_impl (u : FullyUnram p M) (r : Reading R s) :
    ∃ f : ∀ n, minimal p M →ₗ[R] Et s ((sp.obj n).res (GalS.proj ℚ S)) 2,
      IsTowerLimit (fun n => transfer s 2 ((sp.t n).res (GalS.proj ℚ S))) (fun n => f n) := by
  have := sp.finite
  have := sp.disc
  have (n : ℕ) := notesFinite p (sp.obj n)
  exact limitStep (fun n => notesMap p (sp.t n)) (minimalLimit sp hp)
    (fun _ => whisper r) (fun _ => report hp r)
    (fun n => whisper_map r _) (fun n => report_map hp r _)
    (fun _ => report_onto hp r) (fun _ => exact_report hp r)
    (fun w hw n => whisper_zero r _ (soft_thread sp u w hw n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal
