module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Picture
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Return
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Tail

/-!
# Periodic comparisons
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Depth Crystal Function ModPower

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma per_sea_mp (x : ModPower p (Lf p) n) :
    Returns (map p n (φLf p)) x ↔ ∃ y, map p n (full p) y = x := by
  constructor
  · intro h
    apply full_mp_exists
    exact h.flip (mpEquiv p n (aLf p)).apply_symm_apply
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := mk_surjective p n y
    rw [map_mk]
    exact ((mem_periodic ..).mp (periodic_full p y) n).flip
      (mpEquiv p n (aLf p)).symm_apply_apply

namespace Picture

variable (P : Picture p)

abbrev bay := localProbe p P.v

abbrev ePt := P.f.expandDisk P.v
abbrev eQ (n : ℕ) : P.c.Qbar P.bay n →+ P.Q n := P.c.mapBar n (ocean p P.v)
abbrev eM (n : ℕ) : P.m.Mbar P.bay n →+ Bank p P.m.Idx n := vmap p n (full p)

lemma inject_pt : Injective P.ePt := P.f.expandDisk_inj P.v

lemma injectM : Injective (P.eM n) :=
  fun _ _ e => funext fun i => full_mp_injective p n (congrFun e i)

lemma perM (x) : Returns (spin p) x ↔ ∃ y, P.eM n y = x := by
  have sq (k : P.m.Idx) : Semiconj (fun x : Bank p P.m.Idx n => x k)
      (spin p) (map p n (φLf p)) := fun _ => rfl
  constructor
  · intro h
    choose y e using fun i => (per_sea_mp _).mp (h.map _ (sq i))
    exact ⟨y,funext e⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨d,hd,e⟩ := syncReturns fun i =>
      (per_sea_mp ((P.eM n y) i)).mpr ⟨_,rfl⟩
    exact ⟨d,hd,funext fun i => ((sq i).iterate_right d _).trans (e i)⟩

lemma band_eM (j) (x) :
    P.eM n x ∈ P.strip n j ↔ x ∈ Syn.mtail P.m n j := by
  rw [strip,beach,mem_band,Syn.mem_mtail]
  exact forall_congr' fun i => by
    rw [mem_ltail]
    rfl

lemma pt_eQ (x) : P.pt n (P.eQ n x) = P.ePt (P.c.pointBar P.bay n x) :=
  P.c.pointBar_mapBar ..

lemma eQ_ins (x) : P.eQ n (P.c.insBar P.bay n x) = P.ins n (P.eM n x) :=
  P.c.mapBar_insBar ..

lemma d_eQ (x) : P.d n (P.eQ n x) = P.eM n (P.c.dbar P.bay n x) :=
  P.c.dbar_mapBar ..

lemma θ_eQ (x) : P.θ n (P.eQ n x) = P.eM n (P.c.θbar P.bay n x) :=
  P.c.θbar_mapBar ..

lemma spinQ_eQ (x) :
    P.spinQ n (P.eQ n x) = P.eQ n (P.c.mapBar n (localφ p P.v) x) := by
  change P.c.mapBar n (turn p P.v) (P.c.mapBar _ _ _) = P.c.mapBar _ _ _
  rw [P.c.mapBar_mapBar,P.c.mapBar_mapBar,turn_ocean]

lemma point_zero (x) (h : P.pt n (P.eQ n x) = 0) :
    ∃ a, P.c.insBar P.bay n a = x :=
  (P.c.exact_pointBar ..).mp (P.inject_pt ((P.pt_eQ x).symm.trans (h.trans (map_zero _).symm)))

lemma injectQ : Injective (P.eQ n) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  obtain ⟨a,rfl⟩ := P.point_zero x (n:=n) (by rw [h,map_zero])
  rw [P.eQ_ins] at h
  have e : a = 0 :=
    P.injectM ((P.c.insBar_injective _ _ (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  rw [e,map_zero]

lemma perPt (x) : Returns (P.f.φdisk P.v) x ↔ ∃ y, P.ePt y = x :=
  P.f.returns_disk P.v x

lemma perQ (x) : Returns (P.spinQ n) x ↔ ∃ y, P.eQ n y = x := by
  have sq : Semiconj (P.ins n) (spin p) (P.spinQ n) := fun a => (P.spinQ_ins a).symm
  refine per_extension _ (P.eQ n).range ?_ (P.pt n) _ P.pt_spinQ (p^n) (pow_pos (Fact.out (p:=p.Prime)).pos _)
    ?_ ?_ ?_ x
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,(P.spinQ_eQ a).symm⟩
  · intro x h
    obtain ⟨a,rfl⟩ := (P.c.exact_pointBar ..).mp h
    rw [← map_nsmul,vpow_nsmul,map_zero]
  · intro y h
    constructor
    · obtain ⟨a,rfl⟩ := (P.c.exact_pointBar ..).mp h
      rintro ⟨d,hd,e⟩
      obtain ⟨b,rfl⟩ := (P.perM (n:=n) a).mp
        ⟨d,hd,P.c.insBar_injective _ _ ((sq.iterate_right d a).trans e)⟩
      exact ⟨_,P.eQ_ins b⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨a,rfl⟩ := P.point_zero b h
      rw [P.eQ_ins]
      exact ((P.perM _).mpr ⟨a,rfl⟩).map _ sq
  · intro y
    rw [perPt]
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := P.c.pointBar_surjective P.bay n a
      exact ⟨_,⟨b,rfl⟩,P.pt_eQ b⟩
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨_,(P.pt_eQ b).symm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture
