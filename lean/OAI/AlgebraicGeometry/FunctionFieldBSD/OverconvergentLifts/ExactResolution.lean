module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Package
import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Exact
import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Enter

/-!
# Existence of deep tails

The full-field collar resolution, then passage to periodic
subgroups using the Lang property.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture

open Depth La Crystal OAI.NumberTheory.Transcendence ModPower Function Filter

variable {p : ℕ} [Fact p.Prime] {P : Picture p} {n j : ℕ}

private lemma stable (g : P.Good n j) :
    Set.MapsTo (P.spinQ n) (P.B n j) (P.B n j) :=
  fun _ h => g.spin_mem h

private lemma onto_point (g : P.Good n j)
    {x} (hx : P.ePt x ∈ P.disk j) :
    ∃ y, P.eQ n y ∈ P.B n j ∧ P.c.pointBar P.bay n y = x := by
  obtain ⟨y,hy,ret,e⟩ := per_lang (P.B n j) _ (stable g) (P.pt n) _ P.pt_spinQ
    (P.strip n j) (spin p) (P.ins n) (fun x => (P.spinQ_ins x).symm)
    (fun _ => ⟨fun h => ⟨g.net_le h,P.pt_net h⟩,fun h => g.kernel h.1 h.2⟩)
    (fun d hd => band_lang d hd j)
    _ ((P.perPt _).mpr ⟨x,rfl⟩) (g.pt_surj hx)
  obtain ⟨y,rfl⟩ := (P.perQ _).mp ret
  exact ⟨y,hy,P.inject_pt ((P.pt_eQ y).symm.trans e)⟩

private lemma lift_sq (P : Picture p) (n : ℕ) :
    Semiconj (P.lift n) (P.f.φdisk P.v) (P.spinQ n) :=
  fun x => (P.c.mapBar_liftP n (turn p P.v) x).symm

private lemma onto_d (h : P.Steady n j) (k : P.Steady (n+1) j)
    {x} (hx : x ∈ Syn.mtail P.m n j) :
    ∃ y, P.eQ n y ∈ P.B n j ∧ P.c.dbar P.bay n y = x := by
  have ker (q) : q ∈ (P.disk j).map (P.lift n) ↔ q ∈ P.B n j ∧ P.d n q = 0 :=
    ⟨fun ⟨z,hz,e⟩ => e ▸ ⟨h.now.lift_mem hz,P.c.dbar_liftP ..⟩,fun h' => h.d_exact k h'.1 h'.2⟩
  obtain ⟨y,hy,ret,e⟩ := per_lang (P.B n j) _ (stable h.now) (P.d n) _ P.d_spinQ
    _ _ _ (lift_sq P n) ker (Family.disk_lang P.gap h.now.far)
    _ ((P.perM _).mpr ⟨x,rfl⟩) (h.d_surj ((P.band_eM _ _).mpr hx))
  obtain ⟨y,rfl⟩ := (P.perQ _).mp ret
  exact ⟨y,hy,P.injectM ((P.d_eQ y).symm.trans e)⟩

private lemma exact_d (h : P.Steady n j) (k : P.Steady (n+1) j)
    {x} (hx : P.eQ n x ∈ P.B n j) (z : P.c.dbar P.bay n x = 0) :
    ∃ y, P.ePt y ∈ P.disk j ∧ P.c.liftP P.bay n y = x := by
  obtain ⟨y,hy,e⟩ := h.d_exact k hx (by rw [d_eQ,z,map_zero])
  obtain ⟨a,ha,r⟩ := (P.perQ (n:=n) (P.lift n y)).mpr ⟨x,e.symm⟩
  have s : Set.MapsTo (P.f.φdisk P.v) (P.disk j) (P.disk j) :=
    fun _ h => P.f.disk_map P.b (geo_φ ..) h
  obtain ⟨y,rfl⟩ := (P.perPt _).mp
    ⟨a,ha,k.lift_inj (s.iterate _ hy) hy (((lift_sq P n).iterate_right a y).trans r)⟩
  exact ⟨y,hy,P.injectQ ((P.c.mapBar_liftP n (ocean p P.v) y).trans e)⟩

private lemma bottom (g : Set.BijOn (P.c.botBar P.X n) (P.strip n j) (P.strip n j)) :
    Set.BijOn (P.c.botBar P.bay n) (Syn.mtail P.m n j) (Syn.mtail P.m n j) := by
  have sq : Semiconj (P.c.botBar P.X n) (spin p) (spin p) :=
    P.c.botBar_vmap n (turn p P.v)
  have eq : Semiconj (P.eM n) (P.c.botBar P.bay n) (P.c.botBar P.X n) :=
    fun x => (P.c.botBar_vmap n (ocean p P.v) x).symm
  have iff := P.band_eM (n:=n) j
  refine ⟨fun x hx => (iff _).mp ((eq x).symm ▸ g.mapsTo ((iff _).mpr hx)), ?_,?_⟩
  · intro x hx y hy e
    apply P.injectM (n:=n)
    apply g.injOn ((iff _).mpr hx) ((iff _).mpr hy)
    rw [← eq,← eq,e]
  · intro y hy
    obtain ⟨x,hx,e⟩ := g.surjOn ((iff _).mpr hy)
    obtain ⟨a,ha,r⟩ := (P.perM _).mpr ⟨y,e.symm⟩
    have s : Set.MapsTo (spin p (n:=n) (I:=P.m.Idx)) (P.strip n j) (P.strip n j) :=
      fun _ h => band_spin h
    obtain ⟨x,rfl⟩ := (P.perM _).mp
      ⟨a,ha,g.injOn (s.iterate _ hx) hx ((sq.iterate_right a x).trans r)⟩
    exact ⟨x,(iff _).mp hx,P.injectM ((eq x).trans e)⟩

private lemma side (P : Picture p) :
    ∀ᶠ t : Tick in fast,
      Nonempty (Syn.TailSide P.c P.v ((P.f.deep P.b t.j).geo P.v) t.n t.j) := by
  have steady : ∀ᶠ t in fast, P.Steady t.n t.j := fast_later P.good
  filter_upwards [steady,fast_more steady,fast_half (bot_bij P.v P.c)] with t h k g
  refine ⟨{
    bot_bij := bottom g
    B := (P.B t.n t.j).comap (P.eQ t.n)
    φ_mem := ?_
    ins_mem := ?_
    point_mem := ?_
    point_surj := fun _ hx => onto_point h.now hx
    θ_mem := ?_
    d_mem := ?_
    d_surj := fun _ hx => onto_d h k hx
    d_exact := exact_d h k
  }⟩
  · intro x hx
    rw [AddSubgroup.mem_comap, ← spinQ_eQ]
    exact h.now.spin_mem hx
  · intro x
    rw [AddSubgroup.mem_comap,eQ_ins,h.now.ins_iff,band_eM]
  · intro x hx
    change P.ePt _ ∈ P.disk t.j
    rw [← pt_eQ]
    exact h.now.pt_mem hx
  · intro x hx
    rw [← P.band_eM,← θ_eQ]
    exact (h.now.reads hx).θ_mem
  · intro x hx
    rw [← P.band_eM,← d_eQ]
    exact (h.now.reads hx).d_mem

public instance : TailPackage where
  tail {p} _ f {U m} c := by
    have both : ∀ᶠ t : Tick in fast, Syn.Tail c (f.deep c.aBasis t.j) t.n t.j :=
      eventually_all.mpr fun v => side ⟨f,v,U,m,c⟩
    obtain ⟨C,h⟩ := (eventually_fast _).mp both
    exact ⟨C,fun n hn j le => h ⟨n,j,hn⟩ le⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture
