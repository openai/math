module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Rose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.BarExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Inputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FiniteType

/-!
# Connectivity of the bar
-/

@[expose] public noncomputable section

/-! ## Reading a pair of degrees -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate
open CategoryTheory

namespace Bar.Reader

open Sing Function
open Common TruncPath
open scoped TensorProduct

variable {B B' X : TopCat.{0}} {S : Reader B X} {S' : Reader B' X}
  {T : Reader X X} {x y : X} {K : Type} [Field K] {d : ℕ}

lemma root_dot_single (h : IsDot B) (S : Reader B X) : (S.root.B K).Single 0 := by
  have := h.uniq
  have := h.exists_pt
  intro z
  obtain ⟨z,rfl⟩ := (S.rootIso.ev_bijective (Sing K)).2 z
  exact (S.rootIso.hom.B K).deg₀ (Betti_single B K z)

lemma Total.origin (t : T.Total) (x : X) : (stand (T.a x) (T.a x)).Reach T :=
  ⟨t, t.const (TopCat.const x) _⟩

structure Begins (K : Type) [Field K] {X : TopCat.{0}} (T : Reader X X) (d : ℕ) : Prop where
  ge : ((T.W d).B K).GE 0
  zero (y : _) : ((T.W d).B K).Deg 0 y → ∃ a, T.seed d K a = y

namespace Reach

variable (h : S.Reach T)

lemma g_er_high [Nonempty X] (y : (T.W d).B K) {n} (hn : 0 < n)
    (hy : ((T.W d).B K).Deg n y) :
    (S.g d).B K ((h.er d).B K y) = 0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨l, hl⟩ := h.g_er_factors (h.total.origin x) d (TopCat.const (() : Dot)) rfl
  rw [← postB, hl, postB]
  rw [(root_dot_single isDot _).vanishes (hn.ne') ((Dia.Hom.B _ K).deg₀ hy), map_zero]

lemma er_seed (a : K) :
    (h.er d).B K (T.seed d K a) =
      (S.leav d).B K (bCnst (S.read.obj Ar.empty) K a) := by
  rw [seed_eq, ← postB]
  have he : h.er d ≫ᵈ T.u d =
      (spans d).u.map _ ≫ᵈ Dia.ofHom (h.erase.app Ar.empty) :=
    (Dia.naturality₀ (spans d).u h.erase).symm
  have hl : S.leav d = _ := Dia.Hom.map_post ((spans d).u.map Ar.fresh) _ S.read
  rw [he, hl, postB, postB]
  refine congrArg _ ((bPull_bCnst (h.erase.app Ar.empty).hom.continuous a).trans
    (bPull_bCnst (S.read.map Ar.empty.drop).hom.continuous a).symm)

def fork : (Betti B K).Pair ((T.W d).B K) ((S.Z d).B K) :=
  ((Dia.of B).cup (T.W d) K).post ((h.zip d).hom.B K)

lemma fork_bilinear : (h.fork (d := d) (K := K)).Bilinear K :=
  ((Dia.of B).cup_bilinear (T.W d) K).post ((h.zip d).hom.B_linear K K)

lemma fork_eq (x : Betti B K) (y : (T.W d).B K) :
    h.fork x y = (S.drum (tCup K)).ev (spans d).Z x ((h.er d).B K y) :=
  h.zip_ev d (tCup K) x y

lemma fork_one (w : (T.W d).B K) :
    h.fork (bOne B K) w = (h.er d).B K w := by
  rw [fork_eq]
  refine ((S.drum (tCup K)).ev_at_left (Theory.id _) (spans d).Z _
      (deg_one ..) (cycle_one ..) (fun i y => ?_) _).trans ?_
  · change cup _ K (Sing.pull (S.p _).hom.continuous K (one _ _)) y = y
    rw [pull_one, one_cup]
  rw [Theory.Hom.ev_id]
  rfl

lemma link_fork (h' : S'.Reach T) (L : S.Link S') (le : L.x = 𝟙 _)
    (x : Betti B' K) (y : (T.W d).B K) :
    (L.zz d).B K (h'.fork x y) = h.fork (bPull L.b.hom.continuous K x) y := by
  rw [fork_eq, fork_eq, ← h.link_er h' d L le, postB]
  exact (L.drum_sq (tCup K)).ev (spans d).Z x _

@[instance_reducible] def vfork :
    (DG.tensor K (Betti B K) ((T.W d).B K)).Hom ((S.Z d).B K) :=
  DG.Hom.comp ((h.zip d).hom.B K)
    (((Dia.of B).cup (T.W d) K).liftTensor
      ((Dia.of B).cup_bilinear (T.W d) K).balanced)

lemma vfork_tmul (x : Betti B K) (y : (T.W d).B K) :
    h.vfork (DG.tmul _ _ _ x y) = h.fork x y := by
  erw [vfork, DG.Hom.comp_apply, DG.Pair.liftTensor_tmul]

lemma vfork_bijective (b : FiniteType B) : Bijective (h.vfork (K := K) (d := d)) :=
  ((h.zip d).ev_bijective _).comp (cup_tensor K _ _ (fun _ => b))

lemma fork_seed (x : Betti B K) (a : K) :
    ∃ u, (S.leav d).B K u = h.fork x (T.seed d K a) := by
  rw [fork_eq, er_seed]
  exact ⟨_, (S.drum (tCup K)).ev_natural (spans d).leav x _⟩

lemma g_fork_high [Nonempty X] (x : Betti B K) (y : (T.W d).B K) {n}
    (hn : 0 < n) (hy : ((T.W d).B K).Deg n y) :
    (S.g d).B K (h.fork x y) = 0 := by
  rw [fork_eq]
  refine ((S.drum (tCup K)).ev_natural (spans d).g x _).trans ?_
  erw [h.g_er_high y hn hy, map_zero]

lemma ker_induction [Nonempty X] (s : Begins K T d) (b : FiniteType B)
    {n} {z} (hz : ((S.Z d).B K).Deg n z) (gz : (S.g d).B K z = 0)
    {P : ((S.Z d).B K) → Prop} (zero : P 0) (add : ∀ z z', P z → P z' → P (z+z'))
    (step : ∀ i j, i + j = n → 0 ≤ i → 0 < j → ∀ x y,
        (Betti B K).Deg i x → ((T.W d).B K).Deg j y → P (h.fork x y)) :
    P z := by
  suffices P (z - (S.leav d).B K ((S.g d).B K z)) by rwa [gz, map_zero, sub_zero] at this
  obtain ⟨u, hu, rfl⟩ := h.vfork.lift_deg₀ hz ((h.vfork_bijective b).2 z)
  refine DG.tensor.deg_induction hu ?_ ?_
  · intro i j ij x y hx hy
    rw [vfork_tmul]
    rcases lt_trichotomy j 0 with hj|rfl|hj
    · simpa [s.ge hj hy]
    · obtain ⟨a,rfl⟩ := s.zero _ hy
      obtain ⟨u,e⟩ := h.fork_seed (d := d) x a
      rw [← e, ← postB (S.g d), g_leav, idB, sub_self]
      exact zero
    rw [h.g_fork_high _ _ hj hy, map_zero, sub_zero]
    by_cases hi : i < 0
    · rw [Betti_GE _ _ hi hx]
      simpa
    exact step i j ij (not_lt.mp hi) hj x y hx hy
  · intro u v _ _ h₁ h₂
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add _ _ h₁ h₂

include h in
lemma ker_zero [Nonempty X] (s : Begins K T d) (b : FiniteType B)
    {n} (hn : n ≤ 0) {z} (hz : ((S.Z d).B K).Deg n z) (gz : (S.g d).B K z = 0) :
    z = 0 :=
  h.ker_induction s b hz gz (P := (· = 0)) rfl (by rintro _ _ rfl rfl; simp)
    (fun _ _ _ _ _ => by omega)

lemma erase_one [Nonempty X] [PathConnectedSpace B] (s : Begins K T d)
    (b : FiniteType B) {z} (hz : ((S.Z d).B K).Deg 1 z) (gz : (S.g d).B K z = 0) :
    ∃ w, ((T.W d).B K).Deg 1 w ∧ (h.er d).B K w = z := by
  refine ((h.er d).B K).lift_deg₀ hz (h.ker_induction s b hz gz
    (P := fun z => ∃ y, (h.er d).B K y = z) ⟨0,map_zero _⟩ ?_ ?_)
  · rintro _ _ ⟨y,rfl⟩ ⟨w,rfl⟩
    exact ⟨y+w,map_add ..⟩
  intro i j ij hi hj x y hx _
  obtain ⟨q⟩ : Nonempty B := inferInstance
  let a := bAtPt q x
  have hx : x = a • bOne B K := (hx.cast (show i = 0 by omega)).eq.symm.trans
    ((bAtPt_const q x).trans (by simpa using! bCnst_smul B a (1 : K)))
  rw [hx]
  refine ⟨a • y, ?_⟩
  rw [h.fork_bilinear.smul_left, fork_one]
  exact (h.er d).B_linear K K a y

end Reach

namespace Total

variable (t : T.Total) (K)

include t

lemma i_positive [Nonempty X] (u : (T.W d).B K) {n : ℤ} (hn : 0 < n)
    (hu : ((T.W d).B K).Deg n u) : (T.i d).B K u = 0 := by
  refine ((T.les (Sing K) d).i_zero u).mpr ⟨_, t.reach.g_er_high u hn hu, ?_⟩
  exact show (T.f d).B K _ = _ by rw [← postB, Reach.f_er_self, idB]

lemma j_inj [Nonempty X] {n : ℤ} (hn : 0 < n)
    {u : (T.W (d+1)).B K} (hu : ((T.W (d+1)).B K).Deg n u)
    (e : (T.j d).B K u = 0) : u = 0 := by
  obtain ⟨v,hv,rfl⟩ := ((T.i d).B K).lift_deg₀ hu (((T.les (Sing K) d).exact u).mp e)
  exact t.i_positive K v hn hv

variable [PathConnectedSpace X] (a : FiniteType X)
include a

lemma i_low (s : Begins K T d) {n} (hn : n ≤ 0)
    {u : (T.W (d+1)).B K} (hu : ((T.W (d+1)).B K).Deg n u) :
    ∃ v, ((T.W d).B K).Deg n v ∧ (T.i d).B K v = u := by
  refine ((T.i d).B K).lift_deg₀ hu (((T.les (Sing K) d).exact u).mp ?_)
  obtain ⟨hg,hf⟩ := ((T.les (Sing K) d).range_j _).mp ⟨u,rfl⟩
  have hj := ((T.j d).B K).deg hu
  rcases hn.lt_or_eq with hn|rfl
  · exact t.reach.ker_zero s a (by omega) hj hg
  obtain ⟨w,-,e⟩ := t.reach.erase_one s a hj hg
  have : w = 0 := by
    have r := (congrArg ((T.f d).B K) e).trans hf
    rwa [← postB, Reach.f_er_self, idB] at r
  exact e.symm.trans (by rw [this, map_zero])

lemma begins (d : ℕ) : Begins K T d := by
  induction d with
  | zero =>
    have hpc := (TopCat.homeoOfIso (asIso (T.p Ar.empty))).symm
    have : PathConnectedSpace (T.read.obj Ar.empty) :=
      hpc.surjective.pathConnectedSpace hpc.continuous
    obtain ⟨z⟩ : Nonempty (T.read.obj Ar.empty) := inferInstance
    exact ⟨Betti_GE .., fun u hu => ⟨_, T.seed_zero _ |>.trans <|
      (bAtPt_const z u).symm.trans hu⟩⟩
  | succ d ih =>
    constructor
    · intro n hn u hu
      obtain ⟨v,hv,rfl⟩ := t.i_low K a ih (le_of_lt hn) hu
      rw [ih.ge hn hv, map_zero]
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := t.i_low K a ih le_rfl hu
      obtain ⟨c,rfl⟩ := ih.zero v hv
      exact ⟨c,T.seed_step ..⟩

end Total

namespace Ends

variable (s : S.Ends x y) [PathConnectedSpace X] (a : FiniteType X)

include s a

lemma ker_g {n : ℤ} (hn : n ≤ 0) {z} (hz : ((S.Z d).B K).Deg n z)
    (e : (S.g d).B K z = 0) : z = 0 := by
  have := s.dot.uniq
  exact s.reach.ker_zero (s.reach.total.begins K a d) (.subsingleton _) hn hz e

lemma ge (d : ℕ) : ((S.W d).B K).GE 0 := by
  induction d with
  | zero => exact Betti_GE ..
  | succ d ih =>
    intro n hn u hu
    have hg := (((S.les (Sing K) d).range_j _).mp ⟨u,rfl⟩).1
    obtain ⟨v,hv,rfl⟩ := ((S.i d).B K).lift_deg₀ hu (((S.les (Sing K) d).exact u).mp
      (s.ker_g a (by omega) (((S.j d).B K).deg hu) hg))
    rw [ih hn hv, map_zero]

lemma i_zero {u} (hu : ((S.W d).B K).Deg 0 u) (e : (S.i d).B K u = 0) : u = 0 := by
  obtain ⟨z,hg,hf⟩ := ((S.les (Sing K) d).i_zero u).mp e
  change (S.g d).B K z = 0 at hg
  change (S.f d).B K z = u at hf
  have hy := s.ker_g a le_rfl (((S.Z d).B K).deg_part 0 z)
    (by rw [DG.Hom.map_part, hg, map_zero])
  simpa [DG.Hom.map_part, hf, show ((S.W d).B K).part 0 u = u from hu]
    using congrArg ((S.f d).B K) hy

end Ends

end Bar.Reader
end BSD.Plate

/-! ## For curves the fiber bar has cohomology concentrated at zero -/

namespace BSD.Plate
open CategoryTheory

namespace Bar.Reader

open Sing Function
open Common TruncPath
open scoped TensorProduct

variable {B B' X : TopCat.{0}} {S : Reader B X} {S' : Reader B' X}
  {T : Reader X X} {x y : X} {K : Type} [Field K] {d : ℕ}

namespace Total

variable (t : T.Total) (K) (r : Rose X)
include t r

lemma le (d : ℕ) : ((T.W d).B K).LE 1 := by
  have := r.connected
  have := r.metrizable
  induction d with
  | zero =>
    exact (r.bouquet.betti_le K).of_surjective (T.rootIso.hom.B K)
      (T.rootIso.ev_bijective (Sing K)).2
  | succ d ih =>
    intro n hn u hu
    apply t.j_inj K (by omega) hu
    exact t.reach.ker_induction (t.begins K r.bouquet.finiteType d) r.bouquet.finiteType
      (((T.j d).B K).deg hu)
      (((T.les (Sing K) d).range_j _).mp ⟨u,rfl⟩).1
      (P := (· = 0)) rfl (by rintro _ _ rfl rfl; simp)
      (fun i j ij _ _ x y hx hy => by
        rcases show i > 1 ∨ j > 1 by omega with hi|hj
        · rw [r.bouquet.betti_le K hi hx]; simp
        rw [ih hj hy,map_zero])

lemma vanish (d : ℕ) {n : ℤ} (n0 : n ≠ 0) (n1 : n ≠ 1) :
    ((T.W d).B K).Vanishes n := by
  have := r.connected
  rcases lt_or_ge n 0 with h|h
  · exact (t.begins K r.bouquet.finiteType d).ge h
  exact t.le K r d (by omega)

lemma j_bijective (d : ℕ) : Bijective (((T.j d).B K).sliceMap 1 2 rfl) := by
  have := r.connected
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (t.j_inj K (by decide) x.2 (congrArg Subtype.val hx))
  intro z
  obtain ⟨u,hu,e⟩ := ((T.j d).B K).lift_deg z.2
    (((T.les (Sing K) d).range_j _).mpr
      ⟨t.le K r 0 (by decide) (((T.g d).B K).deg₀ z.2),
        t.le K r d (by decide) (((T.f d).B K).deg₀ z.2)⟩)
  exact ⟨⟨u,hu⟩,Subtype.ext e⟩

end Total

namespace Ends

variable (s : S.Ends x y) (K) (r : Rose X)
include s r

lemma le (d : ℕ) : ((S.W d).B K).LE 0 := by
  induction d with
  | zero => exact (DG.single_iff.mp (root_dot_single s.dot S)).2
  | succ d ih =>
    have le := (s.reach.total.le K r d).of_surjective ((s.reach.er d).B K)
      ((s.reach.erIso d s.dot.term).ev_bijective (Sing K)).2
    intro n hn u hu
    obtain ⟨v,hv,rfl⟩ := ((S.i d).B K).lift_deg₀ hu (((S.les (Sing K) d).exact _).mp
      (le (by omega) (((S.j d).B K).deg hu)))
    rw [ih hn hv,map_zero]

lemma single (d : ℕ) : ((S.W d).B K).Single 0 := by
  have := r.connected
  exact DG.single_iff.mpr ⟨s.ge r.bouquet.finiteType d,s.le K r d⟩

lemma i_injective (d : ℕ) : Injective ((S.i d).B K) := by
  have := r.connected
  exact (injective_iff_map_eq_zero _).mpr
    (fun u => s.i_zero r.bouquet.finiteType (s.single K r d u))

end Ends
end Bar.Reader
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
