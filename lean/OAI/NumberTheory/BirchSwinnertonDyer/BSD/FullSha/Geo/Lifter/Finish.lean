module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lifter.Angle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Races
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Festival

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 Filter

universe u

open _root_.CategoryTheory CategoryTheory P2.H BoardMat

attribute [-simp] End.one_def End.mul_def

namespace Lifter

variable {A : Arith.{u}} [Shifts A]
variable {k : Knob} {s : Stage k} {K : Level} {Y : Type} {b : BinGame s K Y}
variable {d : Grain} {menu : Type} {M : A.C} {X : Axis}

/-!
# Certificate transfer and proof of lifting

For far cells, use the low-rank remainder to absorb the cost
of tightening the target even though the entrywise error might
be substantive. This is where we need the simulator's generic
rank control *including* inverses.
-/

structure Ready (s : Stage k) : Prop where
  small : 8 * s.P ^ k.a ≤ strength s * s.arcRate
  err (d : Grain) : 2 * s.P ^ (-10 * d.c k) * (3 * s.L * strength s) ≤
    strength s * s.P ^ (-3 * d.c k)

theorem ready (k : Knob) : ∀ᶠ s in k.life, Ready s := by
  abegin s =>
    constructor
    · unfold strength Stage.arcRate
      races
    · intro d
      cases d <;> simp only [strength,Grain.c,Grain.x] <;> races

omit [Shifts A] in
/-- The debt estimate used over each far rectangle. -/
private lemma rectangle [Bundle M] (D : Depth A) (m : Meter A) (p q r : ℝ)
    (X B C : RHom M M)
    (xp : X.pole m ≤ p)
    (b : B.debt m 0 D ≤ q)
    (c : C.debt m 0 D ≤ q)
    (rk : (X - B*X*C).rank ≤ r) :
    X.debt m 0 D ≤ 3 * p + 4 * q + r * m.cost D := by
  let Y := B*X*C
  let E := X - Y
  have pole (Z : RHom M M) : Z.pole m ≤ Z.debt m 0 D := by
    simpa using Z.debt_target_mono m 0 D.nonneg
  have dy : Y.debt m 0 D ≤ q + p + q := by
    refine (RHom.debt_mul_le _ _ 0 _ _ _).trans ?_
    rw [RHom.debt_self]
    refine add_le_add ((RHom.debt_mul_le _ _ 0 _ _ _).trans ?_) ((pole C).trans c)
    rw [RHom.debt_self]
    exact add_le_add b xp
  have pe : E.pole m ≤ p + (q + p + q) :=
    (RHom.pole_sub_le ..).trans (add_le_add xp ((pole Y).trans dy))
  rw [show X = E + Y from (sub_add_cancel ..).symm]
  apply (RHom.debt_add_le ..).trans
  exact (add_le_add ((E.debt_le_pole m 0 D).trans (add_le_add pe
    (mul_le_mul_of_nonneg_right rk (m.cost_nonneg _)))) dy).trans_eq (by ring)

def bill (s : Stage k) (d : Grain) (F : RHom M M) (D : Depth A) (m : Meter A) : ℝ :=
  3 * F.pole m + 4 * m.cost D +
    (2 * s.P ^ (-10 * d.c k)) * m.cost (buffer A s)

lemma bill_nonneg (s : Stage k) (d : Grain) (F : RHom M M) (D : Depth A) (m : Meter A) :
    0 ≤ bill s d F D m := by
  unfold bill
  have := F.pole_nonneg m
  have := m.cost_nonneg D
  have := m.cost_nonneg (buffer A s)
  positivity

lemma sum_bill (s : Stage k) (d : Grain) (F : RHom M M) (D : Depth A) :
    ∑' v : IPlace K, bill s d F D (A.shiftAt K (.infinite v)).zone ≤ bill s d F D ⊤ := by
  let V (v : IPlace K) := A.shiftAt K (.infinite v)
  let := Fintype.ofFinite (IPlace K)
  let J : Finset (IPlace K) := Finset.univ
  have pair : (J : Set _).Pairwise fun i j => (V i).Coprm (V j) :=
    fun _ _ _ _ h => A.shiftAt_coprm K (mt Place.infinite.inj h)
  have bcost (Z) : ∑ i ∈ J, (V i).zone.cost Z ≤ (⊤ : Meter A).cost Z := by
    unfold Meter.cost
    rw [Shift.fee_split pair]
    exact le_add_of_nonneg_left ((Shift.residual J V).cost_nonneg Z)
  rw [tsum_fintype]
  unfold bill
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  gcongr
  · exact RHom.sum_pole_le pair F
  · exact bcost _
  · exact bcost _

lemma bill_le (K : Level) (ready : Ready s) (F : RHom M M) (D : Depth A)
    (fp : F.pole ⊤ ≤ 10 * strength s * s.P ^ (-3 * d.c k))
    (dc : D.cost ≤ 2 * strength s * s.P ^ (-3 * d.c k)) :
    bill s d F D ⊤ ≤ 100 * strength s * s.P ^ (-3 * d.c k) := by
  unfold bill
  have np : 0 ≤ 3*s.L*strength s := by have := strength_pos s; positivity
  rw [Meter.top_cost, Meter.top_cost, buffer, ← Tariff.depth_infinity A K np,
    Tariff.depth_cost _ (Tariff.infinity_nonneg _ np), Tariff.total_infinity]
  linarith only [ready.err d,fp,dc,F.pole_nonneg ⊤]

namespace Run

variable [Neutral M] {μ : Mesh s} {P : Simulator K probe M}
variable {p : Packet d b menu} (r : Run μ p P)


variable {h β : Tariff K} (g : Angle μ h)

private lemma clip (F : RHom M M) (m : Meter A) (i j : Set p.Site) :
    (r.adapt g (r.rig.sites.rat.sel j * F * r.rig.sites.rat.sel i)).pole m ≤
      (r.adapt g F).pole m := by
  have cheap (i) : (r.adapt g (r.rig.sites.rat.sel i)).pole m = 0 := by
    unfold adapt onto
    rw [(r.split g).lattice_conj_sel (r.full g), Blocks.rat_sel, RHom.pole_map]
  rw [map_mul,map_mul]
  apply (RHom.pole_mul_le ..).trans
  rw [cheap,add_zero]
  apply (RHom.pole_mul_le ..).trans
  rw [cheap,zero_add]

private lemma offsite (bp : 0 ≤ β) {F : RHom M M} {W : BoardMat p.axis.lab K}
    {v : FPlace K} (track : r.S.Tracks v W F) {w : IPlace K} (i j : Set p.Site)
    {B C : BoardMat p.axis.lab K}
    (b : p.GoodMul B w β h) (c : p.GoodMul C w β h)
    (low : let X := p.select (· ∈ j) * W * p.select (· ∈ i)
           Low (X - B * X * C) (s.P ^ (-10 * d.c k))) :
    let m := (A.shiftAt K (.infinite w)).zone
    (r.adapt g (r.rig.sites.rat.sel j * F * r.rig.sites.rat.sel i)).debt m 0 (buffer A s) ≤
      bill s d (r.adapt g F) ((g.fare β).depth A) m := by
  intro m
  refine rectangle _ _ _ _ _ _ _ _ (r.clip g F m i j) (r.local_fee g bp b) (r.local_fee g bp c) ?_
  have proj (i) : r.S.Tracks v (p.select (· ∈ i)) (r.rig.sites.rat.sel i) := by
    rw [sites_sel]
    exact r.S.tracks_eval v (moderate_project _)
  have x := ((proj j).mul track).mul (proj i)
  rw [← map_mul,← map_mul,← map_sub,adapt,RIso.rank_conj]
  exact ((x.sub (((r.S.tracks_eval v b.1).mul x).mul (r.S.tracks_eval v c.1))).rank low).trans
    (by rw [r.m_one,mul_one])

lemma certified [AddCommGroup Y] (ready : Ready s) : r.Certified := by
  intro B C e v cmp bu cu
  obtain ⟨bl,cl,β,h,bp,hp,bt,ht,bs,cs,site⟩ := cmp
  obtain ⟨g⟩ := Angle.exists_of_small (μ := μ) hp
    ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans ready.small)
  let D := (g.fare β).depth A
  let F := (r.S.auto C * (r.S.auto B)⁻¹).hom
  have track : r.S.Tracks v (C * B⁻¹) F :=
    (r.S.tracks_auto (moderate_slanted hp cs) cu).mul
      (r.S.tracks_auto_inv (moderate_slanted hp bs) bu)
  have pole : (r.adapt g F).pole ⊤ ≤ 10 * strength s * s.P ^ (-3 * d.c k) := by
    apply (r.pole_ratio g bp bu cu bl cl bs cs).trans
    linarith only [g.fare_total bt,Tariff.total_nonneg (g.fare_nn bp)]
  refine ⟨r.lat g, (fun w => bill s d (r.adapt g F) D (A.shiftAt K (.infinite w)).zone),
    r.full g,r.split g,r.pitch g,pole,fun _ => bill_nonneg ..,?_,?_⟩
  · apply (sum_bill ..).trans
    apply bill_le K ready _ _ pole
    simpa only [D, Tariff.depth_cost _ (g.fare_nn bp)] using g.fare_total bt
  · intro w
    obtain ⟨cells,t⟩ := site w
    refine ⟨cells,fun i j far => ?_⟩
    obtain ⟨_,_,x,y,z⟩ := t i j far
    exact r.offsite g bp track _ _ x y z

end Run

theorem finish (k : Knob) : ∀ᶠ s in k.life, Lifting.{u} s := by
  filter_upwards [ready k] with s ready
  intro A _ world K Y _ b J _ d menus p
  obtain ⟨f⟩ := exists_festival world K (fun j => (p j).axis)
  obtain ⟨μ⟩ := mesh_exists s
  let r (j) : Run μ (p j) f.pilot := ⟨f.sim j, f.align j, f.mass_one⟩
  exact ⟨f.M, μ.pilot f.pilot b, fun j => (r j).rig, f.neutral, f.mass_one,
    (fun j => (r j).lifted ((r j).certified ready)), fun i j ne =>
      (r i).across (r j) (fun h k => f.cross ne.symm h k)⟩

end Lifter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
