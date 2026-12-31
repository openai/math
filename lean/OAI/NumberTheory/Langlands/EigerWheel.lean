module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Round.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tether
public import OAI.NumberTheory.Langlands.AG.HeightModel
import OAI.NumberTheory.Langlands.AG.Specializes
import OAI.NumberTheory.Langlands.AG.ValEnv.Extend
import OAI.NumberTheory.Langlands.AG.WPCone
import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
# Radial behavior and coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed Filter
namespace Eiger.Round

variable {f : Fan S}

lemma env_perfect (V : ValEnv R.k) [IsAlgClosed V.K] : PerfectRing V.R R.p :=
  V.closed_perfect _

variable {A : R.Alg} (i : Key S)

lemma vec_u (b : Slice S A) : (vec i b).u = core.proj _ _ (b i) := rfl

open Classical in
lemma vec_v (b : Slice S A) (j k) :
    landCoord (vec i b) j k =
      if (⟨j, k⟩:Key S) = i then 1 else core.proj _ _ (b ⟨j, k⟩) :=
  landCoord_vec ..

lemma shift_u (b : Slice S A) (r : R.Coord A) :
    (vec i (shift i b r)).u = (vec i b).u + core.proj _ _ r := by
  rw [vec_u, shift, ite_eq_left rfl, vec_u]
  exact map_add (core.proj _ _).hom _ _

lemma shift_v (b : Slice S A) (r : R.Coord A) (j k) :
    landCoord (vec i (shift i b r)) j k = landCoord (vec i b) j k := by
  rw [vec_v, vec_v, shift]
  split <;> rfl

section
variable [PerfectRing A R.p]

lemma represents_unique {z : S.LandVec A} {x y}
    (a : f.Represents z x) (b : f.Represents z y) : x = y :=
  (perfection.proj_bijective _).1 (a.eq.symm.trans b.eq)

lemma coord_surj : Function.Surjective (core.proj R.p A) := by
  intro x
  exact ⟨_, congrArg (fun j : A ⟶ A => j x) (core.lift_proj R.p (𝟙 A))⟩

lemma vec_surj (z : S.LandVec A) (hz : landCoord z i.1 i.2 = 1) :
    ∃ b, vec i b = z := by
  classical
  let u : Key S → A := fun j => if j = i then z.u else landCoord z j.1 j.2
  choose b e using fun j => coord_surj (u j)
  refine ⟨b, land_ext ((vec_u ..).trans ((e i).trans (ite_eq_left rfl))) ?_⟩
  intro j k
  erw [vec_v, e]
  unfold u
  split
  · subst i; exact hz.symm
  · rfl

end

lemma pivot [IsLocalRing A] {z : S.LandVec A} (r : z.Regular f.w) (h : ¬ IsUnit z.u) :
    ∃ i : Key S, IsUnit (landCoord z i.1 i.2) := by
  obtain ⟨j, a, ha⟩ := (WP.Vec.regular_iff.mp r).resolve_left h
  by_contra! hh
  let L : (S.Seat j →₀ A) →ₗ[A] A := z.v j
  have m (b) : L b ∈ IsLocalRing.maximalIdeal A := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
    | single k x =>
      have e : Finsupp.single k x = x • Finsupp.single k (1:A) := by simp
      rw [e, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hh ⟨j, k⟩)
  exact (m a) ha

lemma normalize (f : Fan S) (V : ValEnv R.k) [IsAlgClosed V.K]
    (z : S.LandVec V.R) (h : IsUnit (landCoord z i.1 i.2)) :
    ∃ (b : Slice S V.R) (s : V.R), IsUnit s ∧ vec i b = z.scale f.w s := by
  obtain ⟨a, e⟩ := h.exists_left_inv
  have p := (f.b i.1).pos
  obtain ⟨x, g⟩ := IsAlgClosed.exists_pow_nat_eq (V.ι a) p
  obtain ⟨s, rfl⟩ := Fan.env_root V _ p x a g
  have k := V.inj ((map_pow V.ι.hom s _).trans g)
  let := env_perfect V
  subst a
  have us : IsUnit s := by
    rw [isUnit_iff_dvd_one]
    exact (dvd_pow_self _ p.ne').trans ⟨_, e.symm⟩
  obtain ⟨b, g⟩ := vec_surj i (z.scale f.w s) ((landCoord_scale ..).trans e)
  exact ⟨b, s, us, g⟩

lemma scale_u (f : Fan S) (z : S.LandVec A) (s) :
    (z.scale f.w s).u = s * z.u := rfl

lemma joggle {V : ValEnv R.k} {u d : V.R} (h : ¬ u ∣ d) : (u+d) ∣ d := by
  cases ValuationRing.dvd_total u (u+d) with
  | inl p => exact False.elim (h ((dvd_add_right dvd_rfl).mp p))
  | inr p => exact (dvd_add_right p).mp dvd_rfl

end Eiger.Round
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space _root_.CategoryTheory
variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {p : Parameter G}

lemma Parameter.Touch.close_center (a : p.Touch) :
    ∃ b : p.Touch, b.center = a.center ∧ IsAlgClosed b.A.K := by
  obtain ⟨V, ⟨e⟩, h⟩ := a.A.extend_algClosed
  refine ⟨⟨V, X.map e.r a.x, ?_, ?_⟩, ?_, h⟩
  · rw [← p.map]
    exact e.ne_r a.hx
  · rw [← p.map]
    exact (e.val_r a.hx).trans a.norm
  · change point (X.map e.r a.x) _ = point a.x _
    rw [point_map]
    refine congrArg (point a.x) ?_
    let := e.isLocal_r
    ext x
    change ¬ IsUnit (e.r.hom.toRingHom x) ↔ ¬ IsUnit x
    rw [isUnit_map_iff]

lemma ValEnv.center_stays_app (V : ValEnv k) {Y : Space k} (a : Y ⟶ X) (x : Y V.R) :
    V.center (a.app x) = ptMap a (V.center x) := by
  simp [center]

lemma ValEnv.center_stays (V : ValEnv k) {Y Z : Space k}
    (a b : Y ⟶ X) (i : Z ⟶ X) (x : Y V.R)
    (h : V.center (a.app x) ∈ Set.range (ptMap i))
    (e : ∀ {A} (y : Y A) (z : Z A), a.app y = i.app z → b.app y = a.app y) :
    V.center (b.app x) = V.center (a.app x) := by
  rw [center_stays_app] at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨y, hy, -⟩ := (pb.isPullback a i).exists_pt _ _ hz.symm
  have eq : pb.fst a i ≫ b = pb.fst a i ≫ a :=
    hom_ext fun _ t => e _ _ t.2
  rw [center_stays_app, center_stays_app, ← hy, ← ptMap_comp, ← ptMap_comp, eq]

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed Filter
namespace Eiger.Round

variable {f : Fan S}
    {O : Layer S} {h : 0 < (O.level:ℕ∞)}
    {T : Trait S} {N : Precision S} {P : Needle O h T f}

namespace Scope

variable {v : Slice S ⟶ f.land} {s : Scope P.lift v}
    {D : Dial S} {d : s.space ×ₛ R.line ⟶ P.space} {i : Key S}

lemma Stays.test [ChartedAPI R.k] [FloatAPI R.toGround] [DeltaAPI R.toGround]
    (c : s.Clear) (e : s.Stays i D d) :
    P.farm.Test ((s.probe i D).link d) where
  toFine := (s.fine i D c).link e.1
  tended := s.tended i D c d
  projects _ u x eq := by
    refine ⟨x ≫ P.farm.special.gd.id, ?_, ?_⟩
    · exact hom_ext fun _ _ => P.farm.special.gd.src_id _
    · apply hom_ext
      intro A w
      have hz := congrArg (fun f => f.app w) eq
      change P.farm.spIncl.app (x.app w) = s.project.app (u.app w).1 at hz
      have ht : s.job.t.app (u.app w).1 = (0 : R.Coord A) :=
        (congrArg P.farm.t.app hz.symm).trans (P.farm.t_spIncl _)
      exact (congrArg P.farm.spIncl.app (P.farm.special.gd.tgt_id _)).trans
        (hz.trans (e.2 _ _ ht).symm)

lemma Stays.center (e : s.Stays i D d) (cl : P.farm.Climate)
    (V : ValEnv R.k) (x : s.space V.R) (r : R.Coord V.R)
    (hr : P.farm.param.RootPoint (V.center (s.project.app x))) :
    V.center (d.app (x, r)) = V.center (s.project.app x) := by
  refine V.center_stays (prod.fst ≫ s.project) d P.farm.spIncl (x, r) ?_ ?_
  · erw [cl.range]; exact hr.1
  · intro A y z hz
    exact e.2 _ _ ((congrArg P.farm.t.app hz).trans (P.farm.t_spIncl _))

end Scope

def Roams (P : Needle O h T f) : Prop :=
  ∀ (V : ValEnv R.k) [IsAlgClosed V.K] (x : P.space V.R)
    (_hx : P.farm.param.val x ≠ 0)
    (i : Key S) (b : Slice S V.R)
    (_rep : f.Represents (vec i b) (P.dir.app x)) (r : R.Coord V.R),
    ∃ y : P.space V.R,
      P.sil.map.app y = P.sil.map.app x ∧
      f.Represents (vec i (shift i b (f.gnat (P.sil.t.app x) * r))) (P.dir.app y) ∧
      P.Same V x y ∧
      (P.farm.param.RootPoint (V.center x) → V.center y = V.center x)

namespace Roams

lemma rounded [RowsAPI R.k] (a : Roams P) (c : P.farm.Climate) : P.Rounded := by
  intro p hr
  obtain ⟨t, ht⟩ := hr.touch c.charted c.normal c.dense
  obtain ⟨v, hv, H⟩ := t.close_center
  have e := hv.trans ht
  obtain ⟨z, hz⟩ := f.exists_represents v.A (P.dir.app v.x)
  by_cases h : IsUnit z.u
  · exact ⟨v, z, e, H, hz, h.dvd⟩
  obtain ⟨i, hi⟩ := pivot hz.regular h
  obtain ⟨b, s, hs, eb⟩ := normalize i f v.A z hi
  have hb : f.Represents (vec i b) (P.dir.app v.x) := eb.symm ▸ hz.scale hs
  by_cases l : (vec i b).u ∣ P.drift v.x
  · exact ⟨v, _, e, H, hb, l⟩
  obtain ⟨y, ym, yb, -, yc⟩ := a v.A v.x v.hx i b hb 1
  rw [mul_one] at yb
  have yt : P.sil.t.app y = P.sil.t.app v.x := congrArg O.t.app ym
  have yp : P.farm.param.val y = P.farm.param.val v.x :=
    congrArg (core.proj R.p _) yt
  let w : P.farm.param.Touch :=
    ⟨v.A, y, yp.symm ▸ v.hx, yp.symm ▸ v.norm⟩
  refine ⟨w, _, (yc ?_).trans e, H, yb, ?_⟩
  · show P.farm.param.RootPoint v.center; exact e.symm ▸ hr
  · change (vec i _).u ∣ P.drift y
    rw [shift_u, Needle.drift, yt]
    exact joggle l

lemma radial (a : Roams P) (u : (f.baseJob O).param.Transport P.base) : P.Radial := by
  intro V _ x y z w e hz hw coord pivot' dv hx hy
  obtain ⟨i, k, g⟩ := pivot'
  let j : Key S := ⟨i, k⟩
  obtain ⟨b, s, hs, eb⟩ := normalize j f V z g
  have hb : f.Represents (vec j b) (P.dir.app x) := eb.symm ▸ hz.scale hs
  obtain ⟨l, hl⟩ := dv
  let := env_perfect V
  obtain ⟨r, hr⟩ := coord_surj (l * s)
  obtain ⟨p, pm, pb, ps, -⟩ := a V x hx j b hb r
  have key : vec j (shift j b (f.gnat (P.sil.t.app x)*r)) = w.scale f.w s := by
    apply land_ext
    · rw [shift_u, eb, scale_u, scale_u]
      rw [show core.proj R.p V.R (_ * r) = P.drift x * core.proj R.p V.R r from
        map_mul (core.proj _ _).hom _ _, hr, ← mul_assoc (P.drift x), ← hl]
      ring
    · intro m n
      rw [shift_v, eb, landCoord_scale, landCoord_scale, coord]
  rw [key] at pb
  have eq : P.base.app p = P.base.app y :=
    Prod.ext (pm.trans e) (represents_unique pb (hw.scale hs))
  have same : p = y := (u V (P.base.app y) hy).unique eq rfl
  subst p
  exact ps hx hy

end Roams

namespace Telescope

variable (t : Telescope f)

variable [ChartedAPI R.k] [VistaAPI S] [TerrainAPI S]
    [FloatAPI R.toGround] [LandAPI S]
    [LiftAPI R.toGround] [DeltaAPI R.toGround]

lemma tested (o : O.Valid) (p : (t.kit T N).Takes P) : (t.kit T N).Tested P := by
  obtain ⟨m, l⟩ := p.lifts.exists
  refine (eventually_gt_atTop m).mono ?_
  intro n lt q hq dst ed fine
  obtain ⟨i, rfl⟩ := (t.mem ..).mp hq
  have s := t.clear i o p.toNoble
  obtain ⟨k⟩ := Dial.closer T N f lt
  have b := f.base_clean o
  obtain ⟨d, e⟩ := Scope.stays i _ k s b p.toNoble
    (l _ ((t.mem ..).mpr ⟨_, rfl⟩))
  have eq : d = dst :=
    p.toNoble.unique b fine.toClean (Job.away_of_t _ _ _ rfl) e.1 ed
  subst dst
  exact e.test s

variable [ClimateAPI S] [LinkAPI R.toGround]

lemma roams (o : O.Valid) (p : (t.kit T N).Takes P) (c : P.farm.Climate) : Roams P := by
  intro V _ x hx i b rep r
  have s := t.clear i o p.toNoble
  let := env_perfect V
  obtain ⟨u, rfl, rfl⟩ := s.values V x b hx (represents_unique rep (t.sees i b))
  obtain ⟨m, l⟩ := p.lifts.exists
  obtain ⟨d, e⟩ := Scope.stays i _ (Dial.shy T N f m) s (f.base_clean o) p.toNoble
    (l _ ((t.mem ..).mpr ⟨_, rfl⟩))
  have eq := congrArg (fun j => j.app (u, r)) e.1
  refine ⟨d.app (u, r), (Prod.mk.inj eq).1, ?_, ?_, e.center c V u r⟩
  · rw [(Prod.mk.inj eq).2]
    exact t.sees ..
  · exact fun _ _ => c.agree_eval (e.test s) V (u, r) _ _

variable [HeightTransportAPI R.k] [RowsAPI R.k]

lemma goals (T : Trait S) (N : Precision S) :
    (t.kit T N).RadialGoals T N where
  toWorks := t.works T N
  radial _ o c p := by
    have r := t.roams o p c
    exact ⟨t.tested o p, r.rounded c, r.radial
      (p.proper.transport p.charted (f.base_clean o).charted p.iso)⟩

theorem radialAPI [ScopeAPI S] : RadialAPI S where
  kit T N f := (ScopeAPI.exists_tele f).elim fun t => ⟨_, t.goals T N⟩

end Telescope
end Eiger.Round
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
