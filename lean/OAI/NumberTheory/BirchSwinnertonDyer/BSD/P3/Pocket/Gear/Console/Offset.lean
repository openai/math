module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Divide

/-!
# Increment calibration

At high enough depth the slot interval of `Capsule` realizes
the simultaneous kernel literally. Calibration respects the fixed-root
restrictions with offsets held fixed (zero offsets on new leaves).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Console

open _root_.CategoryTheory CategoryTheory Limits Common Raw SharedCat FM P4 P2 Stars Cabin Folio

private lemma identified {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    (S : Subobject X) (i : X ≅ Y) (f : Z ⟶ Y)
    (m : Mono f) (exact : ∀ x : El X, x ∈ S ↔ ∃ y, ap f y = ap i.hom x) :
    ∃ j : (S : C) ≅ Z, S.arrow ≫ i.hom = j.hom ≫ f := by
  have t := (FM.factors_iff S (f ≫ i.inv)).mpr fun y =>
    (exact _).mpr ⟨y,by simp⟩
  obtain ⟨g,e⟩ : ∃ g, g ≫ S.arrow = f ≫ i.inv := (S.factors_iff _).mp t
  have r : g ≫ (S.arrow ≫ i.hom) = f := by rw [← Category.assoc,e]; simp
  have : Mono g := mono_of_mono_fac r
  have : Epi g := by
    rw [FM.epi_iff_surjective]
    intro x
    obtain ⟨y,p⟩ := (exact _).mp (arrow_mem S x)
    refine ⟨y,injective_ap (S.arrow ≫ i.hom) ?_⟩
    rw [← ap_comp,r,ap_comp,p]
  have := isIso_of_mono_of_epi g
  exact ⟨(asIso g).symm,by rw [← r]; simp⟩

variable {g : Gear} (c : g.Console)
    {fee : ℝ} {pool : Set Window}
    {T U : Shape} {o : ℝ → Window} {d e : ℝ}

variable (f : g.Funds fee pool)
include f

@[reassoc]
private lemma straight (h : (g.field fee pool).Ok T d) (k : (g.field fee pool).Ok U e)
    (p : T.Path U) (r : T.root = U.root) (ge : e ≤ d)
    (u : c.upper h.sharp.slot d ≤ c.upper k.sharp.slot e) :
    c.A.res T d U e ≫ (c.hears k.sharp e).hom =
      (c.hears h.sharp d).hom ≫ Pro.const.map (hres c.air u) := by
  have heard : c.A.Heard T d U e :=
    (c.pitch f).path h k p (.same r (WithTop.coe_le_coe.mpr ge))
  refine ap_ext fun z => ?_
  obtain ⟨x,rfl⟩ := heard.epi z
  obtain ⟨y,w⟩ := c.represent h.sharp x
  rw [ap_comp,heard.read,ap_comp,c.calibrate (c.through w k.sharp p),c.calibrate w]
  exact c.carries _ _ _ r ge u y

section
omit f
variable (h : (g.field fee pool).Layer T o d)

lemma okPair : c.B.PairOK g.D h.toOk.sharp.slot.val (shades o) :=
  ⟨c.caseOf h.toOk.sharp,fun _ => IsLocallyConstant.const _,
    fun _ hi _ => h.over _ (Shape.star_leaf.mp hi)⟩

abbrev row :=
  c.B.pair g.D h.toOk.sharp.slot.val (shades o) (ticket g.S d)

abbrev seat := (c.row h).h1 c.air

private abbrev aisle : c.seat h ⟶ c.box h.toOk.sharp.slot d :=
  hres c.air ((c.okPair h).pair_le _)

private abbrev hush (i : ℝ) :=
  hres c.air ((c.okPair h).drop_le i (ticket g.S d))

include f

private lemma drop_zero (x : El (c.A.Q T d)) {i : ℝ} (hi : i ∈ T.leaves) :
    ap (c.A.res T d (T.set i (o i)) d) x = 0 ↔
      pap (c.hush h i) (ap (c.hears h.toOk.sharp d).hom x) = 0 := by
  have eq : c.upper (h.drop hi).sharp.slot d =
      c.B.upper g.D (h.toOk.sharp.slot.val.setWind i (shades o i)) (ticket g.S d) :=
    congrArg (c.B.upper g.D · _) (Shape.star_set ..)
  have kernel (B : Folio c.B.T)
      (e : c.upper (h.drop hi).sharp.slot d = B) (u : c.upper h.toOk.sharp.slot d ≤ B) :
      ap (c.A.res T d (T.set i (o i)) d) x = 0 ↔
        pap (hres c.air u) (ap (c.hears h.toOk.sharp d).hom x) = 0 := by
    subst B

    rw [← (injective_ap (c.hears (h.drop hi).sharp d).hom).eq_iff,map_zero,← ap_comp,
      c.straight f h.toOk (h.drop hi) (.set (h.over i hi)) rfl le_rfl u,ap_comp]
    rfl
  exact kernel _ eq _

private lemma kernel :
    Mono (c.aisle h) ∧
    imageSubobject (c.aisle h) =
      T.leaves.inf (fun i => kernelSubobject (c.hush h i)) := by
  obtain ⟨m,e⟩ := (c.okPair h).image_h1 g.M.ab (safe f h) (cash_in f h.toOk)
  refine ⟨m,e.trans ?_⟩
  simp_rw [Finset.inf_eq_iInf]
  exact iInf_congr fun i => iInf_congr_Prop (Shape.star_leaf) (fun _ => rfl)

private lemma calibration :
    ∃ i : c.A.K T o d ≅ Pro.const.obj (c.seat h),
      (c.A.inc T o d).arrow ≫ (c.hears h.toOk.sharp d).hom =
        i.hom ≫ Pro.const.map (c.aisle h) := by
  obtain ⟨m,e⟩ := c.kernel f h
  apply identified
  · infer_instance
  intro x
  change _ ↔ ∃ y, pap (c.aisle h) y = _
  rw [← asP_image,e,asP_fin_inf,c.A.mem_inc]
  exact forall₂_congr fun i hi =>
    (c.drop_zero f h x hi).trans (asP_ker ..).symm

/-- Increment identification. -/
@[no_expose] def calibrator (f : g.Funds fee pool) (h : (g.field fee pool).Layer T o d) :
    c.A.K T o d ≅ Pro.const.obj (c.seat h) :=
  (c.calibration f h).choose

@[reassoc] private lemma aligns :
    (c.A.inc T o d).arrow ≫ (c.hears h.toOk.sharp d).hom =
      (c.calibrator f h).hom ≫ Pro.const.map (c.aisle h) :=
  (c.calibration f h).choose_spec

/-- Calibration carries fixed-root restrictions to literal
H¹ restrictions. -/
lemma aligned (k : (g.field fee pool).Layer U o e)
    (adv : Advance h.toOk.sharp.slot.val (shades o) k.toOk.sharp.slot.val (shades o))
    (ge : e ≤ d) (u : c.row h ≤ c.row k) :
    c.A.rk o T d U e ≫ (c.calibrator f k).hom =
      (c.calibrator f h).hom ≫ Pro.const.map (hres c.air u) := by
  have r : T.root = U.root := adv.root
  have over : T.Over U.w :=
    fun i hi => adv.spoke i (Shape.star_leaf.mpr hi) 1
  have free : ∀ i ∈ U.face, i ∉ T.face → o i = 0 := by
    intro i m n
    have ne : i ≠ U.root := fun e => n (e.symm ▸ r ▸ h.root)
    exact congrFun (adv.zero i ⟨m,ne⟩ (fun l => n l.1)) 1
  have rk : c.A.rk o T d U e ≫ (c.A.inc U o e).arrow =
      (c.A.inc T o d).arrow ≫ c.A.res T d U e :=
    ((c.pitch f).plays h k adv.face r over (WithTop.coe_le_coe.mpr ge) free).rk

  have up := upper_le_of_spoke (c.okPair h).toCovers (c.okPair k).toCovers r adv.face
    adv.spoke (ticket_le g.S ge)
  have := (c.kernel f k).1
  rw [← cancel_mono (Pro.const.map (c.aisle k)),Category.assoc,Category.assoc,← aligns,
    ← Category.assoc,rk,Category.assoc,
    c.straight f h.toOk k.toOk (.strict adv.face r over) r ge up,aligns_assoc c f,
    ← Functor.map_comp,← Functor.map_comp]
  unfold aisle
  rw [hres_comp,hres_comp]

end

lemma shared (h : (g.field fee pool).Layer T o d)
    (k : (g.field fee pool).Ok U e)
    (p : T.Path U) (cost : (g.field fee pool).Guards T d U e)
    (share : T.Share o U) (x : c.A.E T.face) (hx : c.A.Clear T o d x) :
    c.A.read U e (c.A.via p.sub x) = 0 := by
  refine c.bleach f (c.fade f) h.toOk.sharp k p cost x fun b l q v => ?_
  have m : c.A.read T d x ∈ c.A.inc T o d := ((c.pitch f).clear_iff h).mp hx
  obtain ⟨z,zx⟩ := m
  rw [← zx,← ap_comp,← ap_comp,c.aligns_assoc f h,← Functor.map_comp]
  suffices c.aisle h ≫ c.cross v = 0 by rw [this,Functor.map_zero,comp_zero,ap_zero]
  have one := (c.okPair h).pair_le (ticket g.S d)
  unfold aisle hres cross
  rw [← Functor.map_comp,v.killed g.M.ab (Folio.sends _ one) _,Functor.map_zero]
  let mark := ∑ i ∈ T.leaves, c.B.seam ((T.atW o).star h.root) i
  have here : QSlot.Killed (c.B.Y g.M.ab k.sharp.slot.val) mark :=
    share.killed (c.caseOf h.toOk.sharp) (c.caseOf k.sharp) g.M.ab p
  have there : QSlot.Killed (c.B.Y g.M.ab b.val) mark :=
    here.res ((c.caseOf k.sharp).receives v.tgt g.M.ab l)
  apply there.mono

  change (mark : c.B.T) ≤ c.B.top g.D _ _ - (_ - _)
  rw [sub_sub_cancel]
  let coe : Cut c.B.T →+ c.B.T := { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (map_sum coe _ _).le

lemma epic {u : ℝ → Window}
    (h : (g.field fee pool).Layer T o d) (k : (g.field fee pool).Layer (T.atW u) o e)
    (le : T.Over u) (ge : e ≤ d) :
    Epi (c.A.rk o T d (T.atW u) e) := by
  have n : Narrow h.toOk.sharp.slot.val (shades o) k.toOk.sharp.slot.val (shades o) :=
    ⟨rfl,rfl,fun i hi _ => le i (Shape.star_leaf.mp hi),fun _ _ => rfl⟩
  have p : c.row h ≤ c.row k := n.pair_le (c.okPair h) (c.okPair k) (ticket_le _ ge)
  have : Epi (hres c.air p) :=
    n.epi_h1 g.M.ab (c.okPair h) (c.okPair k) (ticket_le _ ge)
  have z : Epi (c.A.rk o T d (T.atW u) e ≫ (c.calibrator f k).hom) := by
    rw [c.aligned f h k n.advance ge p]
    infer_instance
  rw [← Category.comp_id (c.A.rk ..),← Iso.hom_inv_id (c.calibrator f k),← Category.assoc]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Console
