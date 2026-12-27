module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Boiler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece.CuspRat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Cupola
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Willow.Circlet


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open _root_.CategoryTheory CategoryTheory Common Hodge Plate Filter
open Esis Garden Polar Y Fleece
open Vista (qq)
open Cross Pin Trickle Drop Willow

variable {p : Nat.Primes} {s : Stair p} {t : Tail s} (k : Kite t) {a : ℕ}
variable (Φ : Sea p ≃+* ℂ)

namespace Drop.Willow

open Edge UpperHalfPlane

/-! ## Expansions for theta and V -/

variable {m n : ℕ} (c : Smoother s)

def cupTheta (P : Tile (s.D m)) (M : Label (s.D m)) : (Rift p)ˣ :=
  Additive.toMul ((unit c.c P).hom.app _ (cusp Φ M))

lemma edge {P : Tile (s.D m)} (h : P ≠ 0) :
    Edging Φ (s.D m) (fun M τ => thetaAt c.c τ (spot M P)) (fun M => cupTheta Φ c P M) where
  mists M :=
    (val_cusp Φ qq.emb M (unit c.c P ≫ QP.gmIncl _)).cong
      fun τ => unit_rootPt c.coprime6 (tile_ne (c.coprime m) h) _ _ τ.im_pos
  roll {_} d {_} ht g M := by
    let f := unit c.c P ≫ QP.gmIncl _
    have u := roll_cusp Φ d ht g M
      ((vine _ 0).space.mkFunc (fun x => f.hom.app _ x) (fun i w x => f.hom.naturality i w x))
    simp only [Sch.eval_mkFunc] at u
    exact u

lemma slope_exists (P : Tile (s.D m)) :
    ∃ d, Edging Φ (s.D m) (fun M τ => V c.c P M τ) d := by
  rw [show (fun M (τ : ℍ) => V c.c P M τ) = fun M τ => Vmer c.c P M τ by
    funext M τ; exact (Vmer_apply ..).symm]
  exact edging_one Φ (s.large m) (V_weight ..) (V_hol _ _)

def chalice (s : Stair p) : Goblet Φ s where
  theta := cupTheta Φ
  d c P := (slope_exists Φ c P).choose
  theta_edge {_} c {_} h := edge Φ c h
  theta_inv {m} c {P} h M := by
    have u := mists_cusp Φ qq.emb M ((vine _ 0).space.mkFunc
      (fun {R} _ _ x => ((Additive.toMul ((unit c.c P).hom.app _ x) : Rˣ)⁻¹).val)
      (fun i w x => by rw [(unit c.c P).hom.naturality]; rfl))
    simp only [Sch.eval_mkFunc] at u
    refine u.cong fun τ => ?_
    rw [Units.val_inv_eq_inv_val]
    exact congrArg Inv.inv (unit_rootPt c.coprime6 (tile_ne (c.coprime m) h) _ _ τ.im_pos)
  slope {_} c {_} _ := (slope_exists Φ c _).choose_spec

/-! ## Attach to the cup -/

abbrev sprayPoint (M : Label (s.D a)) : qq.pt (vine (s.D a) 0) :=
  (vine _ 0).space.map (Φ.toRingHom.comp (algebraMap _ _)) (Subsingleton.elim ..) (cusp Φ M)

local notation "G" => chalice Φ s

def label (M : Label (s.D (a+n))) := poured Φ (windth s a n) (bud_pow n (Sea.S p)) M

lemma taste (P : Tile (s.D (a+n))) (M : Label (s.D (a+n))) :
    Φ (sip n ((G).theta c P M)) = gmVal qq.emb (qq.map (unit c.c P) (label Φ M)) := by
  unfold Vista.map label poured
  rw [(unit c.c P).hom.naturality]
  rfl

variable {z : Sheet p (vine (s.D a) 0) qq.emb}

def banner (send : ∀ n, (k.pool qq a n).Sends (z n))
    (f : Flute s a) {J : Subgroup (Gp p)} (B : Balcony Φ s a (Gust J)) (n : ℕ) :
    Pennon (shuttle k f G B n) (sprayPoint Φ B.M) (z n) where
  X := _
  f := down (stalk s a n) 0
  hf := down_cover ..
  a := unit t.l.c (k.P _)
  b := unit t.r.c (s.Q _)
  d := s.halo qq (s.pitch (Nat.le_add_left ..) (-1))
  twist := MonoidHom.ext fun _ => s.pitch_cancel (Nat.le_add_left ..) _
  dye := _
  ink := s.ink_halo ..
  sends := send _
  y i := label Φ i.val
  labels := by
    have h := labels_poured Φ (windth s a n) (bud_pow n (Sea.S p)) (stalk s a n)
      ((s.add a n).trans (mul_comm ..)) B.M
    refine ⟨fun (i j : B.I n) e => ?_, fun y => (h.all y).trans ?_⟩
    · exact Balcony.I.ext (congrArg Subtype.val (h.inj (a₁:=⟨_,i.base⟩) (a₂:=⟨_,j.base⟩) e))
    · exact ⟨fun ⟨⟨_,e⟩,u⟩ => ⟨⟨_,e⟩,u⟩, fun ⟨⟨_,e⟩,u⟩ => ⟨⟨_,e⟩,u⟩⟩
  smul_y _ _ := whirl_poured ..
  first _ := taste ..
  second _ := taste ..
  dye_y i := by
    rw [label,phase_poured,Stair.pitch_neg_one,Shuttle.low]
    change _ = ZMod.castHom _ _ (Balcony.ink i)
    rw [Balcony.ink,Balcony.orient,← map_inv]
    exact DFunLike.congr_fun (ZMod.castHom_comp
      (pow_dvd_pow _ (le_plies ..)) (full_width s a n)).symm _

lemma trims (hs : ∀ n, (k.pool qq a n).Sends (z n)) (M : Label (s.D a)) :
    Trims Φ (sprayPoint Φ M) z (vow k G M) := by
  refine ⟨_, finial_near Φ (s.D a), fun J hJ => ?_⟩
  let B : Balcony Φ s a (Gust J) := ⟨M,fun g => hJ g.prop g rfl⟩
  constructor
  · intro g
    rw [sprayPoint,← poured_one,whirl_poured,B.fixed,mul_one]
  · obtain ⟨f,-⟩ := exists_flute s a (6 * t.l.c * t.r.c)
    exact ⟨_,_,_,_,loom k f G B,(fore k f).cost_ne,(aft t f).cost_ne,centered k f G B,
      fun n => ⟨_,⟨banner k Φ hs f B n⟩⟩⟩

/-! ## Expansion of the rational differential -/

open Modular.GF

local notation "D₀" => s.D a
local notation "R" => garment t.l.c t.r.c (k.P a) (s.Q a)

lemma sprig (M : Label D₀) (g : Shore D₀) :
    Mists Φ D₀ (fun τ => Shore.eval M τ g) (val (staff g) (cusp Φ M)) :=
  (val_cusp Φ qq.emb M (staff g)).cong fun τ =>
    DFunLike.congr_fun (tip_root _ _ τ.im_pos) g

lemma match_cusp (M : Label D₀) :
    Rift.theta (val (R).j (cusp Φ M)) ≠ 0 ∧
      val (R).b (cusp Φ M) * vow k G M =
        val (R).a (cusp Φ M) * Rift.theta (val (R).j (cusp Φ M)) := by
  have hj (τ : ℍ) : val (R).j (rootPt qq.emb M τ) = F.j.mer τ := by
    change tip _ (Shore.j _) = _
    rw [tip_root _ _ τ.im_pos,Shore.eval_eq,Shore.mer_j,ofComplex_apply]
  obtain ⟨hj,hne⟩ := theta_cusp Φ qq.emb M (R).j hj
  refine ⟨hne, ?_⟩

  have hD : Mists Φ D₀ (fun _ => (D₀ : ℂ)) D₀ := by simpa using
    (Mists.C (Φ:=Φ) (D:=D₀) (D₀ : Cp p))
  have hv := (((G).slope t.l (k.P_ne_zero a)).mists M).mul
    (((G).slope t.r (s.Q_ne_zero a)).mists M)
  have h : val (R).b (cusp Φ M) * ((D₀ : Rift p) * vow k G M) =
      D₀^2 * val (R).a (cusp Φ M) * ((D₀ : Cp p)⁻¹ • Rift.theta (val (R).j (cusp Φ M))) := by
    rw [vow_mul]
    refine ((sprig Φ M _).mul hv).unique ((((hD.pow 2).mul (sprig Φ M _)).mul hj).cong ?_)
    intro τ
    rw [← wool_spun,mul_assoc]
  have mul (y : Rift p) : (D₀ : Cp p) • y = (D₀ : Rift p) * y := by
    rw [Algebra.smul_def,map_natCast]
  apply smul_right_injective _ (NeZero.ne (D₀ : Cp p))
  beta_reduce
  rw [mul,mul_left_comm,h,sq,mul_assoc,mul_assoc,mul_left_comm (D₀:Rift p) (val _ _),
    ← mul, ← mul, smul_inv_smul₀ (NeZero.ne _)]

end Drop.Willow

/-- Unprojected, at full level. For a compatible edge of the pool classes:
on the good locus, the cyclotomic-log coefficient of the augmented
differential is given by garment (matching coat off finite). -/
public theorem Kite.contains (align : Aligned Φ)
    {z : Sheet p (vine (s.D a) 0) qq.emb}
    (whole : Whole z) (sends : ∀ n, (k.pool qq a n).Sends (z n)) :
    Contains (intake Φ) (vein z) (garment t.l.c t.r.c (k.P a) (s.Q a)) := by
  refine criterion (dim_vine ..) _ (garment_fin ..) z whole (fun n => (sends n).lc)
    ?_ Φ align (cusp Φ) (vow k (chalice Φ s))
    (cusp_separates Φ) (cusp_near Φ)
    (fun M => (match_cusp k Φ M).1) (fun M => (match_cusp k Φ M).2)
    (trims k Φ sends)
  intro n g h
  rw [(sends n).cocycle,k.tw_pool]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
