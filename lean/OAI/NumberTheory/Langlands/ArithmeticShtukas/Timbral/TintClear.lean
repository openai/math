module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbOp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Rail
import OAI.NumberTheory.Langlands.Wires.Free

/-! # Rich stock in a Year -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open scoped Ac
open LatticeModifications LatticeModifications.Place Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin)

local notation "R" => Slide.rig (t.slide a) c.V
local notation "L" => c.V.brew fun _ => m.A

lemma ok_iff {w : ℝ} {X Y : (R).actor.N} (f : (R).actor.W.Mat X Y) :
    (t.dye v a c).ok w ((R).actor.W.mop f) ↔ (R).Displayed w ((R).actor.W.coeff f w) := by
  refine forall_congr' fun z => ?_
  exact Spree.op_print_op_iff (((v.valid a).holds c.V).ep_scalar z)

lemma pays_iff {w : ℝ} {X Y : (R).actor.N} (f : (R).actor.W.Mat X Y) :
    (t.dye v a c).pays w ((R).actor.W.mop f) ↔ (R).Robust w ((R).actor.W.coeff f w) :=
  forall_congr' fun z => Spree.op_covers_op_iff (((v.valid a).holds c.V).ep_scalar z)

lemma static_pays (w : ℝ) {X Y : (L).op.N} (f : (L).op.W.Mat X Y) :
    (t.dye v a c).pays w ((R).static.op.mat f) := by
  let g := (L).W.munop f
  change (t.dye v a c).pays w ((R).actor.W.mop ((R).static.mat g))
  rw [t.pays_iff, ← Emb.arr_coeff]
  exact ((v.valid a).holds c.V).static_robust _

lemma bright (w : ℝ) (X : (R).actor.op.N) (p : Sb ((R).actor.op.W.eval w X)) :
    ∃ f : (R).actor.op.W.Mat X X, (t.dye v a c).pays w f ∧ ((R).actor.op.W.coeff f w).range = p := by
  obtain ⟨f,h,k⟩ := ((v.valid a).holds c.V).cogenerator w X.unop p.unop
  obtain ⟨f,rfl⟩ := (R).actor.W.lift f
  refine ⟨_, (t.pays_iff v a c f).mpr k, ?_⟩
  change ((R).actor.W.coeff f w).op.range = _
  rw [← Sb.op_ker, h]
  exact Sb.op_unop p


variable [QLinear B.N]

lemma medium_clear (w : ℝ) : (t.medium v a c w).Clear where
  move m _ _ _ h := Dye.ok.move h m
  full X Y e := by
    obtain ⟨j⟩ := (L).op.W.iso_of_rank_eq (X := X) (Y := Y) e
    let ψ := (R).static.op
    let i := { hom := ψ.mat j.hom
               inv := ψ.mat j.inv
               hom_inv := by erw [← Emb.mat_seq, j.hom_inv, Emb.mat_aid]
               inv_hom := by erw [← Emb.mat_seq, j.inv_hom, Emb.mat_aid] : IsoA _ _ }
    exact ⟨i, (t.static_pays v a c w j.hom).ok, (t.static_pays v a c w j.inv).ok⟩
  handles r hr := by
    obtain ⟨r,rfl,k⟩ := c.V.store_tiny_lift (fun _ => m.A.S) hr
    choose F rk s hs using fun i => m.A.handles _ (k i)
    let G := c.V.feed (fun _ => m.A) F ⟨1,.of_forall fun i => (rk i).le⟩
    let g := c.V.bmat (fun _ => m.A) G G s
    refine ⟨G.op, tendsto_nhds_unique (c.V.tendsto_brew_rank _ G) ?_, _,
      (t.static_pays v a c w ((L).W.mop g)).ok, ?_⟩
    · change Filter.Tendsto (fun i => m.A.W.rank (F i)) _ _
      simpa only [rk] using tendsto_const_nhds
    · suffices hh : (R).actor.op.R.stored.IsHandle (c.V.cls r)
          ((R).actor.W.mop ((R).static.mat g)) from
        ⟨hh.supports, hh.invol, hh.release⟩
      apply (R).actor.R.isHandle_of_outOp
      exact (Showroom.static_handle ((v.valid a).holds c.V) r (X := G) s hs).op

omit [Blend] in
lemma cabin_minusQ (m : Actual B p) (c : Cabin) :
    QLinear (c.V.brew fun _ => m.A).op.C := by
  let := (m.emb.seq (c.V.bconst m.A)).qLinear_codomain
  let := (c.V.brew fun _ => m.A).qLinear
  exact inferInstanceAs (QLinear (c.V.brew fun _ => m.A).C.op)

theorem stock_full (w : Height) : (t.paletteStock v a c w).Full := by
  let : QLinear (t.dye v a c).B.C := cabin_minusQ m c
  let : QLinear (t.actor a c).op.C := (t.root a c).minusQ
  exact (t.dye v a c).full w (t.medium_clear v a c w) (t.bright v a c w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
