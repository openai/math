module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.RationalK.Interface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Ch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Bank.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Uniform.SquareSlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Matrix


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open BSDSpec.RegImage Slat
open VRep Dia Paint

variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)

structure Peel (d : ℕ) where
  A : VB (QP.spec a ha)
  skirt : Skirt (Table A)
  ink : skirt.D.Ink d
  const : VB (QP.spec a ha)
  r : ℕ
  chart : Table A ⥤ SingleObj (SquareGL R r)
  frame : Nonempty ((banquet A).prod (fixed (Table A) const) ≅
    (matrix a ha r).pre chart)
  bank : Bank (SquareGL R r)
  lift : skirt.D.map chart ⟶ᵈ bank.dia
  aug : bank.coda.fetch lift = skirt.ends.tag chart

namespace Peel

variable {a ha} {d : ℕ} (p : Peel a ha d)

/-- Vertical sample (includes sampling sign). -/
def paint : V (VB (QP.spec a ha)) d :=
  run (dine p.A) (p.skirt.sample d p.ink)

/-- Cycle on Bank. -/
def rolled : p.bank.dia.Ink d :=
  (p.ink.tag p.chart).push p.lift

theorem of_sample (A : VB (QP.spec a ha)) (s : Skirt (Table A)) (z : s.D.Ink d) :
    ∃ p : Peel a ha d, p.paint = run (dine A) (s.sample d z) := by
  obtain ⟨B,r,e⟩ := VB.exists_complement A
  obtain ⟨K,i⟩ := Cameo.presents (F := (banquet A).prod (fixed (Table A) B))
    (VB.matrixAut a ha (Fin r)) (fun _ => e)
  obtain ⟨C,u,h⟩ := Bank.lifts (s.ends.tag K) s.nonneg
  exact ⟨⟨A,s,z,B,r,K,i,C,u,h⟩,rfl⟩

@[elab_as_elim]
theorem induction {motive : V (VB (QP.spec a ha)) d → Prop} (x)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (c : ℚ) x, motive x → motive (c • x))
    (peel : ∀ p : Peel a ha d, motive p.paint) : motive x := by
  induction x using table_ind with
  | zero => exact zero
  | add => exact add _ _ ‹_› ‹_›
  | seat A y =>
    induction y using Skirt.induction with
    | smul _ _ h => rw [map_smul]; exact smul _ _ h
    | sample s z =>
      obtain ⟨q,e⟩ := of_sample A s z
      exact e ▸ peel q

private theorem stitch_eq {C : Type 1} [Category.{0} C]
    {S : QP ℚ} [ConnectedSpace S.space.scheme.left] {r s : ℕ}
    {F H : VRep (still C S)} (g : F.Rank r) (h : H.Rank s)
    {D : Dia C} (z : D.Ink d) (b : D.Ends) (e : F ≅ H) (i : C) :
    g.stitch z b = h.stitch z b := by
  obtain rfl := VB.Rank.same_tint (S := S) ((g i).iso (appIso e i)) (h i)
  exact g.stitch_iso z b h e

/-- Compatibility on a sample, after insertion into a Bank. -/
theorem stitch [ConnectedSpace (QP.spec a ha).space.scheme.left] (hd : 0 < d) :
    tint p.paint = (matrix_rank a ha p.r).stitch p.rolled p.bank.coda := by
  rw [rolled,Rank.stitch_push,p.aug,← Rank.stitch_pre,
    paint,tint_dine,Rank.dress_sample]
  obtain ⟨n,c⟩ := p.const.exists_rank
  have t : (fixed (Table p.A) p.const).Rank n := fixed_rank c
  rw [← stitch_eq ((banquet_rank p.A).prod t) ((matrix_rank a ha p.r).pre p.chart)
    p.ink p.skirt.ends p.frame.some .seat,Rank.stitch_prod _ _ _ t]
  have k : (fixed (Discrete Unit) p.const).Rank n := fixed_rank c
  have v : t.stitch p.ink p.skirt.ends = 0 :=
    k.stitch_constant _ _ (by omega)
  rw [v,add_zero]

end Peel

variable [Algebra ℚ R] {d m : ℕ} {k : RationalK (SymPair R) d}
  (pr : Projection.{0} k m)

open Aces

variable {a ha} in
/-- Transfer the sample and project to the weight m K-group. Includes
the same sign as `Peel.paint`. -/
def slip (p : Peel a ha d) {s : ℕ}
    (F : SquareGL R p.r →* SquareGL (SymPair R) s) : k.motivic m :=
  (hook d : ℚ) • pr.proj s (pushCycle d F (p.bank.roll p.rolled))

/-- Sample pairs, including choice of transfer, and their linear span. -/
def slips : Submodule ℚ (V (VB (QP.spec a ha)) d × k.motivic m) :=
  Submodule.span ℚ {b | ∃ p : Peel a ha d, ∃ w : ℕ,
    ∃ F : SquareGL R p.r →* SquareGL (SymPair R) (p.r+p.r+w),
      Teleport R F ∧ b = (p.paint, slip pr p F)}

/-- x is presented by a vertical class whose transferred value in weight m
is y. We do not need uniqueness of this value here. -/
def Bridge (x : VB.K (QP.spec a ha) d) (y : k.motivic m) : Prop :=
  ∃ v : Light (VB (QP.spec a ha)) d,
    (VB.aces _).red v = x ∧ (v.val,y) ∈ slips a ha pr

theorem slips_total (ht : Transfers R) (v : V (VB (QP.spec a ha)) d) :
    ∃ y, (v,y) ∈ slips a ha pr := by
  induction v using Peel.induction with
  | zero => exact ⟨0,(slips a ha pr).zero_mem⟩
  | add _ _ h g =>
    obtain ⟨x,t⟩ := h
    obtain ⟨y,u⟩ := g
    exact ⟨x+y, (slips a ha pr).add_mem t u⟩
  | smul c _ h =>
    obtain ⟨y,g⟩ := h
    exact ⟨c • y, (slips a ha pr).smul_mem c g⟩
  | peel p =>
    obtain ⟨w,F,h⟩ := ht p.r
    exact ⟨_,Submodule.subset_span ⟨p,w,F,h,rfl⟩⟩

theorem bridge_total (ht : Transfers R) (x : VB.K (QP.spec a ha) d) :
    ∃ y, Bridge a ha pr x y := by
  obtain ⟨v,rfl⟩ := (VB.gl _).onto x
  obtain ⟨y,h⟩ := slips_total a ha pr ht v.val
  exact ⟨y,v,rfl,h⟩

open BSD.Common.Sch

/-- Value in M on the diagonal. Weight m component. -/
structure Joint where
  mark : k.K →ₗ[ℚ] M (of (QP.spec a ha)) M.point
  pure (y : k.K) : (mark y).Pure (2*(m:ℤ)-d) m
  bridge (x : VB.K (QP.spec a ha) d) (y : k.motivic m) :
    Bridge a ha pr x y → mark y.val = (2 * (hook d : ℚ)) • (VB.ch x).wt m
  port {S : Type} [CommRing S] (b : ℚ →+* S) (hb : b.Smooth)
      (f : R →+* S) (h : f.comp a = b)
      (r : ℕ) (β : Primitive (SquareGL (SymPair R) r) d)
      (B : Bank (SquareGL (SymPair R) r))
      (z : B.Cell → ℤ) (hz : B.Presents z β.val) :
    let pull : QP.spec b hb ⟶ QP.spec a ha := ⟨specMap f h⟩
    let K := (SquareGL.map (f.comp (symPairDiag R).toRingHom) r).toFunctor
    ((m-1).factorial : ℚ) • (M.of pull ≫ᵐ mark (k.cls r β)) =
    -(((B.port β z hz).tag K).pin (QP.spec b hb) ≫ᵐ
      ((matrix_rank b hb r).cAsk (B.dia.map K)).wt m ≫ᵐ
      (B.coda.tag K).outro (still _ (QP.spec b hb)))

end BSD.P6.PathMark.Character
end

noncomputable section
namespace BSD.P6.PathMark.Character
open CategoryTheory
open BSD.Plate
open BSDSpec.RegImage Slat
open Dia Paint VRep _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Uniform BSD.Common.Sch
variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) [Algebra ℚ R]
variable {d m : ℕ} {k : RationalK (SymPair R) d} (pr : Projection.{0} k m)

private abbrev diagon (R : Type) [CommRing R] [Algebra ℚ R] (r) :=
  SquareGL.map (symPairDiag R).toRingHom r

open Polynomial in
private theorem transfer_peek (hd : 0 < d)
    {r w : ℕ} (F : SquareGL R r →* SquareGL (SymPair R) (r+r+w))
    (hF : Teleport R F)
    (x : Cycle (SquareGL R r) d) :
    peek a ha (diagon R _) (pushCycle d F x) =
      (2:ℚ) • peek a ha (MonoidHom.id _) x := by
  obtain ⟨H,i,j⟩ := hF
  have e : (SquareGL.map (evalRingHom 0) _).comp H = (diagon R _).comp F :=
    MonoidHom.ext i
  rw [peek_push, ← e,peek_homotopy a ha H 0 1,
    peek_alone a ha (SquareGL.twice R r) hd _ j]
  exact peek_twice a ha _ _ (fun _ => rfl) x

variable [ConnectedSpace (QP.spec a ha).space.scheme.left]
    (morph : k.K →ₗ[ℚ] M (of (QP.spec a ha)) M.point)

private theorem on_slips (hd : 0 < d)
    (ev : ∀ r x, morph (pr.proj r x).val = (peek a ha (diagon R r) x).wt m)
    (t) (h : t ∈ slips a ha pr) :
    morph t.2.val = (2 * (hook d : ℚ)) • (tint t.1).wt m := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,w,F,hF,rfl⟩ := h
    change morph ((hook d : ℚ) • _) = _ • (tint p.paint).wt m
    rw [map_smul,ev,transfer_peek a ha hd F hF,M.wt_smul,smul_smul,mul_comm,
      peek_roll,p.stitch hd]
  | zero => simp
  | add _ _ _ _ h g =>
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,M.wt_add,smul_add,h,g]
  | smul _ _ _ h =>
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul,M.wt_smul,h]
    exact smul_comm ..

private theorem on_bridge (hd : 0 < d)
    (ev : ∀ r x, morph (pr.proj r x).val = (peek a ha (diagon R r) x).wt m)
    (x y) (h : Bridge a ha pr x y) :
    morph y.val = (2 * (hook d : ℚ)) • (VB.ch x).wt m := by
  obtain ⟨v,rfl,h⟩ := h
  rw [ch_eq,pigment_hue,hue_red]
  exact on_slips a ha pr morph hd ev _ h

private theorem is_joint (hd : 0 < d) (hm : 0 < m) :
    Nonempty (Joint a ha pr) := by
  obtain ⟨v,ev,ec⟩ := pr.universal _
    (detector a ha (symPairDiag R).toRingHom hd m k)
  change ∀ r β, v (k.cls r β) = (peek a ha (diagon R r) (primitiveCycle d β)).wt m at ev
  refine ⟨⟨v,?_,on_bridge a ha pr v hd ec,?_⟩⟩
  · intro y
    obtain ⟨r,-,β,rfl⟩ := k.cover 0 y
    rw [ev]
    exact (peek_deg _ _ _ _).wt_pure _
  · intro S _ b hb f h r β B z hz u K
    let α := SquareGL.map (f.comp (symPairDiag R).toRingHom) r
    let i := B.port β z hz
    have hi := B.roll_port β z hz
    have e : M.of u ≫ᵐ peek a ha (diagon R r) (B.roll i) =
        peek b hb α (B.roll i) :=
      (peek_change a ha (diagon R r) b hb f h α (fun _ => rfl) _).symm
    have c : ((rank b hb α).cAsk B.dia) =
        (matrix_rank b hb r).cAsk (B.dia.map K) :=
      (matrix_rank b hb r).cAsk_pre K B.dia
    rw [ev,← hi,← (M.pure_of u).weight.wt_comp₀,e]
    have g := peek_primitive b hb α B i (by rw [hi]; exact β.prop) hm
    rw [c] at g
    exact g

public def joint (hd : 0 < d) (hm : 0 < m) : Joint a ha pr :=
  (is_joint a ha pr hd hm).some

end BSD.P6.PathMark.Character

end
end OAI.NumberTheory.BirchSwinnertonDyer
