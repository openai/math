module

public import OAI.NumberTheory.BSD.C04.RF.Map
public import OAI.NumberTheory.BSD.C03.Interval
public import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.BSD.C03.Degree
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Cutting bundle diagrams

An invariant regular family of cuts gives subdiagram and quotient in
a vertexwise saturated sequence. Includes some naturality lemmas about
restriction diagrams in general.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.BDiag
open AC

variable {A : AC} {I : Type} {E : I → I → Type}

structure Piece (X : BDiag A E) where
  cut (i : I) : (X.obj i).Cut
  good (i : I) : (X.obj i).Good (cut i)
  closed {i j} (e : E i j) : (X.map e).fiber.map (cut i) ≤ cut j

variable {X Y : BDiag A E}

namespace Piece
variable (c : X.Piece)

@[implicit_reducible] def sub : BDiag A E where
  obj i := (X.obj i).sub (c.cut i) (c.good i)
  map e := (X.map e).subMap (c.good _) (c.good _) (c.closed e)

@[implicit_reducible] def quot : BDiag A E where
  obj i := (X.obj i).quot (c.cut i) (c.good i)
  map e := (X.map e).quotMap (c.good _) (c.good _) (c.closed e)

def incl : c.sub ⟶ᴰ X where
  app i := (X.obj i).incl (c.cut i) (c.good i)
  natural _ := rfl

def proj : X ⟶ᴰ c.quot where
  app i := (X.obj i).proj (c.cut i) (c.good i)
  natural _ := rfl

@[acproj] theorem sub_obj (i) : c.sub.obj i = (X.obj i).sub (c.cut i) (c.good i) := rfl

@[acproj] theorem sub_map {i j} (e : E i j) : c.sub.map e =
    (X.map e).subMap (c.good i) (c.good j) (c.closed e) := rfl

@[acproj] theorem incl_app (i) : c.incl.app i = (X.obj i).incl (c.cut i) (c.good i) := rfl

theorem rank_sub (i) : (c.sub.obj i).rank = len (c.cut i) :=
  (X.obj i).rank_sub _ (c.good i)

theorem mass_sub (i) :
    (c.sub.obj i).mass = (X.obj i).price (c.cut i) :=
  (X.obj i).mass_sub _ (c.good i)

@[acproj] theorem quot_obj (i) : c.quot.obj i = (X.obj i).quot (c.cut i) (c.good i) := rfl

@[acproj] theorem quot_map {i j} (e : E i j) : c.quot.map e =
    (X.map e).quotMap (c.good i) (c.good j) (c.closed e) := rfl

@[acproj] theorem proj_app (i) : c.proj.app i = (X.obj i).proj (c.cut i) (c.good i) := rfl

theorem rank_quot (i) : (c.quot.obj i).rank = (X.obj i).rank - len (c.cut i) :=
  (X.obj i).rank_quot _ (c.good i)

theorem mass_quot (i) :
    (c.quot.obj i).mass = (X.obj i).mass - (X.obj i).price (c.cut i) :=
  (X.obj i).mass_quot _ (c.good i)

theorem rank_add (i) :
    (c.sub.obj i).rank + (c.quot.obj i).rank = (X.obj i).rank := by
  rw [rank_sub, rank_quot, add_sub_cancel]

theorem mass_add (i) :
    (c.sub.obj i).mass + (c.quot.obj i).mass = (X.obj i).mass := by
  rw [mass_sub, mass_quot, add_sub_cancel]

theorem short (i) : (c.incl.app i).obj.Short (c.proj.app i).obj :=
  (X.obj i).short ..

theorem short_fiber (i) : (c.incl.app i).fiber.Short (c.proj.app i).fiber :=
  (c.cut i).short

theorem short_red (v : A.BarePlace) (t : ℝ) (i) :
    ((c.incl.app i).red v t).Short ((c.proj.app i).red v t) :=
  v.red_short t (c.short i) (c.quot.obj i).free

theorem strict (i) : (c.incl.app i).IsStrict := (X.obj i).isStrict_incl (c.good i)

end Piece

namespace Hom

variable (f : X ⟶ᴰ Y)

theorem natural_fiber {i j} (e : E i j) :
    (f.app j).fiber ∘ₒ (X.map e).fiber = (Y.map e).fiber ∘ₒ (f.app i).fiber :=
  congrArg Bundle.Hom.fiber (f.natural e)

theorem natural_red (v : A.BarePlace) (t : ℝ) {i j} (e : E i j) :
    (f.app j).red v t ∘ₒ (X.map e).red v t = (Y.map e).red v t ∘ₒ (f.app i).red v t :=
  Bundle.Hom.red_sq v t (f.natural e)

@[implicit_reducible] def kerPiece : X.Piece where
  cut i := (f.app i).fiber.ker
  good i := (f.app i).good_ker
  closed {i j} e := by
    rw [(X.map e).fiber.gc, ← Obj.Hom.ker_comp, f.natural_fiber, Obj.Hom.ker_comp]
    exact (f.app i).fiber.ker_le_comap _

@[implicit_reducible] def rangePiece : Y.Piece where
  cut i := (f.app i).fiber.range
  good i := (f.app i).good_range
  closed {i j} e := by
    rw [← Obj.Hom.range_comp, ← f.natural_fiber, Obj.Hom.range_comp]
    exact (f.app j).fiber.map_le_range _

@[simp] theorem kerPiece_cut (i) : f.kerPiece.cut i = (f.app i).fiber.ker := rfl
@[simp] theorem rangePiece_cut (i) : f.rangePiece.cut i = (f.app i).fiber.range := rfl

theorem lexact_kerPiece (i) :
    (f.kerPiece.incl.app i).obj.LExact (f.app i).obj := by
  refine ⟨(f.kerPiece.short i).injective, ?_⟩
  simp [Obj.Hom.Exact, acproj]

theorem lexact_kerPiece_fiber (i) :
    (f.kerPiece.incl.app i).fiber.LExact (f.app i).fiber := by
  refine ⟨(f.kerPiece.short_fiber i).injective, ?_⟩
  simp [Obj.Hom.Exact, acproj]

theorem rexact_rangePiece_fiber (i) :
    (f.app i).fiber.RExact (f.rangePiece.proj.app i).fiber := by
  refine ⟨?_, (f.rangePiece.short_fiber i).surjective⟩
  simp [Obj.Hom.Exact, acproj]

theorem rexact_rangePiece (i) (h : (f.app i).IsStrict) :
    (f.app i).obj.RExact (f.rangePiece.proj.app i).obj := by
  refine ⟨?_, (f.rangePiece.short i).surjective⟩
  simp [Obj.Hom.Exact, acproj, (f.app i).sat_range_iff.mpr h]

end Hom

variable {pr : Set Nat.Primes} {X Y : RDiag A pr}

namespace Hom

variable (f : X ⟶ᴰ Y) (v : A.BarePlace) (t : ℝ)

theorem natural_eval_red (B : Box) (w : ℝ) :
    (f.slot B w).red v t ∘ₒ (X.eval B w).red v t =
    (Y.eval B w).red v t ∘ₒ (f.tape w).red v t :=
  f.natural_red v t _

theorem natural_srad_red (B : Box) (p : pr) {a b} (h : a ≤ b) :
    (f.slot B b).red v t ∘ₒ (X.srad B p h).red v t =
    (Y.srad B p h).red v t ∘ₒ (f.slot B a).red v t :=
  f.natural_red v t _

theorem natural_eval_fiber (B : Box) (w : ℝ) :
    (f.slot B w).fiber ∘ₒ (X.eval B w).fiber = (Y.eval B w).fiber ∘ₒ (f.tape w).fiber :=
  f.natural_fiber _

theorem natural_srad_fiber (B : Box) (p : pr) {a b} (h : a ≤ b) :
    (f.slot B b).fiber ∘ₒ (X.srad B p h).fiber =
    (Y.srad B p h).fiber ∘ₒ (f.slot B a).fiber :=
  f.natural_fiber _

theorem natural_trad_desc_fiber (p q : pr) {a b w} (ha : a ≤ w) (hb : b ≤ w) :
    (f.tape w).fiber ∘ₒ (X.trad p ha).fiber.desc (X.trad q hb).fiber =
    (Y.trad p ha).fiber.desc (Y.trad q hb).fiber ∘ₒ
      (f.tape a).fiber.prodMap (f.tape b).fiber := by
  apply Obj.Hom.ext
  intro x
  rw [Obj.Hom.comp_apply, Obj.Hom.desc_apply, map_add]
  exact congrArg₂ (· + ·)
    (DFunLike.congr_fun (f.natural_fiber (.rad none ⟨p,ha⟩)) x.1)
    (DFunLike.congr_fun (f.natural_fiber (.rad none ⟨q,hb⟩)) x.2)

theorem natural_jointRed {ι : Type} [Finite ι] (B : ι → Box) (w : ℝ) :
    Obj.Hom.piMap (fun i => (f.slot (B i) w).red v t) ∘ₒ X.jointRed v t B w =
    Y.jointRed v t B w ∘ₒ (f.tape w).red v t :=
  Obj.Hom.ext fun x => funext fun i => DFunLike.congr_fun (f.natural_eval_red v t (B i) w) x

end Hom

end OAI.NumberTheory.BSD.BDiag

/-! ## Dimension-counting helpers -/

namespace OAI.NumberTheory.BSD.BDiag
open AC

variable {A : AC} {pr : Set Nat.Primes}
variable {X : RDiag A pr}

private def combine {B C D : A.Bundle} (f : B ⟶ᵦ D) (g : C ⟶ᵦ D) : B ×ᵦ C ⟶ᵦ D :=
  (f ∘ᵦ B.fst C) + (g ∘ᵦ B.snd C)

theorem IsTape.split_fiber_bijective {T : RadDiag A pr} (h : T.IsTape)
    {p q : pr} (hpq : p ≠ q) {a b w} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = w) :
    Bijective ((T.rad p (show a ≤ w by linarith)).fiber.desc
      (T.rad q (show b ≤ w by linarith)).fiber) := by
  let f := combine (T.rad p (show a ≤ w by linarith)) (T.rad q (show b ≤ w by linarith))
  exact f.comm.bijective (h.split hpq ha hb he)

abbrev WeakBij {C : Stage} {M N : C.Obj} (f : M ⟶ₒ N) :=
  Injective f ∨ Surjective f

theorem WeakBij.bij {C : Stage} [C.Strict] {M N : C.Obj} {f : M ⟶ₒ N}
    (h : WeakBij f) (hv : M.vol = N.vol) : Bijective f := by
  rcases h with hi | hs
  · exact ⟨hi, Obj.Hom.rk_eq_tgt.mp ((Obj.Hom.rk_of_injective hi).trans hv)⟩
  · exact ⟨Obj.Hom.rk_eq_src.mp ((Obj.Hom.rk_of_surjective hs).trans hv.symm), hs⟩

theorem WeakBij.bij_deg {M N : A.C.Obj} {f : M ⟶ₒ N}
    (h : WeakBij f) (hv : M.vol = N.vol) (hd : A.degree M = A.degree N) :
    Bijective f := by
  rcases h with hi | hs
  · exact ⟨hi, A.surjective_of_degree hi hv hd.ge⟩
  · exact ⟨A.injective_of_degree hs hv hd.le, hs⟩

theorem tapeCriterion {r : ℝ}
    (hl : X.RLaw) (hn : ∀ w, (X.tape w).Neutral)
    (hr : ∀ w, (X.tape w).rank = r * max w 0)
    (h : ∀ {p q : pr} (_ : p ≠ q) {a b w : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : a + b = w),
      WeakBij ((X.trad p (show a ≤ w by linarith)).fiber.desc
        (X.trad q (show b ≤ w by linarith)).fiber)) :
    X.tapeRad.IsTape where
  toRadLaw := hl.tape_law
  neutral := hn
  rank a := by
    change (X.tape a).rank = (X.tape 1).rank * _
    rw [hr, hr 1, max_eq_left zero_le_one, mul_one]
  split := by
    intro p q hpq a b w ha hb he
    let f := combine (X.trad p (show a ≤ w by linarith)) (X.trad q (show b ≤ w by linarith))
    have hv : (X.tape a ×ᵦ X.tape b).rank = (X.tape w).rank := by
      rw [Bundle.rank_prod, hr, hr, hr, ← he, max_eq_left ha, max_eq_left hb,
        max_eq_left (add_nonneg ha hb), mul_add]
    have hf : WeakBij f.fiber := h hpq ha hb he
    change Bijective f.obj
    apply WeakBij.bij_deg
    · exact .inl (f.injective_iff.mp (hf.bij hv).injective)
    · rwa [Bundle.vol_obj, Bundle.vol_obj]
    · change (X.tape a ×ᵦ X.tape b).mass = (X.tape w).mass
      rw [Bundle.mass_prod, (hn a).1, (hn b).1, (hn w).1]
      simp

theorem periodCriterion {r : ℝ} (v : A.BarePlace)
    (ht : ∀ w, (X.tape w).rank = r * max w 0) (hr : ∀ B w, (X.slot B w).rank = r * B.m)
    (p : pr) {s : Finset Band} {x : ℝ} (hs : Band.Parts s x (x + logp p)) {h : ℝ}
    (hh : 0 < h) (t : ℝ)
    (hweak : WeakBij (X.jointRed v t (fun i : s => ⟨i,h,hh⟩) (h * logp p))) :
    Bijective (X.jointRed v t (fun i : s => ⟨i,h,hh⟩) (h * logp p)) := by
  refine hweak.bij_deg ?_ ?_
  · simp [Obj.vol_pi]
  · rw [v.degree_R, A.degree_pi]
    simp only [v.degree_R, hr, ht, ← Finset.mul_sum]
    rw [max_eq_left (mul_nonneg hh.le (logp_pos p).le),
      Finset.sum_coe_sort s (fun i => (Box.mk i h hh).m),
      hs.sum_m hh, add_sub_cancel_left]

end OAI.NumberTheory.BSD.BDiag
