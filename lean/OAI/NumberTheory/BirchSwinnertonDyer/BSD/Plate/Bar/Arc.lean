module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.TopFam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MotionT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero

/-!
# Evaluation at arcs and its topological naturality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory

open ProdCat Ar

variable {B X B' X' : TopCat.{0}}
variable {x y z : X} {x' y' : X'}
variable {S : Reader B X} {S' : Reader B' X'}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {R : Type} [CommRing R]
variable {d : ℕ}

open Sing Function

theorem postB {D E F : Dia TopCat.{0}} {i : ℤ}
    (f : D.Hom E i) (g : E ⟶ᵈ F) (x : F.B M) :
    (f ≫ᵈ g).B M x = f.B M (g.B M x) := by
  simp [Dia.Hom.B]

theorem idB {D : Dia TopCat.{0}} (x : D.B M) :
    D.id.B M x = x := by simp [Dia.Hom.B]

lemma IsDot.of_iso (h : IsDot B) (e : B' ≅ B) : IsDot B' :=
  ⟨⟨e.inv h.pt⟩, ⟨fun _ _ => (TopCat.homeoOfIso e).injective (h.ext ..)⟩⟩

namespace Reader

variable (S)

/-- Unit from constants. -/
def seed (d : ℕ) (M : Type) [AddCommGroup M] : M →+ (S.W d).B M :=
  ((S.u d).B M).toAddMonoidHom.comp (bCnst (S.read.obj Ar.empty) M)

lemma deg_seed (d : ℕ) (m : M) : ((S.W d).B M).Deg 0 (S.seed d M m) :=
  ((S.u d).B M).deg₀ (deg_bCnst ..)

lemma seed_eq (d : ℕ) (m : M) :
    S.seed d M m = (S.u d).B M (bCnst (S.read.obj Ar.empty) M m) := rfl

lemma coeff_seed (d : ℕ) (m : M) (u : M →+ N) :
    (S.W d).coeff u (S.seed d M m) = S.seed d N (u m) := by
  rw [seed_eq, seed_eq, Dia.coeff_B]
  exact congrArg _ (bCoeff_bCnst ..)

lemma seed_smul [Module R M] (d : ℕ) (r : R) (m : M) :
    S.seed d M (r • m) = r • S.seed d M m := by
  rw [← Dia.coeff_scale, coeff_seed]; rfl

lemma seed_zero (m : M) : S.seed 0 M m = bCnst (S.read.obj Ar.empty) M m := by
  erw [seed_eq, u_zero, idB]

lemma seed_step (d : ℕ) (m : M) :
    S.seed (d+1) M m = (S.i d).B M (S.seed d M m) := by
  rw [seed_eq, u_step, postB, seed_eq]

variable {S}

lemma Link.seed (L : S.Link S') (d : ℕ) (m : M) :
    (L.w d).B M (S'.seed d M m) = S.seed d M m := by
  rw [seed_eq, seed_eq, ← postB, ← L.u_rt, postB]
  exact congrArg _ (bPull_bCnst (L.nat.app Ar.empty).hom.continuous m)

/-! ### Evaluation at constant path -/

namespace Ends

lemma rootDot (h : S.Ends x y) : IsDot (S.read.obj Ar.empty) :=
  h.dot.of_iso (asIso (S.p Ar.empty))

variable (h : S.Ends x x)

def mark (d : ℕ) (M : Type) [AddCommGroup M] : (S.W d).B M →+ M :=
  (bAtPt h.rootDot.pt).comp ((S.ev h.eq d).B M).toAddMonoidHom

lemma mark_eq (v : (S.W d).B M) :
    h.mark d M v = bAtPt h.rootDot.pt ((S.ev h.eq d).B M v) := rfl

lemma ev_mark (v : (S.W d).B M) :
    (S.ev h.eq d).B M v = bCnst (S.read.obj Ar.empty) M (h.mark d M v) :=
  letI := h.rootDot.uniq
  (bCnst_bAtPt ..).symm

lemma mark_seed (d : ℕ) (m : M) :
    h.mark d M (S.seed d M m) = m := by
  rw [mark_eq, seed_eq, ← postB, ev_u, idB, bAtPt_bCnst]

lemma mark_coeff (v : (S.W d).B M) (u : M →+ N) :
    h.mark d N ((S.W d).coeff u v) = u (h.mark d M v) := by
  rw [mark_eq, ← Dia.coeff_B]
  exact bAtPt_bCoeff ..

lemma mark_i (v : (S.W d).B M) :
    h.mark (d+1) M ((S.i d).B M v) = h.mark d M v := by
  rw [mark_eq, ← postB, ev_i, mark_eq]

lemma mark_link (h' : S'.Ends x' x') (L : S.Link S') (v : (S'.W d).B M) :
    h.mark d M ((L.w d).B M v) = h'.mark d M v := by
  rw [mark_eq, ← postB, L.ev_w d h.eq h'.eq, postB, h'.ev_mark]
  exact (congrArg (bAtPt h.rootDot.pt) (bPull_bCnst (L.nat.app Ar.empty).hom.continuous _)).trans
    (bAtPt_bCnst ..)

end Ends

/-! ### Wind local system -/

/-- Transport in the wind family. -/
def sail (x : X) (d : ℕ) (M : Type) [AddCommGroup M] (p : PathQ y z) :
    (((stand x y).W d).B M).Hom (((stand x z).W d).B M) :=
  ((wind x).fan_threaded d).motionQ M p

section

variable (x : X) {w : X}

lemma sail_bijective (d : ℕ) (M : Type) [AddCommGroup M] (p : PathQ y z) :
    Bijective (sail x d M p) :=
  ((wind x).fan_threaded d).motionQ_bijective M p

lemma sail_refl (v : ((stand x y).W d).B M) :
    sail x d M (.refl y) v = v :=
  congrArg (fun f => f v) (((wind x).fan_threaded d).motionQ_refl M y)

lemma sail_trans (p : PathQ y z) (q : PathQ z w) (v : ((stand x y).W d).B M) :
    sail x d M (p.trans q) v = sail x d M q (sail x d M p v) := by
  unfold sail
  erw [Dia.ThreadedT.motionQ_trans]
  rfl

lemma sail_coeff (p : PathQ y z) (v : ((stand x y).W d).B M) (u : M →+ N) :
    sail x d N p (((stand x y).W d).coeff u v) =
      ((stand x z).W d).coeff u (sail x d M p v) :=
  ((wind x).fan_threaded d).motionQ_coeff u p v

lemma sail_i (p : PathQ y z) (v : ((stand x y).W d).B M) :
    sail x (d+1) M p (((stand x y).i d).B M v) =
      ((stand x z).i d).B M (sail x d M p v) :=
  ((wind x).fan_threaded (d+1)).motionQ_natural
    ((wind x).fan_threaded d) M ((wind x).i d) p v

lemma sail_includeFiber (p : PathQ y z) (v : ((wind x).spread.W d).B M) :
    sail x d M p ((((wind x).includeFiber y).w d).B M v) =
      (((wind x).includeFiber z).w d).B M v := by
  erw [incl_w, incl_w]
  exact ((wind x).fan_threaded d).motionQ_toFiberT M p v

lemma sail_seed (p : PathQ y z) (d : ℕ) (m : M) :
    sail x d M p ((stand x y).seed d M m) = (stand x z).seed d M m := by
  have h := sail_includeFiber x p ((wind x).spread.seed d M m)
  rw [Link.seed, Link.seed] at h
  exact h

def tack (f : X ⟶ X') (y : X) : (stand x y).Link (stand (f x) (f y)) :=
  (tailwind f x).map _ (TopFam.preserves_eval y)

lemma tack_eq (f : X ⟶ X') (y : X) (d : ℕ) :
    (tack x f y).w d = ((tailwind f x).w d).fiber y :=
  ((tailwind f x).map_w d _ (TopFam.preserves_eval y)).symm

lemma sail_tack (f : X ⟶ X') (p : PathQ y z) (v : ((stand (f x) (f y)).W d).B M) :
    sail x d M p (((tack x f y).w d).B M v) =
      ((tack x f z).w d).B M (sail (f x) d M (p.push f.hom.continuous) v) := by
  unfold sail
  erw [Dia.ThreadedT.motionQ_push, tack_eq, tack_eq]
  exact ((wind x).fan_threaded d).motionQ_natural
    (((wind (f x)).fan_threaded d).pull _ f.hom.continuous) M ((tailwind f x).w d) p v

end

/-! ### Evaluation along arbitrary arcs -/

namespace Ends

variable (h : S.Ends x y)

def ashore : (stand x y).Link S := (stands x y).cmp h

/-- Evaluate a class on a path by moving back and evaluating at the
constant path. -/
def evArc (d : ℕ) (M : Type) [AddCommGroup M] (p : PathQ x y) : (S.W d).B M →+ M :=
  ((stands x x).mark d M).comp
    ((sail x d M p.symm).toAddMonoidHom.comp ((h.ashore.w d).B M).toAddMonoidHom)

lemma evArc_eq (p : PathQ x y) (v : (S.W d).B M) :
    h.evArc d M p v =
      (stands x x).mark d M (sail x d M p.symm ((h.ashore.w d).B M v)) := rfl

open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient

lemma evArc_seed (p : PathQ x y) (d : ℕ) (m : M) :
    h.evArc d M p (S.seed d M m) = m := by
  rw [evArc_eq, Link.seed, sail_seed, mark_seed]

lemma evArc_coeff (p : PathQ x y) (v : (S.W d).B M) (u : M →+ N) :
    h.evArc d N p ((S.W d).coeff u v) = u (h.evArc d M p v) := by
  rw [evArc_eq, ← Dia.coeff_B, sail_coeff, mark_coeff, evArc_eq]

lemma evArc_smul [Module R M] (p : PathQ x y) (r : R) (v : (S.W d).B M) :
    h.evArc d M p (r • v) = r • h.evArc d M p v := by
  rw [← Dia.coeff_scale, evArc_coeff]; rfl

lemma evArc_i (p : PathQ x y) (v : (S.W d).B M) :
    h.evArc (d+1) M p ((S.i d).B M v) = h.evArc d M p v := by
  rw [evArc_eq, ← postB, ← Link.i_w, postB, sail_i, mark_i, evArc_eq]

lemma evArc_refl (h : S.Ends x x) (v : (S.W d).B M) :
    h.evArc d M (.refl x) v = h.mark d M v := by
  rw [evArc_eq, show (PathQ.refl x).symm = .refl x from rfl, sail_refl, mark_link _ h]

lemma evArc_stands (p : PathQ x y) (v : ((stand x y).W d).B M) :
    (stands x y).evArc d M p v = (stands x x).mark d M (sail x d M p.symm v) := by
  rw [evArc_eq, ashore, cmp_self, Link.w_ident, idB]

lemma evArc_sail (p : PathQ x y) (q : PathQ y z) (v : ((stand x y).W d).B M) :
    (stands x z).evArc d M (p.trans q) (sail x d M q v) = (stands x y).evArc d M p v := by
  obtain ⟨w, rfl⟩ := (sail_bijective x d M p).2 v
  rw [evArc_stands, evArc_stands, ← sail_trans, ← sail_trans, ← sail_trans, trans_symm,
    ← trans_assoc, trans_symm]

lemma cast_self (p : PathQ x y) : p.cast rfl rfl = p := by
  induction p using Path.Homotopic.Quotient.ind; rfl

lemma evArc_link (h' : S'.Ends x' y') (L : S.Link S') (f : X ⟶ X')
    (hf : L.x = f) (hx : f x = x') (hy : f y = y') (p : PathQ x y) (v : (S'.W d).B M) :
    h.evArc d M p ((L.w d).B M v) =
      h'.evArc d M ((p.push f.hom.continuous).cast hx.symm hy.symm) v := by
  subst x' y'
  have c : h.ashore.comp L = (tack x f y).comp h'.ashore := h'.ext hf
  have q : p.symm.push f.hom.continuous = (p.push f.hom.continuous).symm := by
    induction p using Path.Homotopic.Quotient.ind; rfl
  rw [evArc_eq, ← postB, ← Link.w_comp, c, Link.w_comp, postB, sail_tack, q,
    mark_link _ (stands (f x) (f x)), cast_self, evArc_eq]

lemma evArc_id {T : Reader B' X} (h' : T.Ends x y) (L : S.Link T)
    (hf : L.x = 𝟙 X) (p : PathQ x y) (v : (T.W d).B M) :
    h.evArc d M p ((L.w d).B M v) = h'.evArc d M p v := by
  erw [evArc_link h h' L (𝟙 X) hf rfl rfl, cast_self, PathQ.push_id]

end Ends

/-! ### Evaluation along a plot -/

namespace Plot

variable {C : TopCat.{0}} (Q : Reader C X)
variable (a : ∀ b, Q.a b = x)

abbrev stage (x : X) : Fan C X := (wind x).pull Q.z Q.z.hom.continuous

include a

def rise : (stage Q x).spread.Link Q :=
  ⟨𝟙 C, 𝟙 X, (TopCat.ext a).symm, rfl⟩

def plank (b : C) : (stand x (Q.z b)).Link Q :=
  ((stage Q x).includeFiber b).comp (rise Q a)

variable {b c : C}

lemma plankB (b : C) (v : (Q.W d).B M) :
    ((plank Q a b).w d).B M v =
      (((stage Q x).W d).inclT b).B M (((rise Q a).w d).B M v) := by
  erw [plank, Link.w_comp, postB, incl_w]
  rfl

lemma sail_plank (p : PathQ b c) (v : (Q.W d).B M) :
    sail x d M (p.push Q.z.hom.continuous) (((plank Q a b).w d).B M v) =
      ((plank Q a c).w d).B M v := by
  rw [plankB, plankB]
  exact ((wind x).fan_threaded d).motionQ_restrict M Q.z.hom.continuous p _

lemma evArc_plank (h : S.Ends x (Q.z b)) (L : S.Link Q)
    (hb : ∀ t, L.b t = b) (hf : L.x = 𝟙 X) (p : PathQ x (Q.z b)) (v : (Q.W d).B M) :
    h.evArc d M p ((L.w d).B M v) =
      (stands x (Q.z b)).evArc d M p (((plank Q a b).w d).B M v) := by
  have : h.ashore.comp L = plank Q a b := Link.ext (TopCat.ext (fun _ => hb _)) hf
  rw [Ends.evArc_eq, ← postB, ← Link.w_comp, this, Ends.evArc_stands]

end Plot

open Plot

/-- Evaluation is locally constant along a plot. -/
lemma Ends.evArc_plot {C : TopCat.{0}} (Q : Reader C X) (a : ∀ b, Q.a b = x)
    {b c : C} (hb : Q.z b = y) (hc : Q.z c = z)
    {S' : Reader B' X} (h : S.Ends x y) (h' : S'.Ends x z)
    (L : S.Link Q) (hbL : ∀ t, L.b t = b) (hfL : L.x = 𝟙 X)
    (L' : S'.Link Q) (hcL : ∀ t, L'.b t = c) (hfL' : L'.x = 𝟙 X)
    (p : PathQ x y) (q : PathQ b c) (v : (Q.W d).B M) :
    h'.evArc d M (p.trans ((q.push Q.z.hom.continuous).cast hb.symm hc.symm))
        ((L'.w d).B M v) =
      h.evArc d M p ((L.w d).B M v) := by
  subst y z
  rw [Ends.cast_self, evArc_plank Q a h L hbL hfL, evArc_plank Q a h' L' hcL hfL',
    ← sail_plank Q a q, Ends.evArc_sail]

end Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
