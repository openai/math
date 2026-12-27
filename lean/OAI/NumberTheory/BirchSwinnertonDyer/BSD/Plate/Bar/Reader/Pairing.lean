module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.BarExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.NilOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map

/-!
# Pairing with truncated paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open ProdCat Ar

variable {B X B' X' : TopCat.{0}}
variable {x y z : X} {x' y' : X'}
variable {S : Reader B X} {S' : Reader B' X'}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {R : Type} [CommRing R]
variable {d : ℕ}

open Sing Function

open Common TruncPath

namespace Reader

section

variable (x : X) (M)

/-- Erasing identifies Z-classes as restrictions of total Z-classes. -/
lemma z_restrict (y : X) (d : ℕ) :
    Surjective (((wind x).Z d).toFiberT M y) := by
  let T := (wind x).spread
  have t : T.Reach T := (totalWind x).reach
  have s : (stand x y).Reach T := ⟨totalWind x, rfl⟩
  have eqn := s.link_er t d ((wind x).includeFiber y) rfl
  have surj : Surjective ((s.er d).B M) := ((s.erIso d isDot.term).ev_bijective _).2
  intro u
  obtain ⟨v,hv⟩ := surj u
  refine ⟨(t.er d).B M v, ?_⟩
  change (((wind x).Z d).inclT y).B M ((t.er d).B M v) = _
  erw [← incl_zz, ← postB, eqn]
  exact hv

lemma sail_j (p : PathQ y y) (v : ((stand x y).W (d+1)).B M) :
    ((stand x y).j d).B M (sail x (d+1) M p v) = ((stand x y).j d).B M v := by
  have t := (wind x).fan_z_threaded d
  have fixed (u) : t.motionQ M p u = u := by
    obtain ⟨w,rfl⟩ := z_restrict M x y d u
    exact t.motionQ_toFiberT M p w
  have e := t.motionQ_natural ((wind x).fan_threaded (d+1)) M ((wind x).j d) p v
  exact e.symm.trans (fixed _)

lemma sail_nil (y : X) (d : ℕ) :
    NilIndex (fun p : PathQ y y => (sail x d M p).toAddMonoidHom) (d+1) := by
  induction d with
  | zero =>
    have h : Surjective ((stand x y).seed 0 M) := by
      have := (stands x y).rootDot.uniq
      intro v
      obtain ⟨m,he⟩ := bCnst_surjective ((stand x y).read.obj Ar.empty) M v
      exact ⟨m, ((stand x y).seed_zero m).trans he⟩
    intro v
    obtain ⟨m,rfl⟩ := h v
    exact nilDeg_one.mpr (fun p => sail_seed x p _ m)
  | succ d ih =>
    intro v
    refine nilDeg_succ.mpr (fun p => ?_)
    have h : ((stand x y).j d).B M (sail x _ M p v - v) = 0 := by
      rw [map_sub, sail_j, sub_self]
    obtain ⟨u,hu⟩ := (((stand x y).les (Sing M) d).exact _).mp h
    change NilDeg _ _ (sail x (d+1) M p v - v)
    rw [← hu]
    exact (ih u).map (((stand x y).i d).B M) (fun g w => (sail_i x g w).symm)

end

namespace Ends

variable (h : S.Ends x y)

lemma evArc_order (v : (S.W d).B M) : Order (d+1) (fun p => h.evArc d M p v) :=
  (order_back (fun p : PathQ x y => sail x d M p.symm ((h.ashore.w d).B M v))
    (ρ := fun g => (sail x d M g.symm).toAddMonoidHom)
    (fun g p => by rw [symm_comp, sail_trans]; rfl)
    (fun _ => ((sail_nil M x x d) _).reindex Path.Homotopic.Quotient.symm)).post ((stands x x).mark d M)

/-- The pairing with truncated paths. -/
def pair (d : ℕ) (R : Type) [CommRing R] :
    (S.W d).B R →ₗ[R] P R d x y →ₗ[R] R where
  toFun v := lift R d _ (h.evArc_order v)
  map_add' u v := by ext; simp
  map_smul' r v := by ext; simp [evArc_smul]

lemma pair_cls (v : (S.W d).B R) (p : PathQ x y) :
    h.pair d R v (cls R d p) = h.evArc d R p v := lift_cls (h := h.evArc_order v) ..

lemma pair_seed (r : R) (p : P R d x y) :
    h.pair d R (S.seed d R r) p = aug p * r := by
  induction p <;> simp_all [pair_cls, evArc_seed, add_mul, mul_assoc]

lemma pair_i (v : (S.W d).B R) (p : P R (d+1) x y) :
    h.pair (d+1) R ((S.i d).B R v) p =
      h.pair d R v (trunc (Nat.le_succ d) p) := by
  induction p <;> simp_all [pair_cls, evArc_i]

lemma pair_one (h : S.Ends x x) (v : (S.W d).B R) :
    h.pair d R v 1 = h.mark d R v := by
  rw [← cls_refl, pair_cls, evArc_refl]

lemma pair_link (h' : S'.Ends x' y') (L : S.Link S') (f : X ⟶ X')
    (hf : L.x = f) (hx : f x = x') (hy : f y = y') (v : (S'.W d).B R) (p : P R d x y) :
    h.pair d R ((L.w d).B R v) p =
      h'.pair d R v (mapTo f.hom hx hy p) := by
  induction p with
  | cls p =>
    rw [mapTo_cls, pair_cls, pair_cls]
    exact h.evArc_link h' L f hf hx hy p v
  | _ => simp_all

lemma pair_id {T : Reader B' X} (h' : T.Ends x y) (L : S.Link T)
    (hf : L.x = 𝟙 X) (v : (T.W d).B R) (p : P R d x y) :
    h.pair d R ((L.w d).B R v) p = h'.pair d R v p := by
  induction p with
  | cls p => rw [pair_cls, pair_cls]; exact h.evArc_id h' L hf p v
  | _ => simp_all

lemma pair_sail (q : PathQ y z) (v : ((stand x y).W d).B R) (p : P R d x y) :
    (stands x z).pair d R (sail x d R q v) (append q p) =
      (stands x y).pair d R v p := by
  induction p <;> simp_all [pair_cls, evArc_sail]

theorem pair_plot {C : TopCat.{0}} (Q : Reader C X) (a : ∀ b, Q.a b = x)
    {b c : C} (hb : Q.z b = y) (hc : Q.z c = z)
    {T : Reader B' X} (h' : T.Ends x z)
    (L : S.Link Q) (hbL : ∀ t, L.b t = b) (hfL : L.x = 𝟙 X)
    (L' : T.Link Q) (hcL : ∀ t, L'.b t = c) (hfL' : L'.x = 𝟙 X)
    (q : PathQ b c) (v : (Q.W d).B R) (p : P R d x y) :
    h'.pair d R ((L'.w d).B R v) (append (send Q.z.hom hb hc q) p) =
      h.pair d R ((L.w d).B R v) p := by
  induction p with
  | cls p =>
    rw [append_cls, pair_cls, pair_cls]
    exact evArc_plot Q a hb hc h h' L hbL hfL L' hcL hfL' p q v
  | _ => simp_all

lemma pair_extend (R' : Type) [CommRing R'] [Algebra R R']
    (v : (S.W d).B R) (p : P R d x y) :
    h.pair d R' ((S.W d).extB (algebraMap R R') v) (TruncPath.extend R' p) =
      algebraMap R R' (h.pair d R v p) := by
  induction p with
  | cls p =>
    rw [extend_cls, pair_cls, pair_cls]
    exact h.evArc_coeff p v (algebraMap R R').toAddMonoidHom
  | smul r p ih =>
    rw [map_smul, LinearMap.map_smul_of_tower, map_smul, ih]
    rw [smul_eq_mul, map_mul, Algebra.smul_def]
  | _ => simp_all

end Ends

end Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
