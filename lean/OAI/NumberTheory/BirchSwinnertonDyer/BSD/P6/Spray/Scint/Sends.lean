module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Fade

/-!
# Sending an edge

Given an arithmetic class represented by an arithmetic cocycle a
which has a geometric primitive b, take the Galois discrepancy of b.
This yields an edge cocycle taking values in geometric cohomology;
we read its Betti image. For flexibility when comparing representatives,
our `Sends` relation does **not** mod out by group coboundaries.

This gives a low-cost replacement for invoking e.g. a Hochschild–Serre
edge morphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Scint

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
open Filter Sing

variable {a b : P.net A} {x y : X.B B.emb A}
variable {τ : GalAbs k →* A} {A' : Type} [CommRing A']
variable {c d : Scint B X A}
variable {e e' : GalAbs k → X.B B.emb A}

structure Edge (c : Scint B X A) (P : Canopy B X) (a b : P.net A) (e : GalAbs k → X.B B.emb A) :
    Prop where
  mark : c.Mark P a
  deg : (P.net A).Deg (c.deg - 1) b
  db : (P.net A).d b = a
  reads (g : GalAbs k) : P.Reads (c.tw g • P.act A g b - b) (e g)

/-- The class sends e via geometric primitive of a representative. -/
def Sends (c : Scint B X A) (e : GalAbs k → X.B B.emb A) : Prop :=
  ∃ P a b, c.Edge P a b e

lemma Edge.sends (h : c.Edge P a b e) : c.Sends e := ⟨_, _, _, h⟩

lemma Mark.exists_edge (ha : c.Mark P a)
    (hb : (P.net A).Deg (c.deg - 1) b) (db : (P.net A).d b = a) :
    ∃ e, c.Edge P a b e := by
  have t g : (P.net A).Cycle (c.tw g • P.act A g b - b) := by
    rw [DG.cycle_iff, map_sub, DG.d_smul, DG.Hom.d_apply₀, db, ha.fixed_cochain, sub_self]

  choose e h using fun g => Canopy.Reads.exists_of_cycle (t g)
  exact ⟨e, ha, hb, db, h⟩

namespace Sends

lemma betti_zero (h : c.Sends e) : c.betti = 0 := by
  obtain ⟨P, a, b, h⟩ := h
  exact h.mark.reads.unique (h.db ▸ Canopy.Reads.diff b)

lemma deg (h : c.Sends e) (g) : (X.B B.emb A).Deg (c.deg - 1) (e g) := by
  obtain ⟨P, a, b, h⟩ := h
  exact (h.reads g).deg ((((P.act A g).graded h.deg).smul _).sub h.deg)

lemma lc (h : c.Sends e) : IsLocallyConstant e := by
  obtain ⟨P, a, b, h⟩ := h
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [c.lc.eventually_eq g, (P.lc_act b).eventually_eq g] with g' u v
  exact (h.reads g').unique (by rw [u, v]; exact h.reads g)

lemma cocycle [Finite A] (h : c.Sends e) (g g') :
    e (g * g') = e g + c.tw g • B.act X A g (e g') := by
  obtain ⟨P, a, b, h⟩ := h
  have t := (h.reads g).add (((h.reads g').act g).smul (c.tw g))
  rw [map_sub, Canopy.act_smul, smul_sub, ← mul_smul, ← map_mul, ← Canopy.act_mul,
    add_comm, sub_add_sub_cancel] at t
  exact (h.reads _).unique t

end Sends

namespace Edge

lemma refine {P' : Canopy B X} (h : c.Edge P a b e) (u : P'.To P) :
    c.Edge P' (u.pull A a) (u.pull A b) e := by
  refine ⟨h.mark.refine u, (u.pull A).graded h.deg,
    by rw [DG.Hom.d_apply₀, h.db], fun g => ?_⟩
  have t := (h.reads g).refine u
  rw [map_sub] at t
  rw [Canopy.Lift.act_pull]
  unfold Canopy.Lift.pull at t
  rw [Net.linear_pull u.box (c.tw g)] at t
  exact t

lemma unique_mod [Finite A] {b' : P.net A} (h : c.Edge P a b e) (k : c.Edge P a b' e') :
    ∃ x, (X.B B.emb A).Deg (c.deg - 1) x ∧
      ∀ g, e g - e' g = c.tw g • B.act X A g x - x := by
  have t : (P.net A).Cycle (b - b') := by rw [DG.cycle_iff, map_sub, h.db, k.db, sub_self]
  obtain ⟨x, hx⟩ := Canopy.Reads.exists_of_cycle t
  refine ⟨x, hx.deg (h.deg.sub k.deg), fun g => ?_⟩
  apply (((hx.act g).smul (c.tw g)).sub hx).unique _ |>.symm
  rw [map_sub, smul_sub, sub_sub_sub_comm]
  exact (h.reads g).sub (k.reads g)

lemma adjust (h : c.Edge P a b e) {a' : P.net A} (ha' : c.Mark P a') (t : P.Fuse c.tw a' a) :
    ∃ b', c.Edge P a' b' e := by
  obtain ⟨d, ddeg, hd, dd⟩ := t.deg ha'.deg h.mark.deg
  refine ⟨d + b, ha', ddeg.add h.deg,
    by rw [map_add, dd, h.db, sub_add_cancel], fun g => ?_⟩
  rw [map_add, smul_add, hd.fixed, add_sub_add_left_eq_sub]
  exact h.reads g

end Edge

namespace Sends

/-- After sufficiently refining, any prescribed representative can be used
to give exactly a prescribed edge. -/
lemma align (h : c.Sends e) (ha : c.Mark P a) :
    ∀ᶠ P' : Canopy B X in atTop, ∀ u : P'.To P, ∃ b, c.Edge P' (u.pull A a) b e := by
  obtain ⟨Q, _, _, h⟩ := h
  filter_upwards [ha.agree h.mark, Q.eventually_to]
  rintro P' t ⟨v⟩ u
  exact (h.refine v).adjust (ha.refine u) (t u v)

lemma actually (h : c.Sends e) :
    ∀ᶠ P in atTop, ∃ a b, c.Edge P a b e := by
  obtain ⟨P, _, _, h⟩ := h
  filter_upwards [P.eventually_to]
  rintro Q ⟨u⟩
  exact ⟨_, _, h.refine u⟩

lemma unique_mod [Finite A] (h : c.Sends e) (k : c.Sends e') :
    ∃ x, (X.B B.emb A).Deg (c.deg - 1) x ∧
      ∀ g, e g - e' g = c.tw g • B.act X A g x - x := by
  obtain ⟨P, _, _, h⟩ := h
  obtain ⟨S, t, ⟨u⟩⟩ := ((k.align h.mark).and P.eventually_to).exists
  obtain ⟨_, k⟩ := t u
  exact (h.refine u).unique_mod k

end Sends

lemma finite_sends_of_finite (c : Scint B X A) [Finite A] [Finite (X.B B.emb A)] :
    Set.Finite {e | c.Sends e} := by
  rcases Set.eq_empty_or_nonempty {e | c.Sends e} with e|⟨e, (h : c.Sends _)⟩
  · rw [e]; exact Set.finite_empty
  refine (Set.finite_range (fun x g => c.tw g • B.act X A g x - x + e g)).subset ?_
  intro e' h'
  obtain ⟨x, _, t⟩ := Sends.unique_mod h' h
  exact ⟨x, funext fun g => (sub_eq_iff_eq_add.mp (t g)).symm⟩

namespace Sends

lemma smul (h : c.Sends e) (r : A) : (r • c).Sends (fun g => r • e g) := by
  obtain ⟨P, a, b, h⟩ := h
  refine ⟨P, _, r • b, h.mark.smul r, h.deg.smul r,
    by rw [DG.d_smul, h.db], fun g => ?_⟩
  rw [Canopy.act_smul, smul_comm _ r, ← smul_sub]
  exact (h.reads g).smul r

lemma neg (h : c.Sends e) : (-c).Sends (fun g => -e g) := by
  have t := h.smul (-1)
  simp only [_root_.neg_one_smul] at t
  exact t

lemma iscale (h : c.Sends e) (i : ℤ) : (iscale i c).Sends (fun g => i • e g) := by
  have t := h.smul i
  simp only [Int.cast_smul_eq_zsmul] at t
  exact t

lemma pull {c : Scint B X' A} {e} (h : c.Sends e) (f : X ⟶ X') :
    (c.pull f).Sends (fun g => f.B B.emb A (e g)) := by
  obtain ⟨Q, a, b, h⟩ := h
  let u := Q.up f
  refine ⟨_, _, u.pull A b, h.mark.pull u, (u.pull A).graded h.deg,
    by rw [DG.Hom.d_apply₀, h.db], fun g => ?_⟩
  have t := (h.reads g).pull u
  rw [Canopy.Lift.act_pull]
  unfold Canopy.Lift.pull at t
  rw [map_sub, Net.linear_pull u.box (c.tw g)] at t
  exact t

lemma tr (h : c.Sends e) (hf : f.IsEtCover) :
    (c.tr hf).Sends (fun g => (hf.top B.emb).bTransfer A (e g)) := by
  obtain ⟨Q, a, b, k⟩ := ((Canopy.tendsto_base hf).eventually h.actually).exists
  refine ⟨_, _, Q.trace hf A b, k.mark.tr hf, (Q.trace hf A).graded k.deg,
    by rw [DG.Hom.d_apply₀, k.db], fun g => ?_⟩
  have t := (k.reads g).tr hf
  rw [Canopy.act_trace]
  unfold Canopy.trace at t
  rw [map_sub, Net.linear_trace _ _ (c.tw g)] at t
  exact t

lemma coeff (h : c.Sends e) (φ : A →+* A') :
    (c.coeff φ).Sends (fun g => bCoeff _ φ.toAddMonoidHom (e g)) := by
  obtain ⟨P, a, b, h⟩ := h
  refine ⟨_, _, Net.coeff _ φ b, h.mark.coeff φ, (Net.coeff ..).graded h.deg,
    by rw [DG.Hom.d_apply₀, h.db], fun g => ?_⟩
  have t := (h.reads g).coeff φ
  rw [Canopy.act_coeff]
  rw [map_sub, Net.semilinear_coeff _ (c.tw g)] at t
  exact t

lemma bc (s : C.Step k) {c : Scint s.src X A} {e} (h : c.Sends e) :
    (c.bc s).Sends (fun g => e (s.res g)) := by
  obtain ⟨P, a, b, h⟩ := h
  refine ⟨P.bc s, a, b, h.mark.bc s, h.deg, h.db, fun g => ?_⟩
  rw [Canopy.act_bc]
  exact (h.reads _).bc s

lemma mul (h : c.Sends e) (d : Scint B X A) :
    (c * d).Sends (fun g => bCup _ A (e g) d.betti) := by
  obtain ⟨P, ⟨a, b, k⟩, z, t⟩ := (h.actually.and d.actually).exists
  refine ⟨_, _, P.cup A b z, k.mark.mul t,
    ((P.cup A).deg k.deg t.deg).cast ?_, ?_, fun g => ?_⟩
  · change _ = ((c.deg + d.deg : ℕ) : ℤ) - 1; omega
  · simp only [DG.Pair.d_apply, k.db, t.cycle.eq, map_zero, add_zero]
  · have y := (k.reads g).cup t.reads
    change P.Reads ((c.tw g * d.tw g) • _ - _) _
    rw [Canopy.act_cup, mul_smul]
    have lin : (P.cup A).Bilinear A := Net.bilinear_cup
    rw [← lin.smul_right, t.fixed_cochain, ← lin.smul_left]
    simpa using y

end Sends
end Scint

/-!
## Simultaneous comparison of discrepancies in a cone

Given an arithmetic class c, suppose finitely many pullbacks have edges.
Then on the cone for a linear combination of the pullbacks, we can lift the
Betti class of c, with Galois discrepancy given by the combined edges.
There is no cohomologous adjustment: we get this identity on the nose for
any given edges.
-/

namespace Scint

open CategoryTheory Common Filter

variable {k : Type} [Field k] {B : Vista k}
variable {X X' : QP k} {f : Dia.of X ⟶ᵈ Dia.of X'}
variable {P : Canopy B X} {Q : Canopy B X'}
variable {A : Type} [CommRing A]

variable {c : Scint B X' A} {a : Q.net A}

/-- Existence of a cone lift with prescribed discrepancy. -/
def CanCone [Finite A] (c : Scint B X' A) (f : Dia.of X ⟶ᵈ Dia.of X')
    (e : GalAbs k → X.B B.emb A) : Prop :=
  ∃ L, ((f.cone.pt B.emb).B A).Deg c.deg L ∧
    (f.ι.pt B.emb).B A L = c.betti ∧
    ∀ g, c.tw g • B.ga f.cone A g L - L = (f.π.pt B.emb).B A (e g)

private lemma via_primitive [Finite A] (u : Panel P Q f) (ha : c.Mark Q a)
    (e : GalAbs k → X.B B.emb A) (b : P.net A)
    (db : (P.net A).d b = u.pull A a)
    (deg : (P.net A).Deg (c.deg - 1) b)
    (h : ∀ g, P.Reads (c.tw g • P.act A g b - b) (e g)) :
    c.CanCone f e := by
  obtain ⟨r, lin, inc, out, ga⟩ := readout.rel u A
  let z : u.fiber A := (a, b)
  have dz : (u.fiber A).Deg c.deg z := (DG.Hom.Fiber.deg_iff _).mpr ⟨ha.deg, deg⟩
  have cz : (u.fiber A).Cycle z := (DG.Hom.Fiber.cycle_iff _).mpr ⟨ha.cycle, db.symm⟩
  refine ⟨_, r.graded (dz.cl cz), ?_, fun g => ?_⟩
  · rewrite [inc, DG.Hom.H_cl]
    exact ha.reads.eq
  have t : ((u.pull A).fiberIn).H ((P.net A).cl _ (h g).cycle) =
      c.tw g • (u.fiberAct A g).H ((u.fiber A).cl z cz) - (u.fiber A).cl z cz := by
    rewrite [DG.Hom.H_cl, DG.Hom.H_cl, ← DG.cl_smul, ← DG.cl_sub]
    apply DG.cl_congr
    rewrite [DG.Hom.fiberIn_apply, u.fiberAct_apply]
    exact DG.Hom.Fiber.ext (sub_eq_zero.mpr (ha.fixed_cochain g)).symm rfl
  have s := out ((P.net A).cl _ (h g).cycle)
  rewrite [t, map_sub, lin (c.tw g), RingHom.id_apply, ga] at s
  exact s.trans (congrArg ((f.π.pt B.emb).B A) (h g).eq)

private lemma via_panel [Finite A] (u : Panel P Q f) (ha : c.Mark Q a)
    (e : u.I → GalAbs k → X.B B.emb A)
    (h : ∀ i, ∃ b, (c.pull (u.bot i)).Edge P ((u.lift i).pull A a) b (e i)) :
    c.CanCone f (fun g => ∑ i, u.weight i • e i g) := by
  choose b h using h
  apply via_primitive u ha _ (∑ i, u.weight i • b i)
  · rw [map_sum, Panel.pull_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, (h i).db]
  · exact DG.deg_sum (fun i _ => (h i).deg.smul _)
  · intro g
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Canopy.Reads.sum _ (fun i => by
      rw [map_zsmul, smul_comm, ← smul_sub]
      exact ((h i).reads g).zsmul (u.weight i))

private lemma obtain_alg (ha : c.Mark Q a) (f : X ⟶ X') (e)
    (he : (c.pull f).Sends e) :
    ∀ᶠ P : Canopy B X in atTop, P.Dom (Q.base f) →
      ∃ (g : P.Y ⟶ Q.Y) (w : g ≫ Q.p = P.p ≫ f),
        ∃ b, (c.pull f).Edge P ((Canopy.Lift.alg g w).pull A a) b e := by
  filter_upwards [he.align (ha.pull (Q.up f))]
  rintro P h ⟨g, w⟩
  let t : P.To (Q.base f) := .alg g w
  have k := h t
  rw [← Canopy.Lift.pull_trans] at k
  exact ⟨g ≫ Q.baseFst f, by rw [Category.assoc, (Q.square f).comm, ← Category.assoc, w],
    k⟩

/-- Cone lift with prescribed discrepancy for a linear combination of morphisms. -/
theorem canCone [Finite A] (c : Scint B X' A)
    {I : Type} [Fintype I] (w : I → ℤ) (p : I → (X ⟶ X'))
    (hf : f = ∑ i, w i • Dia.ofHom (p i))
    (e : I → GalAbs k → X.B B.emb A)
    (he : ∀ i, (c.pull (p i)).Sends (e i)) :
    c.CanCone f (fun g => ∑ i, w i • e i g) := by
  obtain ⟨Q, a, ha⟩ := c.exists_mark
  obtain ⟨P, h, t⟩ := Canopy.exists_dom_finite (fun i => Q.base (p i))
    (eventually_all.mpr (fun i => obtain_alg ha (p i) (e i) (he i)))
  choose g comm u using fun i => h i (t i)
  let v : Panel P Q f := ⟨I, w, p, hf, g, comm⟩
  exact via_panel v ha e u

end Scint

/-! ## Existence of edges in degrees at most two -/

namespace Scint

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
open Filter Sing

variable {a b : P.net A} {x y : X.B B.emb A}
variable {τ : GalAbs k →* A} {A' : Type} [CommRing A']
variable {c d : Scint B X A}
variable {e e' : GalAbs k → X.B B.emb A}

lemma finite_sends (c : Scint B X A) [Finite A] : Set.Finite {e | c.Sends e} := by
  let := Canopy.finite_betti B X A
  exact c.finite_sends_of_finite

lemma Mark.exists_sends_of_boundary (ha : c.Mark P a) (h : (P.net A).Boundary a) :
    ∃ e, c.Sends e := by
  obtain ⟨b, db, h⟩ := h.lift_deg ha.deg
  obtain ⟨e, t⟩ := ha.exists_edge db h
  exact ⟨_, t.sends⟩

/-- Edge existence at low degree. -/
theorem exists_sends (c : Scint B X A) [Finite A] (hd : c.deg ≤ 2) (hz : c.betti = 0) :
    ∃ e, c.Sends e := by
  obtain ⟨P, a, ha⟩ := c.exists_mark
  have h := ha.reads.eq.trans hz
  rcases show c.deg = 0 ∨ c.deg = 1 ∨ c.deg = 2 by omega with hd|hd|hd
  · have da := ha.deg.cast (congrArg Nat.cast hd)
    have e : a = 0 := by
      refine Net.ext_deg 0 da (DG.deg_zero ..) (fun x => ?_)
      rw [← ha.reads.at_zero da x, hz, map_zero, Net.val_zero]
    exact ha.exists_sends_of_boundary (by rw [e]; exact DG.boundary_zero _)
  · exact ha.exists_sends_of_boundary ((DG.cl_eq_zero ha.cycle).mp
      (readout.inj_one P.full A _ ((ha.deg.cast (congrArg Nat.cast hd)).cl _) h))
  · obtain ⟨Q, k⟩ := Canopy.fade B P.Y A
    let u := P.rich Q
    apply (ha.refine u).exists_sends_of_boundary
    apply (DG.cl_eq_zero (ha.refine u).cycle).mp
    rw [← DG.Hom.H_cl _ _ ha.cycle]
    exact readout.kill_two (P.enrich Q).full P.full A u.box k _
      ((ha.deg.cast (congrArg Nat.cast hd)).cl _) h

end Scint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
