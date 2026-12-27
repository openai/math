module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Echo

/-!
# Simultaneous leg tests and comparison of unramified coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
namespace Disk
open AInf

variable (u : Band p R) (c : Cut p) {i : ℤ}

namespace Band

lemma exists_twin (o : Dir) (di : u.d ≤ i) (f : R →+* S) (hp : IsUnit (p:S))
    (hn : IsNilpotent (f (u.face o (xi p i)))) :
    ∃ x y, u.Twin i f x y :=
  ⟨_, _, u.twin i f hp (fun o' => (nilradical S).mem_of_dvd
    (map_dvd _ (((u.link_face o di).symm.trans (u.link_face o' di)).dvd)) hn)⟩

lemma Twin.factor {u : Band p R} (hi : i < c.j) {f : R →+* S} {x y : BDRPlus p →+* S}
    (t : u.Twin i f x y) :
    ∃ k : u.H c →+* S, k.comp (u.hole c) = f := by
  have v := u.visible_xi c hi
  obtain ⟨j,rfl⟩ := v.thick.exists_extend v.reg f
    (by rw [← map_natCast x]; exact (bdrUnit p).map _) (t.nil .toX)
  exact ⟨Loc.lift _ j (t.unit c.a), RingHom.ext fun _ => Loc.lift_of ..⟩

/-- Detect an identity by simultaneous (nilpotent) tests at one leg. -/
lemma detect (di : u.d ≤ i) (hi : i < c.j) {a b : u.D c}
    (h : ∀ {S : Type} [CommRing S] (f : u.D c →+* S) {x y : BDRPlus p →+* S},
      u.Twin i (f.comp (u.of c)) x y → f a = f b) :
    a = b := by
  refine sub_eq_zero.mp (u.sep_xi c hi _ fun n => ?_)
  let f := Ideal.Quotient.mk (Ideal.span {u.of c (u.x (xi p i)) ^ n})
  obtain ⟨_,_,t⟩ := u.exists_twin .toX di (f.comp (u.of c))
    (by rw [← map_natCast f]; exact (Disc.unit ..).map _)
    ⟨n, by rw [RingHom.comp_apply, ← map_pow f]
           exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)⟩
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h f t))

end Band

namespace Cut
variable (hi : i < c.j)

abbrev atLeg := (c.leg hi).comp c.dew

lemma gal_leg (a) (g : Gp p) :
    incPlus p (c.atLeg hi (Dew.gal g a)) = g • incPlus p (c.atLeg hi a) := by
  have e : (incPlus p).comp ((c.atLeg hi).comp (Dew.gal g)) =
      (galt g).comp ((incPlus p).comp (c.atLeg hi)) := by
    apply Dew.ext
    intro b
    simp only [RingHom.comp_apply, Dew.gal_of, atLeg, dew_of, leg_of]
    rw [legPlus_smul, BDRPlus.algebraMap_smul]
    rfl
  exact RingHom.congr_fun e _

lemma alg_leg {a} (ha : ∀ᶠ g in 𝓝 1, Dew.gal g a = a) :
    ∃ b : PadicAlgCl p, algebraMap _ _ b = c.atLeg hi a := by
  obtain ⟨b,e⟩ := BDR.invariant_eventually _ (ha.mono fun g h => (c.gal_leg hi a g).symm.trans (by rw [h]))
  exact ⟨b, BDRPlus.inj p (by rw [← IsScalarTower.algebraMap_apply]; exact e)⟩

end Cut
namespace Band
variable {u c}

abbrev Access.dew (a : u.Access c) (o : Dir) := (a.pull o).comp c.dew

lemma Labels.dew_high (l : u.Labels) (hi : u.d < c.j) (A : u.Access c)
    {a b : Dew p}
    (ha : ∀ᶠ g in 𝓝 1, Dew.gal g a = a)
    (hb : ∀ᶠ g in 𝓝 1, Dew.gal g b = b)
    (hab : ∀ g ∈ l.L, Dew.gal g b = a) :
    A.dew .toX a = A.dew .toY b := by
  obtain ⟨α,h⟩ := c.alg_leg hi ha
  obtain ⟨β,k⟩ := c.alg_leg hi hb
  apply u.detect c le_rfl hi
  intro S _ f x y t
  have e := l.constants t α β fun g hg => (algebraMap _ (BDR p)).injective (by
    rw [← BDR.smul_algebraMap, IsScalarTower.algebraMap_eq _ (BDRPlus p), RingHom.comp_apply,
      RingHom.comp_apply, h, k, ← c.gal_leg, hab _ hg])
  rw [h, k] at e
  unfold Access.dew
  simp only [RingHom.comp_apply]
  rw [← RingHom.comp_apply f, A.leg_pull .toX hi f t, ← RingHom.comp_apply f, A.leg_pull .toY hi f t]
  exact e

lemma Access.res_dew {d : Cut p} (A : u.Access c) (B : u.Access d)
    (le : d.a ≤ c.a) (o : Dir) :
    (u.res le).comp (A.dew o) = B.dew o := by
  rw [dew, ← RingHom.comp_assoc, A.res_pull _ B, RingHom.comp_assoc, Cut.res_dew]

lemma Labels.dew (l : u.Labels) (A : u.Access c)
    {a b : Dew p}
    (ha : ∀ᶠ g in 𝓝 1, Dew.gal g a = a)
    (hb : ∀ᶠ g in 𝓝 1, Dew.gal g b = b)
    (hab : ∀ g ∈ l.L, Dew.gal g b = a) :
    A.dew .toX a = A.dew .toY b := by
  obtain ⟨n,le⟩ := u.cofinal c
  rw [← (u.access n).res_dew A le, ← (u.access n).res_dew A le, RingHom.comp_apply (u.res le),
    RingHom.comp_apply (u.res le),
    l.dew_high (u.d_lt n) (u.access n) ha hb hab]

end Band
end Disk

namespace MatRep

variable {u : Band p R}

structure Duet (X : LocalRep p ι) (u : Band p R) where
  labels : u.Labels
  shift : u.Shift
  sound : X.IsCris ∨ shift.TrueLog

namespace Duet

/-- A pair of matching bases. -/
structure Match (d : X.Duet u) where
  seed (o : Dir) : X.Seed
  xy (g) (hg : g ∈ d.labels.L) : (seed .toY).move g = seed .toX

namespace Match
variable {d : X.Duet u} (s t : d.Match)

def spiral (i : ℤ) : d.Match where
  seed o := (s.seed o).spiral i
  xy g hg := by rw [Seed.move_spiral, s.xy g hg]

lemma spiral_seed (i : ℤ) (o : Dir) : (s.spiral i).seed o = (s.seed o).spiral i := rfl

variable {c : Cut p} (a : u.Access c)

lemma dew (o : Dir) (F : X.Seed → X.Seed → Dew p)
    (hF : ∀ g x y, F (x.move g) (y.move g) = Dew.gal g (F x y)) :
    a.dew o (F (s.seed o) (t.seed o)) =
      a.dew .toX (F (s.seed .toX) (t.seed .toX)) := by
  have h (o : Dir) : ∀ᶠ g in 𝓝 1, Dew.gal g (F (s.seed o) (t.seed o)) = F (s.seed o) (t.seed o) :=
    ((s.seed o).eventually_move.and (t.seed o).eventually_move).mono fun _ e => by rw [← hF, e.1, e.2]
  cases o
  · rfl
  · exact (d.labels.dew a (h _) (h _) (fun g hg => by rw [← hF, s.xy g hg, t.xy g hg])).symm

lemma echo (o : Dir) (v : Cris (base p) X.V) :
    a.dew o ∘ (s.seed o).echo v =
      a.dew .toX ∘ (s.seed .toX).echo v :=
  funext fun i => s.dew s a o (fun x _ => x.echo v i)
    (fun g x _ => congrFun (x.move_echo v g).symm i)

open Polynomial (mapRingHom)

lemma translation (o : Dir) :
    ((s.seed o).translation (t.seed o)).map (mapRingHom (a.dew o)) =
    ((s.seed .toX).translation (t.seed .toX)).map (mapRingHom (a.dew .toX)) := by
  apply MIso.ext
  refine Matrix.ext fun i j => Polynomial.ext fun n => ?_
  simp only [MIso.val_map, Matrix.map_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact s.dew t a o (fun x y => ((x.translation y).val i j).coeff n)
    (fun _ _ _ => by rw [Seed.move_translation]; exact Polynomial.coeff_map ..)

lemma tau (o : Dir) (f : u.D c →+* S) (z : S) :
    (s.seed o).tau (t.seed o) (f.comp (a.dew o)) z =
      (s.seed .toX).tau (t.seed .toX) (f.comp (a.dew .toX)) z := by
  rw [Seed.tau, Seed.tau, ← MIso.eval_map, s.translation t a o, MIso.eval_map]

lemma land (o : Dir) {i} {f : R →+* S} {x y : BDRPlus p →+* S}
    (h : u.Twin i f x y) (b : X.DChart) :
    ((s.seed o).land b).map ((o.dest x y).comp (algebraMap _ _)) =
      ((s.seed .toX).land b).map (x.comp (algebraMap _ _)) := by
  cases o
  · rfl
  symm
  apply MIso.ext
  refine Matrix.ext fun i j => d.labels.constants h _ _ (fun g hg => ?_)
  rw [← s.xy g hg, Seed.move_land]; rfl

end Match
end Duet
end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
