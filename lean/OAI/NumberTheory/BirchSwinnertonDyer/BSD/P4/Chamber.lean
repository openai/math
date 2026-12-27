module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pier

/-!
# The interior comparison

We construct the analytic transport on every accessible punctured
disk. In gauge form the equation is immediate on a small disk
(destination panel invertible), given any pair of matching seeds.
At legs a common translation specializes both gauges at the proper
logs; this identifies the panels with de Rham coordinates at low
legs and gives a diagonal type at high legs. This also supplies
all the jet tests needed to capture the source lattice at arbitrary
disk size, giving existence there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace MatRep.Duet
open AInf

variable {u : Band p R} {c : Cut p} {d : X.Duet u}

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Band.Access.hp (a : u.Access c) (o : Dir) :=
  (u.punct c).comp (a.pull o)

abbrev log (d : X.Duet u) (o : Dir) (c : Cut p) : u.H c :=
  o.dest 0 (d.shift.b c)

namespace Match

variable (s t : d.Match) (a : u.Access c) (A : X.Desk) (o : Dir)

def panel : Matrix ι ι (u.H c) :=
  A.gauge (s.seed o) c (a.hp o) (d.log o c)

lemma den_panel : Denom (s.panel a A o) (u.hole c (u.den A o c)) := by
  have := A.den_gauge (s.seed o) c (a.hp o) (d.log o c)
  rw [Band.Access.hp, RingHom.comp_apply, Band.Access.pull_of] at this
  exact this

lemma res_panel {k : Cut p} (b : u.Access k) (le : k.a ≤ c.a) :
    (s.panel a A o).map (u.resH le) = s.panel b A o := by
  have pull : (u.resH le).comp (a.hp o) = (b.hp o).comp (Cut.res le) := by
    rw [Band.Access.hp, Band.Access.hp, ← RingHom.comp_assoc,
      show (u.resH le).comp (u.punct c) = (u.punct k).comp (u.res le) from RingHom.ext (u.resH_punct le),
      RingHom.comp_assoc, a.res_pull _ b, RingHom.comp_assoc]
  have l : u.resH le (d.log o c) = d.log o k := by
    cases o
    · exact map_zero _
    · exact d.shift.res le
  rw [panel, Desk.map_gauge, pull, Desk.res_gauge, l]; rfl

abbrev change :=
  (s.seed .toX).tau (t.seed .toX) ((u.punct c).comp (a.dew .toX)) 0

lemma change_panel : (s.change t a).val * t.panel a A o = s.panel a A o := by
  rw [change, ← s.tau t a o]
  simpa only [add_zero] using!
    A.translate_gauge (s.seed o) (t.seed o) c (a.hp o) (d.log o c) 0

/-! ## At legs -/

section
variable {i : ℤ} (hi : i < c.j) (f : u.H c →+* S) (x y : BDRPlus p →+* S)

def rotate (i : ℤ) (f : u.H c →+* S) (x : BDRPlus p →+* S) : MIso ι ι S :=
  (s.seed .toX).tau (s.seed .toX) ((f.comp (u.punct c)).comp (a.dew .toX))
    (-(x (logLeg p i)))

def basisLeg (i : ℤ) (f : u.H c →+* S) (x : BDRPlus p →+* S) (b : X.DChart) :=
  (((s.spiral (-i)).seed .toX).land b).map (x.comp (algebraMap _ _)) * s.rotate a i f x

variable {f x y} (h : u.Twin i (f.comp (u.hole c)) x y)
include h

lemma rotate_panel :
    (s.rotate a i f x).val * (s.panel a A o).map f =
      (A.gauge (s.seed o) c (c.leg hi) (logLeg p i)).map ⇑(o.dest x y) := by
  rw [rotate, ← s.tau s a o, panel, Desk.map_gauge, Desk.map_gauge,
    ← a.leg_pull o hi (f.comp (u.punct c)) h]
  let z := (o.dest x y) (logLeg p i)
  let l := -(x (logLeg p i))
  rw [show A.gauge (s.seed o) c (f.comp (a.hp o)) (f (d.log o c)) =
    A.gauge (s.seed o) c (f.comp (a.hp o)) (z+l) from ?_]
  · exact A.translate_gauge (s.seed o) (s.seed o) c (f.comp (a.hp o)) z l
  rcases d.sound with cr | tr
  · rw [A.gauge_cris _ _ cr, A.gauge_cris _ _ cr _ (z+l)]
  congr 1
  cases o
  · exact (map_zero _).trans (add_neg_cancel _).symm
  · exact (tr.twin c hi f h).trans (sub_eq_add_neg _ _)

include hi

lemma low (lt : i < A.i) (b : X.DChart) :
    (s.basisLeg a i f x b).val * (s.panel a A o).map f =
      ((A.frame.jetIso lt b).map (o.dest x y)).inv := by
  rw [basisLeg, ← (s.spiral (-i)).land o h, spiral_seed, ← MIso.map_map,
    MIso.val_mul, Matrix.mul_assoc, s.rotate_panel a A o hi h, MIso.val_map,
    ← Matrix.map_mul, A.gauge_low _ _ hi lt]; rfl

lemma high (le : A.i ≤ i) {b : X.DChart} {w : ι → ℤ} (hb : DR.Adapted (K := base p) b w) :
    ∃ K : MIso ι ι S,
    (s.basisLeg a i f x b).val * (s.panel a A o).map f =
      weightDiag ((f.comp (u.hole c)) (u.face o (xi p i))) w * K.val := by
  obtain ⟨K,k⟩ := A.gauge_high (s.seed o) c hi le hb
  refine ⟨K.map (o.dest x y), ?_⟩
  rw [basisLeg, ← (s.spiral (-i)).land o h, spiral_seed, ← MIso.map_map,
    MIso.val_mul, Matrix.mul_assoc, s.rotate_panel a A o hi h, MIso.val_map,
    ← Matrix.map_mul, k, Matrix.map_mul, map_weightDiag, h.leg]; rfl

end
end Match

/-- A transport problem between frames. -/
structure Scene (d : X.Duet u) where
  o : Dir
  dst : X.Desk
  src : X.Desk
  le : src.i ≤ dst.i
  hd : u.d ≤ dst.i
  has : Nonempty d.Match

namespace Scene
variable (e : d.Scene) (a : u.Access c) (s : d.Match)

lemma captures :
    s.panel a e.dst e.o ∣ s.panel a e.src e.o.rev := by
  apply u.captures e.dst e.o c e.hd (s.den_panel ..)
  intro i ai ic T _ f x y h
  obtain ⟨b,w,hb⟩ := (s.seed .toX).dr.exists_adapted
  obtain ⟨K,k⟩ := s.high a e.dst e.o ic h ai hb
  obtain ⟨L,l⟩ := s.high a e.src e.o.rev ic h (e.le.trans ai) hb
  have d := e.hd.trans ai
  exact captures_diag _ _ _ k l (dvd_diag (map_dvd _
    (((u.link_face _ d).symm.trans (u.link_face _ d)).dvd)) w)

lemma exists_play :
    ∃ P : Matrix ι ι (u.H c), ∀ s : d.Match,
      s.panel a e.dst e.o * P = s.panel a e.src e.o.rev := by
  obtain ⟨t⟩ := e.has
  obtain ⟨P,h⟩ := e.captures a t
  exact ⟨P, fun s => (t.change s a).val_mul_cancel (by
    rw [← Matrix.mul_assoc, Match.change_panel, Match.change_panel, h])⟩

/-- The analytic transport. -/
@[no_expose] def play := (e.exists_play a).choose

lemma play_eq : s.panel a e.dst e.o * e.play a = s.panel a e.src e.o.rev :=
  (e.exists_play a).choose_spec s

lemma cancel {P Q} (h : s.panel a e.dst e.o * P = s.panel a e.dst e.o * Q) : P = Q :=
  (s.den_panel ..).cancel (u.reg_denH _ _ _ e.hd) h

lemma res_play {k : Cut p} (b : u.Access k) (le : k.a ≤ c.a) :
    (e.play a).map (u.resH le) = e.play b := by
  obtain ⟨s⟩ := e.has
  apply e.cancel b s
  rw [play_eq, ← s.res_panel a _ _ b le, ← Matrix.map_mul, play_eq, Match.res_panel]

/-- P continues w times the analytic transport integrally. -/
def Whole (w : R) (P : Matrix ι ι R) : Prop :=
  ∀ {c : Cut p} (a : u.Access c),
    P.map (u.hole c) = u.hole c w • e.play a

namespace Whole
variable {e} {w : R} {P : Matrix ι ι R} (h : e.Whole w P)
include h

lemma panel :
    s.panel a e.dst e.o * P.map (u.hole c) =
      u.hole c w • s.panel a e.src e.o.rev := by
  rw [h a, Matrix.mul_smul, play_eq]

lemma jet {i : ℤ} (lt : i < e.src.i) {f : R →+* S} {x y : BDRPlus p →+* S}
    (t : u.Twin i f x y) (b : X.DChart) :
    ((e.dst.frame.jetIso (lt.trans_le e.le) b).map (e.o.dest x y)).inv * P.map f =
      f w • ((e.src.frame.jetIso lt b).map (e.o.rev.dest x y)).inv := by
  obtain ⟨s⟩ := e.has
  obtain ⟨n,hi⟩ : ∃ n, i < (u.stage n).j :=
    ((u.cofinal_m.eventually (eventually_gt_atTop i.toNat)).mono fun n hi => by
      rw [Band.stage_j]; omega).exists
  obtain ⟨k,rfl⟩ := t.factor (u.stage n) hi
  rw [← s.low (u.access n) _ _ hi t, ← s.low (u.access n) _ _ hi t,
    Matrix.mul_assoc, ← map_chain, ← Matrix.map_mul, h.panel, map_scale, Matrix.mul_smul]; rfl

open scoped _root_.Matrix

lemma series (le : c.j ≤ e.src.i) (v : Cris (base p) X.V) :
    P.map (u.of c) *ᵥ (a.pull e.o.rev ∘ X.series c e.src.B v) =
      u.of c w • (a.pull e.o ∘ X.series c e.dst.B v) := by
  obtain ⟨s⟩ := e.has
  let V (A : X.Desk) o := a.pull o ∘ X.series c A.B v
  have eq (A : X.Desk) o (l : c.j ≤ A.i) :
      s.panel a A o *ᵥ (u.punct c ∘ V A o) =
        u.punct c ∘ (a.dew .toX ∘ (s.seed .toX).echo v) := by
    rw [← s.echo a o v]
    exact A.series_echo (s.seed o) l (a.hp o) v (d.log o c)
  have sm : u.punct c ∘ (u.of c w • V e.dst e.o) =
      u.hole c w • (u.punct c ∘ V e.dst e.o) :=
    funext fun _ => map_mul _ _ _
  have l := le.trans e.le
  have un : IsUnit (s.panel a e.dst e.o) := e.dst.unit_gauge _ _ l ..
  apply (u.punct_inj c).comp_left
  dsimp only
  rw [sm, across, map_chain]
  apply Matrix.mulVec_injective_of_isUnit un
  rw [Matrix.mulVec_mulVec, show (u.punct c).comp (u.of c) = u.hole c from rfl, h.panel,
    Matrix.smul_mulVec, Matrix.mulVec_smul, eq _ _ le, eq _ _ l]

end Whole
end Scene
end MatRep.Duet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
