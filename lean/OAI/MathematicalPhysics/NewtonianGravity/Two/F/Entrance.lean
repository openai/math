module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Resonate
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Join
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade
import OAI.MathematicalPhysics.NewtonianGravity.UMonad
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

/-!
## Joining filled routes

Here we realize binary composition of the legs of the entrance construction,
including first derivatives of their action on framed planar points. The joins use
a flat positive mesh, to be physical. At mesh zero the composition law on framed
points is exact. We obtain it modulo flat errors, including in first derivatives,
by putting the wind dial into the parameter dependence of the legs. This is done
for composition generally (independent of the resonance signals).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance

open Ul Leg Pair
open scoped Gauge Close FastNormed

variable [World]

variable {T : Setup} {c : Clock} {p q r : Post} {A B C : Leg ℝ}
local notation "D" => ℝ × Dock
local notation "K" => Ul ℝ

def dir (t : K) (w : Ul Pair) (b : K) : Ul D :=
  pair t (pair (pair w 0) (pair 0 b))

/-- Chain in one direction. `i` is the variation of the input for the left factor,
`j` for the right factor, `k` for the composite. -/
structure Responses (c : Clock) (p q : Post) (A B C : Leg ℝ)
    (i j k : Ul D) : Prop where
  center : ud C.center p.z k ≈⟦c.p⟧ ud B.center q.z j
  east : ud C.east p.z k ≈⟦c.p⟧
    ud B.east q.z j * A.east p.z + B.east q.z * ud A.east p.z i
  north : ud C.north p.z k ≈⟦c.p⟧
    ud B.north q.z j * A.north p.z + B.north q.z * ud A.north p.z i

/-- Realized join and its derivative composition law modulo flats. -/
def Link (c : Clock) (p q : Post) (A B C : Leg ℝ) : Prop :=
  ∀ {t w b v}, t ≼⟦c.p⟧ 1 → un w ≼⟦c.p⟧ 1 → b ≼⟦c.p⟧ 1 →
    ud A.center p.z (dir t w 0) ≈⟦c.p⟧ v →
    Responses c p q A B C (dir t w 0) (dir t v b) (dir t w b)

namespace Glue

/-! ## Adding the mesh parameter -/

abbrev P := ℝ × Pair

def lift (A : Leg ℝ) : Leg P := A.pull Ul.fst

def plug (x : Ul D) (m : Ul Pair) := pair (pair x.fst m) x.snd

def project (z : Ul (P × Dock)) := pair z.fst.fst z.snd

lemma section_eq (x : Ul D) (m : Ul Pair) : project (plug x m) = x := by
  simp only [project, plug, fst_pair, snd_pair, pair_fst_snd]

local notation:50 x " =~ " y:50 => x ≈⟦c.p⟧ y

lemma project_close {y z} (h : y =~ z) : project y =~ project z :=
  h.nfst.nfst.npair h.nsnd

lemma plug_close {x y m n} (h : x =~ y) (k : m =~ n) : plug x m =~ plug y n :=
  (h.nfst.npair k).npair h.nsnd

lemma plug_bound {x} (hx : un x ≼⟦c.p⟧ 1) : un (plug x 0) ≼⟦c.p⟧ 1 := by
  vgrade [hx] unfolding [plug]

lemma lifted (ha : Route T c p q A) :
    Pulled c.p (plug p.z 0) Ul.fst A (lift A) := by
  have hx := plug_bound ha.valid.bound
  exact Valid.pull _ (by change A.Valid _ (project _); rw [section_eq]; exact ha.valid)
    ((Good.id hx.vfst).fst) hx

lemma life (ha : Route T c p q A) {z} (hz : z =~ plug p.z 0) :
    (lift A).Wet T z.fst.fst z ∧ (lift A).q z ≍⟦c.g⟧ 1 := by
  have h := project_close hz
  rw [section_eq] at h
  rw [(lifted ha).q hz]
  refine ⟨(lifted ha).wet hz ?_, ha.trans h⟩
  simpa only [project, fst_pair] using ha.wet h

/-! ## The planar slice at mesh zero -/

abbrev Slice := ℝ × Pair × ℝ

def base (p : Post) : Ul Slice := pair 1 (pair p.x 0)

def arg (s : Ul Slice) := dir s.fst s.snd.fst s.snd.snd

def first (s : Ul Slice) := dir s.fst s.snd.fst 0

def nextArg (A : Leg ℝ) (s : Ul Slice) :=
  dir s.fst (A.center (first s)) s.snd.snd

lemma dir_close {t w b t' w' b'} (h : t =~ t') (k : w =~ w') (j : b =~ b') :
    dir t w b =~ dir t' w' b' := by
  unfold dir; vgrade [h, k, j]

lemma nominal (p : Post) : dir 1 p.x 0 = p.z := by
  unfold Post.z dir atZero; rw [upair_zero]

lemma arg_base (p : Post) : arg (base p) = p.z := by
  simp only [arg, base, fst_pair, snd_pair, nominal]

lemma first_base (p : Post) : first (base p) = p.z := by
  simp only [first, base, fst_pair, snd_pair, nominal]

lemma arg_near {s} (h : s =~ base p) : arg s =~ p.z := by
  rw [← arg_base]
  exact dir_close h.nfst h.nsnd.nfst h.nsnd.nsnd

lemma first_near {s} (h : s =~ base p) : first s =~ p.z := by
  rw [← first_base]
  exact dir_close h.nfst h.nsnd.nfst .nrefl

lemma next_near (ha : Route T c p q A) {s} (h : s =~ base p) :
    nextArg A s =~ q.z := by
  rw [← nominal]
  have hx := h.nfst
  have hb := h.nsnd.nsnd
  simp only [base, fst_pair, snd_pair] at hx hb
  exact dir_close hx (((first_near h).nmap ha.valid.center_good).ntrans ha.point) hb

lemma left_at (s) :
    left (plug (arg s) 0) 0 = plug (first s) 0 := by
  simp only [left, plug, arg, dir, first, fst_pair, snd_pair]

lemma right_at (ha : Route T c p q A) {s} (h : s =~ base p) :
    (lift A).right (plug (arg s) 0) 0 = plug (nextArg A s) 0 := by
  have hf :
      (lift A).f (plug (first s) 0) = A.f (first s) :=
    congrArg _ (section_eq (first s) 0)
  have hout : (A.f (first s)).fst = pair (A.center (first s)) 0 := by
    rw [← pair_fst_snd (A.f _).fst, ha.valid.planar (first_near h)]; rfl
    simp only [first, dir, snd_pair, fst_pair]
  rw [right, left_at, hf, rightOf, hout]
  simp only [plug, arg, dir, nextArg, fst_pair, snd_pair]

lemma left_base : left (plug p.z 0) 0 = plug p.z 0 := by
  rw [← arg_base, left_at, arg_base, first_base]

lemma right_base (ha : Route T c p q A) :
    (lift A).right (plug p.z 0) 0 =~ plug q.z 0 := by
  rw [← arg_base, right_at ha .nrefl]
  exact plug_close (next_near ha .nrefl) .nrefl

abbrev Joint (T : Setup) (c : Clock) (p : Post) (A B : Leg ℝ) :=
  Joined T c.p (plug p.z 0) Ul.fst Ul.snd (lift A) (lift B)

lemma join (hT : T.Good) (ha : Route T c p q A) (hb : Route T c q r B) :
    ∃ J, Joint T c p A B J := by
  have hx := plug_bound ha.valid.bound
  refine Leg.join _ hT c.small_p hx ?_ ((lifted hb).valid.shift (right_base ha))
    (Good.id hx.vfst).fst (Good.id hx.vfst).snd ?_
  · rw [left_base]
    exact (lifted ha).valid
  · rw [plug, fst_pair, snd_pair]
    vgrade []

variable {J : Leg P} (ha : Route T c p q A) (hb : Route T c q r B) (hj : Joint T c p A B J)
include ha hb hj

lemma dry {s} (h : s =~ base p) :
    J.center (plug (arg s) 0) = B.center (nextArg A s) ∧
    J.east (plug (arg s) 0) = B.east (nextArg A s) * A.east (first s) ∧
    J.north (plug (arg s) 0) = B.north (nextArg A s) * A.north (first s) := by
  have hz := plug_close (arg_near h) (Gauge.LT.nrefl (x := 0))
  have hl := plug_close (first_near h) (Gauge.LT.nrefl (x := 0))
  have hr := plug_close (next_near ha h) (Gauge.LT.nrefl (x := 0))
  have dial : (plug (arg s) 0).fst.snd = 0 := by rw [plug, fst_pair, snd_pair]
  have planar : (plug (arg s) 0).snd.fst.snd = 0 := by
    simp only [plug, arg, dir, fst_pair, snd_pair]
  rw [hj.center hz dial, hj.east hz dial planar, hj.north hz dial planar, right_at ha h,
    left_at, (lifted ha).east hl, (lifted ha).north hl, (lifted hb).east hr,
    (lifted hb).north hr, (lifted hb).center hr]
  simp only [plug, fst_pair, snd_pair, pair_fst_snd, and_self]

/-! ## Filling -/

omit ha hb hj in
structure Filled (c : Clock) (p : Post) (J : Leg P) (C : Leg ℝ) (m : Ul Pair) :
    Prop extends Pulled c.p p.z (fun t => pair t m) J C where
  small : m ≈⟦c.p⟧ (0 : Ul Pair)

lemma fill :
    ∃ m C, Filled c p J C m ∧
      (∀ y, y =~ p.z → C.Wet T y.fst y ∧ C.q y ≍⟦c.g⟧ 1) := by
  obtain ⟨m, mesh, hs, h₁, h₂⟩ := c.coarse_mesh
  have small : m =~ 0 := by rwa [sub_zero]
  let a (t : K) := pair t m
  have pulled : Pulled c.p p.z a J (J.pull a) := by
    apply Valid.pull _ _ _ ha.valid.bound
    · exact hj.valid.shift (plug_close .nrefl small)
    · have hm : Good c.p ⊤ (fun _ : K => m) p.z.fst 1 :=
        (Good.const _).mono hs.le
      exact (Good.id ha.valid.bound.vfst).pair hm
  refine ⟨m, _, ⟨pulled, small⟩, ?_⟩
  intro y hy
  have hz := plug_close hy small
  obtain ⟨b, hl, hr, hq, hw⟩ := hj.law hz
  rw [left_base] at hl
  obtain ⟨wl, tl⟩ := life ha hl
  obtain ⟨wr, tr⟩ := life hb (hr.ntrans (right_base ha))
  have hl' : (left (plug y m) b).fst = (plug y m).fst := fst_pair ..
  have hr' : ((lift A).right (plug y m) b).fst = (plug y m).fst := fst_pair ..
  rw [hl'] at wl
  rw [hr'] at wr
  have he : (plug y m).fst.snd = m := by rw [plug, fst_pair, snd_pair]
  rw [he] at hq hw
  have st := hw mesh wl wr
  rw [show (plug y m).fst.fst = y.fst from by rw [plug, fst_pair, fst_pair]] at st
  refine ⟨pulled.wet hy st, ?_⟩
  rw [pulled.q hy]
  exact (hq.mono c.pg).trans (by vgrade [tl, tr, h₁, h₂])

omit ha hb hj

/-! ## Differentiating composite actions -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {d : Ul Slice}

/-- Read through first order on the planar slice; value and derivative up to flat errors. -/
structure Eval (c : Clock) (p : Post) (d : Ul Slice)
    (f : Ul Slice → Ul E) (x v : Ul E) : Prop where
  cont : UCont 1 f (base p)
  near : f (base p) ≈⟦c.p⟧ x
  tangent : ud f (base p) d ≈⟦c.p⟧ v
  bx : un x ≼⟦c.p⟧ 1
  bv : un v ≼⟦c.p⟧ 1

lemma Eval.post {f : Ul Slice → Ul E} {x v} (e : Eval c p d f x v)
    {g : Ul E → Ul F} (hg : Good c.p ⊤ g x 1) :
    Eval c p d (fun s => g (f s)) (g x) (ud g x v) := by
  have h := (hg.shift e.near).oneCont
  refine ⟨e.cont.post h, hg.vcont e.near, ?_, hg.val, hg.vbound e.bv⟩
  rw [ud_post e.cont h]
  exact hg.vdiff e.bv e.near e.tangent

lemma Eval.mul {f g : Ul Slice → Ul End} {x y v w}
    (e : Eval c p d f x v) (a : Eval c p d g y w) :
    Eval c p d (fun s => f s * g s) (x * y) (v * y + x * w) := by
  have r := ud_end_mul e.cont a.cont d
  refine ⟨e.cont.end_mul a.cont, ?_, ?_, ?_, ?_⟩ <;>
    vgrade [r, e.near, e.tangent, a.near, a.tangent, e.bx, a.bx, e.bv, a.bv]

/-- Compare two evaluations of the same function germ. -/
lemma Eval.same {f g : Ul Slice → Ul E} {x y u v}
    (e : Eval c p d f x u) (a : Eval c p d g y v)
    (h : ∀ s, s =~ base p → f s = g s) :
    x =~ y ∧ u =~ v := by
  have eqn := ud_eq_of_monad c.small_p e.cont.internal a.cont.internal h d
  constructor
  · exact e.near.nsymm.ntrans ((h _ .nrefl).symm ▸ a.near)
  · exact e.tangent.nsymm.ntrans (eqn.symm ▸ a.tangent)

lemma dz_bound : un p.z ≼⟦c.p⟧ 1 := by
  vgrade [p.dx.mono (bot_le (a := c.p))] unfolding [Post.z, atZero]

lemma eval_arg (hd : un d ≼⟦c.p⟧ 1) : Eval c p d arg p.z (arg d) := by
  refine ⟨?_, by rw [arg_base]; exact .nrefl, ?_, dz_bound,
    by vgrade [hd] unfolding [arg, dir]⟩
  · unfold arg dir; ujet
  · unfold arg dir; udiff; exact .nrefl

lemma eval_first (hd : un d ≼⟦c.p⟧ 1) : Eval c p d first p.z (first d) := by
  refine ⟨?_, by rw [first_base]; exact .nrefl, ?_, dz_bound,
    by vgrade [hd] unfolding [first, dir]⟩
  · unfold first dir; ujet
  · unfold first dir; udiff; exact .nrefl

lemma eval_plug (hd : un d ≼⟦c.p⟧ 1) {m} (hm : m =~ 0) :
    Eval c p d (fun s => plug (arg s) m) (plug p.z 0) (plug (arg d) 0) := by
  have h := eval_arg (p := p) hd
  refine ⟨?_, plug_close h.near hm, ?_, plug_bound h.bx, plug_bound h.bv⟩
  · unfold plug; ujet [h.cont]
  · unfold plug
    udiff [h.cont]
    exact plug_close h.tangent .nrefl

include ha in
lemma eval_next (hd : un d ≼⟦c.p⟧ 1) {v}
    (hv : ud A.center p.z (first d) =~ v) :
    Eval c p d (nextArg A) q.z (dir d.fst v d.snd.snd) := by
  have h := (eval_first hd).post ha.valid.center_good
  refine ⟨?_, next_near ha .nrefl, ?_, dz_bound, ?_⟩
  · unfold nextArg dir; ujet [h.cont]
  · unfold nextArg dir; udiff [h.cont]
    exact dir_close .nrefl (h.tangent.ntrans hv) .nrefl
  · vgrade [hv.nsymm.nbound h.bv, hd] unfolding [dir]

/-- Common evaluation at plug 0 lets us match strip endpoints. -/
lemma bridge {G : Ul (P × Dock) → Ul E} {m f g x y u v}
    (hd : un d ≼⟦c.p⟧ 1) (hm : m =~ 0)
    (hG : Good c.p ⊤ G (plug p.z 0) 1)
    (e : Eval c p d f x u) (a : Eval c p d g y v)
    (hf : ∀ s, s =~ base p → f s = G (plug (arg s) m))
    (hg : ∀ s, s =~ base p → G (plug (arg s) 0) = g s) :
    x =~ y ∧ u =~ v := by
  have l := e.same ((eval_plug hd hm).post hG) hf
  have r := ((eval_plug hd .nrefl).post hG).same a hg
  exact ⟨l.1.ntrans r.1, l.2.ntrans r.2⟩

end

include ha hb hj

lemma match_dir {m} (f : Filled c p J C m) {d v}
    (hd : un d ≼⟦c.p⟧ 1) (hv : ud A.center p.z (first d) =~ v) :
    C.center p.z =~ B.center q.z ∧
    C.east p.z =~ B.east q.z * A.east p.z ∧
    C.north p.z =~ B.north q.z * A.north p.z ∧
    Responses c p q A B C (first d) (dir d.fst v d.snd.snd) (arg d) := by
  have a := eval_first (p := p) hd
  have b := eval_next ha hd hv
  have j := eval_arg (p := p) hd

  have x := bridge hd f.small hj.valid.center_good
    (j.post f.valid.center_good) (b.post hb.valid.center_good)
    (fun _ h => f.center (arg_near h))
    (fun _ h => (dry ha hb hj h).1)
  have y := bridge hd f.small hj.valid.east_good
    (j.post f.valid.east_good) ((b.post hb.valid.east_good).mul (a.post ha.valid.east_good))
    (fun _ h => f.east (arg_near h))
    (fun _ h => (dry ha hb hj h).2.1)
  have z := bridge hd f.small hj.valid.north_good
    (j.post f.valid.north_good) ((b.post hb.valid.north_good).mul (a.post ha.valid.north_good))
    (fun _ h => f.north (arg_near h))
    (fun _ h => (dry ha hb hj h).2.2)
  exact ⟨x.1, y.1, z.1, x.2, y.2, z.2⟩

lemma link {m} (f : Filled c p J C m) : Link c p q A B C := by
  intro t w b v ht hw hb' hv
  have hd : un (pair t (pair w b)) ≼⟦c.p⟧ 1 := by vgrade [ht, hw, hb']
  have hv' : ud A.center p.z (first (pair t (pair w b))) =~ v := by
    simpa only [first, fst_pair, snd_pair]
  simpa only [arg, first, fst_pair, snd_pair] using (match_dir ha hb hj f hd hv').2.2.2

omit ha hb hj in
lemma compose {P Q R U V W : Ul End}
    (hP : un P ≼⟦⊥⟧ 1)
    (hV : un V ≼⟦c.p⟧ 1) (a : U * P =~ Q) (b : V * Q =~ R) (h : W =~ V * U) :
    W * P =~ R := by
  vgrade [hP.mono (bot_le (a := c.p)), hV, a, b, h]

end Glue

open Glue in
theorem Route.join (hT : T.Good)
    (ha : Route T c p q A) (hb : Route T c q r B) :
    ∃ C, Route T c p r C ∧ Link c p q A B C := by
  obtain ⟨J, hj⟩ := Glue.join hT ha hb
  obtain ⟨_, C, f, h⟩ := fill ha hb hj
  obtain ⟨x, e, n, _⟩ := match_dir ha hb hj f (d := 0) (by vgrade []) .nrefl
  refine ⟨C, ?_, Glue.link ha hb hj f⟩
  exact ⟨f.valid, fun hy => (h _ hy).1, fun hy => (h _ hy).2, x.ntrans hb.point,
    compose p.dE hb.valid.east_good.val ha.east hb.east e,
    compose p.dN hb.valid.north_good.val ha.north hb.north n⟩

local notation "bp" => (bot_le : ⊥ ≤ c.p)
local notation "bl" => (bot_le : ⊥ ≤ c.l)
local notation:50 x " =~ " y:50 => x ≈⟦c.p⟧ y

/-! ## Limited frames -/

lemma vbd (p : Post) : un p.v ≼⟦⊥⟧ 1 := by vgrade [p.dE] unfolding [Post.v]
lemma wbd (p : Post) : un p.w ≼⟦⊥⟧ 1 := by vgrade [p.dE] unfolding [Post.w]

lemma change_frame {U P Q : Ul End} (hP : udet P = 1) (hp : un P ≼⟦⊥⟧ 1)
    (hq : un Q ≼⟦⊥⟧ 1) (h : U * P =~ Q) : un U ≼⟦⊥⟧ 1 := by
  have huv := (h.mono bot_le).nbound hq
  have hp' : un (uadj P) ≼⟦⊥⟧ 1 := by vgrade [hp] unfolding [uadj]
  rw [← mul_one U, ← umul_adj_cancel hP, ← mul_assoc]
  vgrade [huv, hp']

namespace Route
variable (h : Route T c p q A)
include h

lemma bounded_east : un (A.east p.z) ≼⟦⊥⟧ 1 := change_frame p.eDet p.dE q.dE h.east

lemma bounded_north : un (A.north p.z) ≼⟦⊥⟧ 1 := change_frame p.nDet p.dN q.dN h.north

lemma v : uclm (A.east p.z) p.v =~ q.v := by
  vgrade [h.east] unfolding [Post.v]

lemma w : uclm (A.east p.z) p.w =~ q.w := by
  vgrade [h.east] unfolding [Post.w]

end Route

/-! ## Product rules on transported tangents -/

lemma Responses.tangent {i j k} (h : Responses c p q A B C i j k)
    (ha : Route T c p q A) (hb : Route T c q r B) (hj : un j ≼⟦c.p⟧ 1) :
    uclm (ud C.east p.z k) p.v =~
      uclm (ud B.east q.z j) q.v + uclm (B.east q.z) (uclm (ud A.east p.z i) p.v) := by
  vgrade [h.east, ha.v, hb.valid.east_good.vbound hj, (vbd p).mono bp]

lemma Responses.normal {i j k} (h : Responses c p q A B C i j k)
    (ha : Route T c p q A) (hb : Route T c q r B) (hj : un j ≼⟦c.p⟧ 1) :
    ud C.north p.z k * p.N =~
      ud B.north q.z j * q.N + B.north q.z * (ud A.north p.z i * p.N) := by
  vgrade [h.north, ha.north, hb.valid.north_good.vbound hj, p.dN.mono bp]

lemma flat {E : Type} [NormedAddCommGroup E] {u w : Ul E} (h : u =~ w) :
    u ≈⟦c.l⟧ w := h.mono c.lp

lemma dir_base (x : Ul Pair) : dir 0 x 0 = atZero 0 x := by
  rw [dir, atZero, upair_zero]

lemma dir_spin (x : Ul Pair) : dir 1 x 0 = spin + atZero 0 x := by
  vgrade [] unfolding [dir, spin, atZero]

lemma dir_spin0 : dir 1 0 0 = spin := by vgrade [] unfolding [dir, spin]

variable {L : K} {a b a' b' : ℝ} {G G' : End}
local notation "high" => c.sl (-1/16)

lemma curve_scale (h : Amp c p q A L a b G) (hl : L ≍⟦c.l⟧ high)
    {x} (hx : un x ≼⟦c.l⟧ L) :
    un (uclm (ud A.east p.z (atZero 0 x)) p.v) ≼⟦c.l⟧ L^2 := by
  have hy : un (L⁻¹ • x) ≼⟦c.l⟧ 1 := by vgrade c.sl_small [hl, hx]
  have m := h.curve _ hy
  have e : uclm (ud A.east p.z (atZero 0 x)) p.v =
      L • uclm (ud A.east p.z (atZero 0 (L⁻¹ • x))) p.v := by
    vgrade c.sl_small [hl] unfolding [ud, atZero]
  rw [e]
  vgrade c.sl_small [hl, m]

lemma signature_add (ha : Route T c p q A) (hb : Route T c q r B)
    (j : Link c p q A B C) (hl : L ≍⟦c.l⟧ high)
    (s : Amp c p q A L a b G) (t : Amp c q r B L a' b' G') :
    Amp c p r C L (a + a') (b + b') (G + G') := by
  have hp : L ≍⟦c.p⟧ 1 := (hl.mono c.lp).trans (c.sl_unit _)
  -- Spin
  let x := ud A.center p.z spin
  have e : ud A.center p.z spin = x := rfl
  have hx : un (x - (std a * L) • q.w) ≺⟦c.l⟧ L := s.pos
  have hx' : un x ≼⟦c.l⟧ L := by vgrade c.sl_small [hl, hx, (wbd q).mono bl]
  have js : Responses c p q A B C spin (spin + atZero 0 x) spin := by
    have d := j (t := 1) (w := 0) (b := 0) (v := x)
      (by vgrade []) (by vgrade []) (by vgrade []) (by rw [dir_spin0, e]; exact .nrefl)
    rwa [dir_spin0, dir_spin x] at d
  have bt : un (B.east q.z) ≼⟦c.l⟧ 1 := hb.bounded_east.mono bl
  have wt := flat hb.w
  constructor
  · have eqn : ud B.center q.z (spin + atZero 0 x) =
        ud B.center q.z spin + uclm (B.east q.z) x := by
      rw [← hb.valid.east_apply]
      vgrade [] unfolding [ud]
    rw [show std (a + a') = std a + std a' from rfl]
    vgrade c.sl_small [hl, flat js.center, eqn, t.pos, wt, hx, bt]
  · have h := flat (js.tangent ha hb (by vgrade [hp, hx'.mono c.lp] unfolding [spin, atZero]))
    have eqn : ud B.east q.z (spin + atZero 0 x) =
        ud B.east q.z spin + ud B.east q.z (atZero 0 x) := by vgrade [] unfolding [ud]
    rw [show std (b + b') = std b + std b' from rfl]
    vgrade c.sl_small [hl, h, eqn, curve_scale t hl hx', t.slope, s.slope, wt, bt]
  · intro u hu
    let v := uclm (A.east p.z) u
    have hv : un v ≼⟦c.l⟧ 1 := by vgrade [ha.bounded_east.mono bl, hu] unfolding [v]
    have d := j (t := 0) (w := u) (b := 0) (v := v)
      (by vgrade []) (hu.mono c.lp) (by vgrade [])
      (by rw [dir_base, ha.valid.east_apply]; exact .nrefl)
    rw [dir_base, dir_base] at d
    have h := flat (d.tangent ha hb (by vgrade [hv.mono c.lp] unfolding [atZero]))
    vgrade c.sl_small [hl, h, t.curve v hv, s.curve u hu, bt]
  · have d := j (t := 0) (w := p.v) (b := 0) (v := q.v)
      (by vgrade []) ((vbd p).mono bp) (by vgrade [])
      (by rw [dir_base, ha.valid.east_apply]; exact ha.v)
    rw [dir_base, dir_base] at d
    have h := flat (d.normal ha hb (by vgrade [(vbd q).mono bp] unfolding [atZero]))
    rw [show std (G + G') = std G + std G' from rfl]
    vgrade c.sl_small [hl, h, t.normal, s.normal, flat hb.north, hb.bounded_north.mono bl]

/-! ## Quiet stages -/

lemma quiet (hl : L ≍⟦c.l⟧ high) (ha : A.Valid c.l p.z) :
    Amp c p q A L 0 0 0 := by
  have ht : un spin ≼⟦c.l⟧ 1 := by vgrade [] unfolding [spin]
  have hv := (vbd p).mono bl
  have zr : std (0 : ℝ) = 0 := rfl
  have ze : std (0 : End) = 0 := rfl
  constructor
  · vgrade c.sl_small [hl, zr, ha.center_good.vbound ht]
  · vgrade c.sl_small [hl, zr, ha.east_good.vbound ht, hv]
  · intro v h
    have hx : un (atZero (0 : K) v) ≼⟦c.l⟧ 1 := by vgrade [h] unfolding [atZero]
    vgrade c.sl_small [hl, ha.east_good.vbound hx, hv]
  · have hx : un (atZero (0 : K) p.v) ≼⟦c.l⟧ 1 := by vgrade [hv] unfolding [atZero]
    vgrade c.sl_small [hl, ze, ha.north_good.vbound hx, p.dN.mono bl]

lemma sail (hs : Frame.CanSteer T)
    (hl : L ≍⟦c.l⟧ high)
    (hp : un p.x ≤ std T.r) (hq : un q.x ≤ std T.r) :
    ∃ A, Route T c p q A ∧ Amp c p q A L 0 0 0 := by
  obtain ⟨A, ha⟩ := Leg.steer c (M := q.E * uadj p.E) (N := q.N * uadj p.N) (u := 1)
    hs c.sqrt_pos c.sqrt_inf (by trop [c.pos, c.inf]) (by vgrade []) hp hq
    (by rw [udet_mul, udet_adj, p.eDet, q.eDet, one_mul])
    (by rw [udet_mul, udet_adj, p.nDet, q.nDet, one_mul])
    (by vgrade [p.dE, q.dE] unfolding [uadj])
    (by vgrade [p.dN, q.dN] unfolding [uadj])
  have he : exp (-sqrt c.K) ≺⟦c.p⟧ 1 := by
    simpa only [Clock.sp, Gauge.Scale.ofHeight_apply, Rat.cast_one,
      show std (1 : ℝ) = 1 from rfl, mul_one] using c.tiny_p
  refine ⟨A, ⟨ha.valid.gauge c.lp, fun hy => ha.wet (hy.mono c.lp),
    fun hy => (ha.cost (hy.mono c.lp)).trans (c.sp_unit _),
    (ha.center.mono bp).trans_lt he, ?_, ?_⟩, quiet hl ha.valid⟩
  · unfold Post.z
    vgrade [(ha.east.mono bp).trans_lt he, p.dE.mono bp, uadj_mul_cancel p.eDet]
  · unfold Post.z
    vgrade [(ha.north.mono bp).trans_lt he, p.dN.mono bp, uadj_mul_cancel p.nDet]

/-- Response to final binding. -/
def Test (c : Clock) (p : Post) (A : Leg ℝ) :=
  (ud A.center p.z binding).fst ≍⟦c.l⟧ 1 ∧
    un (uclm (ud A.east p.z binding) p.v) ≼⟦c.l⟧ 1

lemma pass_test (ha : Route T c p q A) (hb : Route T c q r B)
    (j : Link c p q A B C) (h : Test c q B) : Test c p C := by
  have e : dir 0 0 0 = 0 := by vgrade [] unfolding [dir]
  have d := j (t := 0) (w := 0) (b := 1) (v := 0)
    (by vgrade []) (by vgrade []) (by vgrade []) (by vgrade [e] unfolding [ud])
  rw [e, show dir 0 0 1 = binding by vgrade [] unfolding [dir, binding]] at d
  constructor
  · vgrade [flat d.center, h.1]
  · have hh := flat (d.tangent ha hb (by vgrade [] unfolding [binding]))
    vgrade [hh, h.2, show ud A.east p.z 0 = 0 by vgrade [] unfolding [ud]]

lemma detector (hT : T.Good) (hd : T.Detect)
    (hl : L ≍⟦c.l⟧ high) (q : Post) (hq : q.x = 0) :
    ∃ p A, un p.x ≤ std T.r ∧ Route T c p q A ∧ Amp c p q A L 0 0 0 ∧ Test c p A := by
  obtain ⟨x, _, A, _, pr⟩ := Leg.probe c.small_bot hT hd
  have ha := pr.forward
  have hz : (atZero (1 : K) (std x)).snd.fst.snd = 0 := by
    simp only [atZero, fst_pair, snd_pair]
  have dee := ha.valid.det_east c.small_bot hz
  have dnn := ha.valid.det_north c.small_bot hz
  let p : Post := {
    x := std x
    E := uadj (A.east (atZero 1 (std x))) * q.E
    N := uadj (A.north (atZero 1 (std x))) * q.N
    dx := by vgrade []
    eDet := by rw [udet_mul, udet_adj, dee, q.eDet, one_mul]
    nDet := by rw [udet_mul, udet_adj, dnn, q.nDet, one_mul]
    dE := by vgrade [ha.valid.east_good.val, q.dE] unfolding [uadj]
    dN := by vgrade [ha.valid.north_good.val, q.dN] unfolding [uadj]
  }
  have ea : A.east p.z * p.E = q.E :=
    by dsimp only [Post.z, p]; rw [← mul_assoc, umul_adj_cancel dee, one_mul]
  have na : A.north p.z * p.N = q.N :=
    by dsimp only [Post.z, p]; rw [← mul_assoc, umul_adj_cancel dnn, one_mul]
  have pt : A.center p.z = q.x := ha.center.trans hq.symm
  have hval : A.Valid c.l p.z := ha.valid.gauge bl
  refine ⟨p, A, ha.inside.le, ⟨ha.valid.gauge bp, fun hy => ha.wet (hy.mono bp),
    fun hy => (ha.cost (hy.mono bp)).mono bot_le,
    by rw [pt]; exact .nrefl, by rw [ea]; exact .nrefl, by rw [na]; exact .nrefl⟩,
    quiet hl hval, ha.odd.mono bl, ?_⟩
  have hb : un binding ≼⟦c.l⟧ 1 := by vgrade [] unfolding [binding]
  vgrade [hval.east_good.vbound hb, (vbd p).mono bl]

/-! ## Reading the signals -/

lemma source (x v : Pair) (hv : v ≠ 0) :
    ∃ p : Post, p.x = std x ∧ p.N = 1 ∧ p.v = std v := by
  obtain ⟨z, hz⟩ : ∃ z, area v z ≠ 0 := by
    by_contra! h
    exact hv (area_ext fun z => by rw [h, map_zero]; rfl)
  let E := cols (v, (area v z)⁻¹ • z)
  have hd : E.det = 1 := (det_cols _).trans
    ((map_smul (area v) _ _).trans (inv_mul_cancel₀ hz))
  exact ⟨⟨std x, std E, 1, by vgrade [], by transfer; exact hd, udet_one, by vgrade [],
    by vgrade []⟩, rfl, rfl, congrArg std (cols_e₁ _)⟩

lemma target (F : End) (hF : F.det = 1) :
    ∃ q : Post, q.x = 0 ∧ q.N = std F ∧ q.v = -std e₁ ∧
      q.w.fst = -1 ∧ q.w.snd = -1 := by
  let E := cols (-e₁, (-1, -1))
  have hd : E.det = 1 := (det_cols _).trans (by norm_num [area_apply, e₁])
  let q : Post := ⟨0, std E, std F, by vgrade [], by transfer; exact hd,
    by transfer; exact hF, by vgrade [], by vgrade []⟩
  have hw : q.w = std (-1, -1) := congrArg std (cols_e₂ _)
  refine ⟨q, rfl, rfl, congrArg std (cols_e₁ _), ?_⟩
  rw [hw]
  exact ⟨rfl, rfl⟩

lemma standard {t : ℝ} (c : Clock) (h : t ≠ 0) : std t ≍⟦c.l⟧ 1 := by
  have : std t ≠ 0 := std_injective.ne h
  trop [this]

lemma finish (h : Route T c p q A) (s : Amp c p q A L a b G) (t : Test c p A)
    (hl : L ≍⟦c.l⟧ high) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : p.N = 1) (hx : q.x = 0) (hv : q.v = -std e₁)
    (hw₁ : q.w.fst = -1) (hw₂ : q.w.snd = -1)
    (hsig : (uclm (q.N * std G * uadj q.N) (std e₁)).fst ≍⟦c.l⟧ 1) :
    Boost T c p.z p.v A L := by
  refine ⟨h.valid, h.wet, h.trans, ?_, (hl.mono c.lp).trans (c.sl_unit _), ?_, ?_,
    h.bounded_east, h.bounded_north, ?_, t.1, ?_, ?_, ?_, ?_⟩
  · vgrade c.sl_small [hl]
  · vgrade [h.point, hx]
  · vgrade [h.v, hv]
  · vgrade c.sl_small [hl, s.pos, standard c ha, hw₁]
  · vgrade c.sl_small [hl, s.slope, standard c hb, hw₂]
  · vgrade [t.2]
  · intro w h
    vgrade c.sl_small [hl, s.curve w h]
  · have dn := s.normal
    have n := flat h.north
    rw [hn, mul_one] at dn n
    have dq := q.dN.mono bl
    have adj : uadj (A.north p.z) ≈⟦c.l⟧ uadj q.N := by vgrade [n] unfolding [uadj]
    have da : un (uadj q.N) ≼⟦c.l⟧ 1 := by vgrade [dq] unfolding [uadj]
    rw [umul_apply, umul_apply] at hsig
    vgrade c.sl_small [hl, dn, adj, dq, da, hsig]

/-- From a resonance stage to the full entrance leg.
Itinerary: steering, resonance, steering, binding detector. -/
theorem amplify (hT : T.Good) (hs : Frame.CanSteer T) (hd : T.Detect)
    (hr : Resonance T c) (x v : Pair) (hx : ‖x‖ < T.r) (hv : v ≠ 0) :
    ∃ A L, Boost T c (atZero 1 (std x)) (std v) A L := by
  obtain ⟨p, hpx, hpn, hpv⟩ := source x v hv
  have hin : un p.x ≤ std T.r := by rw [hpx]; transfer; exact hx.le
  obtain ⟨_, _, _, L, _, _, _, hr, sr, hin', hout, hl, ha, hb, F, hF, hsig⟩ := hr
  obtain ⟨q, hqx, hqn, hqv, hw₁, hw₂⟩ := target F hF
  obtain ⟨_, _, hz, h₃, s₃, test⟩ := detector hT hd hl q hqx
  obtain ⟨_, h₁, s₁⟩ := sail hs hl hin hin'
  obtain ⟨_, h₂, s₂⟩ := sail hs hl hout hz
  obtain ⟨_, l, j⟩ := h₁.join hT hr
  obtain ⟨_, m, k⟩ := l.join hT h₂
  obtain ⟨A, last, j'⟩ := m.join hT h₃
  have a₁ := signature_add h₁ hr j hl s₁ sr
  have a₂ := signature_add l h₂ k hl a₁ s₂
  have a₃ := signature_add m h₃ j' hl a₂ s₃
  simp only [zero_add, add_zero] at a₃
  rw [← hpx, ← hpv]
  refine ⟨A, L, finish last a₃ (pass_test m h₃ j' test) hl ha hb hpn hqx hqv hw₁ hw₂ ?_⟩
  rw [hqn]
  exact standard c hsig

omit [World] in
public theorem spec : Spec := by
  intro _ T hT hs hd h c
  exact amplify hT hs hd (Drum.resonate hT h c)

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance
