module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern.Ignite

/-!
# Unwinding a joint presentation

Testing a seed brings two Tate movements together near the input.
Given local transfer after this pair, the output has a presentation
involving just the *other* residue (catalytic). The local transfer
involves movement but *no* residue; it is called `Pulls` here.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {E : Point} {I : Batch}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {U P X : Hull E I G} {D ι : Type}
variable {x x' y z : ℕ} {K L : Set (HD I G)} {d d' e fee : HD I G}
variable {S : Finset (Place ℚ)}

variable [Fintype ι] {l : Lantern U P X D ι} {m : l.Bill fee}
variable {w : Wind ι} {wt : Wind Unit}
variable {s : Fuse I G x y z} {t : Fuse I G x' y z}

variable {a : Trip I G x z}

/-- Program for the two Tate movements (on a sufficiently deep
restriction for them both to be defined), post-composed with singleton
projection. -/
def gust (o : U.F.Op P.F ∅ 0) (g : Roll P.F MonoT)
    (c : Trip I G z x) (a : Trip I G x z) (L) :=
  wire o L 0 ≫ₛ (c.atom g L 0 ≫ₛ a.atom g L 0) ≫ₛ P.clip L 0

/-- Successful transfer after the pair of movements, for given cut
and target width. -/
def Pulls (l : Lantern U P X D ι) (c : Trip I G z x)
    (a : Trip I G x z) (L : Set (HD I G)) (e : HD I G) : Prop :=
  ∀ p : P.co L e 0, ∀ x : X.co L e 0,
    Twins (gust l.dock.p l.gP.t c a L) (gust l.dock.x l.gX.t c a L) p x →
      l.dock.Pair p x

private def gustDrop (o : U.F.Op P.F ∅ 0) (g : Roll P.F MonoT)
    (s : Fuse I G x y z) (a : Trip I G x z) (L) :=
  gust o g s.g a (s.both L) ≫ₛ drop P.F (s.b.add L) (s.both L) s.g.flag 0

variable [Fintype D] [DecidableEq D] [DecidableEq ι]

private theorem arm_test (o : U.F.Op P.F ∅ 0)
    {g : Gambit P.F (D × ι)} (r : g.Right S P.spin w wt)
    (cb : s.b.Ok (Envoy S)) (ok : a.Ok (Envoy S))
    (ne : s.b.pair ≠ a.pair)
    (c : s.Good P.F K) (c' : s.Good P.F L)
    (k : K ⊆ L) (me : a.Board P.F L) :
    (arm o g s K ≫ₛ
      (cut P.F k d2 ≫ₛ a.atom g.t L d2).pow _) ≫ₛ
      (P.clip L d2).pow _ =
    (cut U.F (s.both_mono k) 0).pow ι ≫ₛ
    (gustDrop o g.t s a L).pow ι ≫ₛ s.b.pop g.r L d1 := by
  have cut_sq := pow_pair (wire_cut o (s.both_mono k) 0) ι
  rw [arm, Path.seq_assoc ((wire ..).pow _), s.chain_test r.pass ne cb ok c c' k me,
    postSeq₂_eq _ cut_sq]
  simp only [gustDrop, gust, Hull.clip, Path.seq_assoc, seq_pow]
  have pop := (r.calm_bead.calm_r.silent cb).pop c'.b d1
  have sq := pow_pair (wire_drop P.bead c'.g c'.g 0).symm ι
  rw [pop, postSeq₂_eq _ sq]

/-- A singleton pair in the image of a catalytic residue applied to
dock-paired inputs. -/
structure Kindled (l : Lantern U P X D ι) (b : Trip I G x y) (e : HD I G)
    (v : l.V L d d2) : Prop where
  lock : Locks (l.clip L d2) v
  pair : ∃ vp : ι → P.co (b.add L) e d1, ∃ vx : ι → X.co (b.add L) e d1,
    (∀ i, l.dock.Pair (vp i) (vx i)) ∧ Lands (b.pop l.gP.r L d1) vp v.1 ∧
    Lands (b.pop l.gX.r L d1) vx v.2

omit [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι] in
private theorem pullDrop (c : l.Fit S s L)
    (pull : l.Pulls s.g a (s.both L) (e+s.g.flag))
    {vp : P.co (s.b.add L) e d1} {vx : X.co (s.b.add L) e d1}
    (h : Twins (gustDrop l.dock.p l.gP.t s a L) (gustDrop l.dock.x l.gX.t s a L) vp vx) :
    l.dock.Pair vp vx := by
  unfold gustDrop at h
  obtain ⟨p, x, hp, u, v⟩ := h.split (b := e+s.g.flag) (by simp) (by simp)
  have pair := pull p x hp
  rw [u.uniq ((drop_exact c.p.g rfl 0).lands _),
    v.uniq ((drop_exact c.x.g rfl 0).lands _)]
  exact pair.delta (c.u.g.add _) (c.p.g.add _) (c.x.g.add _) rfl

private theorem unwind (r : l.Ready S w wt) (c : l.Fit S s K)
    (ok : a.Ok (Envoy S)) (ne : s.b.pair ≠ a.pair)
    (c' : l.Fit S s (a.add K))
    (price : e + (s.b.fee - s.b.flag) = d')
    (pull : l.Pulls s.g a (s.both (a.add K)) (e+s.g.flag))
    {v : l.V K d d2} (joint : l.Joint s v)
    {u : l.V (a.add K) d' d2} (post : Lands (l.test a K d2) v u)
    (lock : Locks (l.clip (a.add K) d2) u) :
    l.Kindled s.b e u := by
  have append := (Twins.seq joint post.fst post.snd).seq (Lands.fst lock) (Lands.snd lock)
  rw [arm_test l.dock.p r.p c.b ok ne c.p c'.p (a.sub K) (a.added _ _),
      arm_test l.dock.x r.x c.b ok ne c.x c'.x (a.sub K) (a.added _ _)] at append
  obtain ⟨vp, vx, twins, op, ox⟩ := append.remove.split (b := e)
    (by rw [Trip.pop_fee, price]) (by rw [Trip.pop_fee, price])
  exact ⟨lock, vp, vx, fun i => pullDrop c' pull (twins.coeff i), op, ox⟩

abbrev assay (l : Lantern U P X D ι) (a : Trip I G x z) (K) :=
  l.swing K ≫ₛ l.test a K d2

omit [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι] in
@[simp] theorem assay_fee : (l.assay a K).fee = l.jump.price + a.fee := by simp [assay]

theorem Seed.kindle (r : l.Ready S w wt) (c : l.Fit S s K) (b : l.Here K)
    (ok : a.Ok (Envoy S)) (ne : s.b.pair ≠ a.pair)
    (c' : l.Fit S s (a.add K))
    (price : e + (s.b.fee - s.b.flag) = d')
    (pull : l.Pulls s.g a (s.both (a.add K)) (e+s.g.flag))
    {v : l.V K d d1} (seed : l.Seed s v)
    {u : l.V (a.add K) d' d2} (post : Lands (l.assay a K) v u) :
    l.Kindled s.b e u := by
  obtain ⟨y, jump, h⟩ := seed.jump
  have test := post.of_seq_eq jump (by simp)
  have lock := (seed.lock.forward jump rfl b.swing_clip).forward test rfl
    (r.test_clip ok K d2)
  exact unwind r c ok ne c' price pull h test lock

omit [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι] in
theorem Bill.OK.assay_bill (ok : m.OK S) (b : l.Here K) (ha : a.Ok (Envoy S)) :
    l.assay a K ≫ₛ l.bill m (a.add K) d2 =
    l.bill m K d1 ≫ₛ l.assay a K :=
  square_join (ok.test_bill ha K d2) (b.swing_bill m)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern
