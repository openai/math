module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Shot
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Return
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Table
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomAPI

/-!
# Reading a shot

Add an exterior pack, obtaining an exposure data set for a run.
Then actual pressure limits to pressure on the shot's bundle
(tensor exterior); in H cases use dive prices.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Exposure
open Sheet Diag Filter Topology

variable [UPTheory] {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {U : Ultrafilter ℕ} {J : Joint U W V} {L : Joint NW.ul V D}
    {K : Joint (NW.total U) W D}
    {ν : Coh.Limit.Flatten Prod.mk (fun _ => W) (fun _ => J) L K}
    {δ : J.Const} {o : Outer δ.toStrong L}
variable {G : QGroup} {a : ℕ} {r : Room W G a} {d : Desk} {q : d.I → Cfg G NW}
variable {e : o.g.Link} {x : NW → W.N.Ob} {P : Pack δ.toStrong L}
    {g : NW × ℕ → W.G.Arr} {A : NW × ℕ → W.C.Ob} {B : D.C.Ob}
    {f : r.limit.N.Arr} {j : NW → W.N.Arr} {X : r.limit.N.Ob}


abbrev plug (j : NW → W.N.Arr) (y : NW → W.N.Ob) (i : NW) :=
  j i * (y i).id

abbrev place (j : NW → W.N.Arr) (y : NW → W.N.Ob) (g : NW × ℕ → W.G.Arr)
    (ij : NW × ℕ) :=
  W.νη.arr (plug j y ij.1) ⊚ g ij

/-- Exposed geometry for a run after tensoring by exterior. -/
structure Scene (r : Room W G a) (d : Desk) (q : d.I → Cfg G NW)
    (f : r.limit.N.Arr) (X Y : r.limit.N.Ob)
    (x y : NW → W.N.Ob) (j : NW → W.N.Arr)
    (g : NW × ℕ → W.G.Arr) (A : NW × ℕ → W.C.Ob) : Prop where
  mount : Mount r d X f x j
  rep : UP.RepOb y Y
  inboard (ij) : Exposed (r.zShift d q ij) (A ij) (x ij.1 * y ij.1) (g ij)
  range (ij) : (place j y g ij).im = r.zCut d q ij * (W.νη.ob (y ij.1)).full

variable {l : o.g.Link} {Y : r.limit.N.Ob} {y : NW → W.N.Ob}

private theorem Shot.scene (h : Shot ν o r d q e f B P) (hy : UP.RepOb y l.src) :
    ∃ x j g A, Scene r d q f e.src l.src x y j g A ∧
      Run ν o (e*l) (x*y) g A (B * (o.realize l).tgt) ∧
      ((∀ i, (q i).IsH) → Dive ν o (e*l) (x*y) g A (P * o.realize l)) := by
  obtain ⟨x,j,g,A,m,b,rn,H⟩ := h
  have k := (realize_along (e := l) hy.fits hy.eq).dive ν (o.nl_realize _)
  refine ⟨x,j,_,_,⟨m,hy,?_,?_⟩,rn.mul k.run, fun hh => (H hh).2.mul k⟩
  · intro ij
    simpa only [Pi.mul_apply,add_zero] using (b.exposed ij).mul (Exposed.id (y ij.1))
  · intro ij
    rw [place, plug, Pi.mul_apply, range_mul, b.range, W.νη.arr_idT, Arr.comp_id, Ob.im_id]
    · simp
    · rw [(m.table _).on.src]; exact (b.exposed _).on.tgt
    · simp

namespace Scene

variable (s : Scene r d q f X Y x y j g A)
include s

theorem on (i) : plug j y i :ₒ x i * y i ⟶ d.board (r.kit i) * y i :=
  (s.mount.table i).on.mul (by wt)

theorem exposed (ij) : Exposed (r.zShift d q ij) (A ij)
    (d.board (r.kit ij.1) * y ij.1) (place j y g ij) :=
  (s.inboard _).enlarge (s.on _) ((s.mount.table _).mono.mul (by wt))

theorem cost_eq (ij) :
    cost (r.zShift d q ij) (d.board (r.kit ij.1) * y ij.1) (place j y g ij).im =
      r.zDeg d q ij (y ij.1) := by
  rw [s.range]; rfl

theorem pull {ij} {u} (hu : u ≤ (d.board (r.kit ij.1) * y ij.1).full) :
    (place j y g ij).comap (W.νη.cut u) =
      (g ij).comap (W.νη.cut ((plug j y ij.1).comap u)) := by
  rw [place, Arr.comap_comp, W.νη.cut_comapT]
  · rwa [(s.on _).tgt]
  · rw [(s.inboard _).on.tgt, Map.src_arr, (s.on _).src]

theorem rep_pull [r.Good] {u T} (hu : r.RepCut d y u T) :
    UP.cut NW.ul (fun i => (plug j y i).comap (u i)) = (f * Y.id).comap T :=
  ((s.mount.repArr.mul s.rep.id).comap
    ⟨((r.rep_desk _).fits.mul s.rep.fits).full.mono hu.le, hu.eq⟩).eq

theorem pull_le (i) (u) : (plug j y i).comap u ≤ (x i * y i).full := by
  have := s.on i
  wt

end Scene

variable [r.Good]

def readout (e l : o.g.Link) (f : r.limit.N.Arr) (T : r.limit.N.Cut) :=
  (e*l).cut ((f * l.src.id).comap T)

theorem Shot.limit (h : Shot ν o r d q e f B P) (hy : UP.RepOb y l.src)
    {ι : Type} [Fintype ι] (w : ι → ℝ) {us : ι → NW → W.N.Cut} {T : ι → r.limit.N.Cut}
    (hu : ∀ k, r.RepCut d y (us k) (T k)) (t : ℝ) :
    Tendsto (fun ij => (r.zDeg d q ij (y ij.1)).P (Room.realPens w us ij.1) t) (NW.total U)
      (𝓝 ((D.D (B * (o.realize l).tgt)).P ⟨w, fun k => readout e l f (T k)⟩ t)) := by
  obtain ⟨x,j,g,A,s,rn,-⟩ := h.scene hy
  unfold readout
  simp_rw [← fun k => s.rep_pull (hu k)]
  refine (rn.pressure w (fun k => .of_forall fun i => s.pull_le i (us k i)) t).congr' ?_
  apply fubiniOn.eventually.mpr
  filter_upwards [eventually_all.mpr (fun k => (hu k).le)] with i hi
  refine .of_forall fun j => ?_
  rw [← s.cost_eq, ← (s.exposed _).pressure]
  refine congrArg (fun p => (W.D (A (i,j))).P p t) (Pens.ext ?_ ?_)
  · rfl
  · exact funext fun k => (s.pull (ij := (i,j)) (hi k)).symm

theorem Shot.lift (h : Shot ν o r d q e f B P) (hy : UP.RepOb y l.src)
    (hh : ∀ i, (q i).IsH)
    {u T} (hu : r.RepCut d y u T) {v : NW × ℕ → W.G.Cut}
    (close : ∀ᶠ i in (NW.ul : Filter _),
      Tendsto (fun j => dist (v (i,j)) (W.νη.cut (u i))) U (𝓝 0))
    (hv : ∀ᶠ ij in (NW.total U : Filter _), (r.zDeg d q ij (y ij.1)).Reg (v ij))
    {s : ℝ} (hd : ∀ a < s, ∀ᶠ ij in (NW.total U : Filter _),
      a < (r.zDeg d q ij (y ij.1)).deg (v ij)) :
    (P * o.realize l).Price (readout e l f T) s := by
  obtain ⟨x,j,g,A,S,-,h'⟩ := h.scene hy
  rw [readout, ← S.rep_pull hu]
  simp_rw [← S.cost_eq] at hv hd
  refine (h' hh).price (.of_forall fun i => S.pull_le i (u i))
    (v := fun ij => (place j y g ij).comap (v ij)) ?_
    (hv.mono fun _ => (S.exposed _).comap) ?_
  · filter_upwards [close, hu.le] with i ci hi
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => by
      rw [← S.pull (ij := (i,j)) hi]; exact Arr.dist_comap_le ..) ci
  · intro a ha
    filter_upwards [hv, hd a ha] with ij vv dd
    rwa [(S.exposed _).deg_comap vv]

end OAI.NumberTheory.BSD.RADCOM.C10.Exposure
