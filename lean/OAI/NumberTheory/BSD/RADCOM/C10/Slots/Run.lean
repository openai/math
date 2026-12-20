module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Seq
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr

/-!
# Arithmetic runs

Helper descriptions of flattened bundles before specialization to
shot geometry. Use NW then ℕ. `x` is a clear-board presentation and `e`
its outer link. `A` is the varying sequence of bundles at the flat level
and `g` a generic comparison arrow (an embedding in our use) to the
board.

* `Run`: the `A` have a specified bundle limit via flat generic
  identification (`g` limiting to the identity through a diagram).
* `Dive`: enhanced situation giving a pack through BM
  flattening; now generic identification already at inner stage.

These are tensorial descriptions. Packed conclusion for `Dive` will
be used on H runs only, separately from `Run`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Exposure
open Sheet Diag Filter Topology

variable [UPTheory] {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {U : Ultrafilter ℕ} {J : Joint U W V} {L : Joint NW.ul V D}
    {K : Joint (NW.total U) W D}
    {ν : Coh.Limit.Flatten Prod.mk (fun _ => W) (fun _ => J) L K}
    {δ : J.Const} {o : Outer δ.toStrong L}

/-- Inner generic link: constant. -/
abbrev still (δ : J.Const) (x : W.N.Ob) := δ.link (W.νη.ob x)

/-- A pack over the clear board. -/
structure Along (o : Outer δ.toStrong L) (e : o.g.Link) (x : NW → W.N.Ob)
    (R : Pack δ.toStrong L) : Prop where
  link : o.link R = e
  board : R.n =ᶠ[NW.ul] (fun i => (x i).widen)

variable (ν o)

/-- Flat limit with generic identification. -/
structure Trace (e : o.g.Link) (x : NW → W.N.Ob)
    (g : NW × ℕ → W.G.Arr) (A : NW × ℕ → W.C.Ob) (B : D.C.Ob) where
  R : Pack δ.toStrong L
  along : Along o e x R
  n : K.g.UPLink
  glue : ν.Glue (fun i => still δ (x i)) R.g n
  c : K.BLink
  src : c.src = A
  tgt : c.tgt = B
  arr : c.g.Arr n g e.tgt.id

def Run (e : o.g.Link) (x : NW → W.N.Ob)
    (g : NW × ℕ → W.G.Arr) (A : NW × ℕ → W.C.Ob) (B : D.C.Ob) : Prop :=
  Nonempty (Trace ν o e x g A B)

/-- Pack with BM realization and early generic identification. -/
def Dive (e : o.g.Link) (x : NW → W.N.Ob)
    (g : NW × ℕ → W.G.Arr) (A : NW × ℕ → W.C.Ob)
    (P : Pack δ.toStrong L) : Prop :=
  Along o e x P ∧
    ∃ (l : NW → J.g.UPLink) (c : K.BLink), ν.BMGlue l P.b c ∧ c.src = A ∧
      ∀ᶠ i in (NW.ul : Filter _),
        (l i).Arr (still δ (x i)) (fun j => g (i,j)) (still δ (x i)).tgt.id

variable {ν o}
variable {e e' : o.g.Link} {x x' : NW → W.N.Ob} {R R' : Pack δ.toStrong L}
    {g g' : NW × ℕ → W.G.Arr} {A A' : NW × ℕ → W.C.Ob} {B B' : D.C.Ob}

theorem still_mul (x y : W.N.Ob) :
    still δ (x*y) = still δ x * still δ y := by
  rw [still, W.νη.ob_mul (W.νη.dom_all x) (W.νη.dom_all y), δ.link_mul]

theorem Along.mul (h : Along o e x R) (k : Along o e' x' R') :
    Along o (e*e') (x*x') (R*R') where
  link := by rw [o.link_mul, h.link, k.link]
  board := (h.board.and k.board).mono fun i t => congrArg₂ (· * ·) t.1 t.2

theorem Run.mul (h : Run ν o e x g A B) (k : Run ν o e' x' g' A' B') :
    Run ν o (e*e') (x*x') (g*g') (A*A') (B*B') := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := k
  refine ⟨⟨_, a.along.mul b.along, a.n*b.n,
    ν.glue_congr (ν.glue_mul a.glue b.glue)
      (.of_forall fun i => (still_mul _ _).symm),
    a.c*b.c, congrArg₂ (· * ·) a.src b.src, congrArg₂ (· * ·) a.tgt b.tgt, ?_⟩⟩
  rw [Map.Link.tgt_mul, Ob.id_mul]
  exact a.arr.mul b.arr

theorem Dive.mul (h : Dive ν o e x g A R) (k : Dive ν o e' x' g' A' R') :
    Dive ν o (e*e') (x*x') (g*g') (A*A') (R*R') := by
  obtain ⟨h, l, c, bc, rfl, al⟩ := h
  obtain ⟨k, m, d, bd, rfl, am⟩ := k
  refine ⟨h.mul k, l*m, c*d, ν.bm_mul bc bd, rfl, ?_⟩
  filter_upwards [al, am] with i hi ki
  rw [Pi.mul_apply, Pi.mul_apply, still_mul, Map.UPLink.tgt_mul, Ob.id_mul]
  exact hi.mul ki

theorem Along.tgt (h : Along o e x R) : R.g.tgt = e.tgt := by
  rw [← h.link, o.tgt_link]
  exact R.b.eta_tgt.symm

theorem Along.rep (h : Along o e x R) :
    UP.Fits NW.ul x ∧ UP.ob NW.ul x = e.src := by
  rw [← h.link]
  exact (o.src_link R x).mp h.board

theorem Run.rep (h : Run ν o e x g A B) :
    UP.Fits NW.ul x ∧ UP.ob NW.ul x = e.src :=
  let ⟨a⟩ := h
  a.along.rep

theorem Run.bundle (h : Run ν o e x g A B) :
    D.Bundle B ∧ D.η.ob B = e.tgt := by
  obtain ⟨a⟩ := h
  rw [← a.tgt, a.c.eta_tgt, ← a.arr.on.src]
  exact ⟨a.c.bundle_tgt, by simp⟩

variable (ν)

omit [D.Here] in
theorem outer_still (δ : J.Const) (x : NW → W.N.Ob) (m : L.g.UPLink)
    (hm : ∀ᶠ i in (NW.ul : Filter _), (still δ (x i)).tgt = m.src i) :
    ∃ n, ν.Glue (fun i => still δ (x i)) m n :=
  let ⟨_,t,_⟩ := ν.exists_flat_of _ m hm (A := fun ij => W.νη.ob (x ij.1))
    (.of_forall fun _ => .of_forall fun _ => rfl)
  ⟨_,t⟩

theorem Along.flat (h : Along o e x R) (hn : R.NL) :
    ∀ᶠ i in (NW.ul : Filter _), J.Pass (fun _ => (x i).widen) (still δ (x i)) (R.src i) := by
  filter_upwards [h.board, hn.eq] with i hi hi'
  rw [hi', hi]
  exact (δ.blink (W.bundle_widen _)).pass

theorem Along.mid (h : Along o e x R) (hn : R.NL) :
    ∀ᶠ i in (NW.ul : Filter _), (still δ (x i)).tgt = R.g.src i := by
  filter_upwards [h.flat hn, R.b.eta_src] with i hi hi'
  exact (Coh.Ultra.BLink.eta_tgt (L := J.toUltra) ⟨_,_,_,hi⟩).symm.trans hi'

theorem Along.dive (h : Along o e x R) (hn : R.NL) :
    Dive ν o e x (fun ij => (W.νη.ob (x ij.1)).id) (fun ij => (x ij.1).widen) R := by
  obtain ⟨n,t⟩ := outer_still ν δ x _ (h.mid hn)
  let c : K.BLink := ⟨_,_,_,(ν.glue_pass t (A := fun ij => (x ij.1).widen) (h.flat hn)).mpr R.b.pass⟩
  exact ⟨h, fun i => still δ (x i), c, ν.bm_of_ui (c := c) t (h.flat hn),
    rfl, .of_forall fun _ => .id _⟩

variable {ν}

theorem Dive.run (h : Dive ν o e x g A R) :
    Run ν o e x g A R.tgt := by
  obtain ⟨ha,l,c,t,rfl,arr⟩ := h
  have hm : ∀ᶠ i in (NW.ul : Filter _), (still δ (x i)).tgt = R.g.src i := by
    filter_upwards [arr, ν.glue_mid (ν.bm_glue t)] with i hi hi'
    simpa using hi.on.src.trans hi'
  obtain ⟨n,tn⟩ := outer_still ν δ x _ hm
  refine ⟨⟨R, ha, n, tn, c, rfl, ν.bm_tgt t,
    (ν.glue_arr (ν.bm_glue t) tn arr).mpr ?_⟩⟩
  rw [← ha.tgt]
  exact .id_of _ (hm.mono fun _ hi => hi.symm)

theorem realize_along (h : UP.Fits NW.ul x) (he : UP.ob NW.ul x = e.src) :
    Along o e x (o.realize e) :=
  ⟨o.link_realize _, (o.src_link ..).mpr ⟨h, by rw [he, o.link_realize]⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Exposure
