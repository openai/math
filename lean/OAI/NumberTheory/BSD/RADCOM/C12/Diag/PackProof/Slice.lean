module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-!
# Slicing

A sliced pack is unique up to `Same`. This avoids compatibility
requirements on the concrete recovery representatives for the two
boundary cuts.
-/

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
variable {R S : Pack F L}
variable [ChartTheory] [Pack.Laws F L] [Graph.Laws F L] [Tight.Laws F L]
variable [Same.Laws F L] [Sat.Laws F L]
variable {s t : D.G.Slice} {x : D.G.Cut}

private theorem obj (hs : P.Sliced s Q) : s.obj = Q.base :=
  hs.sliced.obj

private theorem pull_iff (hs : P.Sliced s Q) (hx : x ≤ s.obj.full) :
    P.Wit (s.pull x) ↔ Q.Wit x := by
  obtain ⟨M,i,p⟩ := hs.tight
  rw [Slice.pull,i.wit_map_iff hs.valid.mono (by rw [← p.on.src]; exact s.p.comap_le_full x)]
  exact p.wit_comap_iff hs.valid.epi (obj hs ▸ hx)

private theorem pull (hs : P.Sliced s Q) (w : Q.Wit x) : P.Wit (s.pull x) :=
  (pull_iff hs (by rw [obj hs]; exact w.le)).mpr w

private theorem ok (hs : P.Sliced s Q) : P.SliceOK s :=
  let ⟨_,i,_⟩ := hs.tight
  ⟨hs.valid,hs.sliced.host,pull hs Q.wit_bot,i.im⟩

private theorem over {f g} (hs : P.Sliced s Q) (ht : R.Sliced t S)
    (o : s.Over t f g) (hf : P.Graph R f) :
    Q.Graph S g := by
  obtain ⟨M,i,p⟩ := hs.tight
  obtain ⟨N,j,q⟩ := ht.tight
  obtain ⟨a,ha,ei,ep⟩ := o.sq
  apply p.cancel_epi hs.valid.epi (by rw [← obj hs, ← obj ht]; exact o.obj)
  rw [ep]
  apply q.graph.comp
  apply j.cancel_mono ht.valid.mono (by
    rw [← i.on.src,← j.on.src,hs.valid.i.src,ht.valid.i.src]
    exact ha)
  rw [← ei]
  exact hf.comp i.graph

private theorem same (hs : P.Sliced s Q) (ht : P.Sliced t R) (e : s.Same t) :
    Q.Same R := by
  apply Same.of_graph
  · rw [← obj hs]
    exact over hs ht e.over (by rw [(ok hs).host]; exact .id _)
  · rw [← obj hs,e.obj]
    exact over ht hs e.symm.over (by rw [(ok ht).host]; exact .id _)

private theorem congr_sliced (hs : P.Sliced s Q) (e : P.Same R) (e' : Q.Same S) :
    R.Sliced s S :=
  let ⟨M,i,p⟩ := hs.tight
  ⟨hs.valid, M, (Same.refl M).tight_congr e i, (Same.refl M).tight_congr e' p⟩

private theorem exists_tight (h : P.SliceOK s) :
    ∃ Q M : Pack F L, M.Tight P s.i ∧ M.Tight Q s.p ∧ (P.NL → Q.NL ∧ M.NL) := by
  obtain ⟨M,i,m⟩ := h.hi.domain (h.valid.i.tgt.trans h.host) h.valid.mono
  have e : s.p.src = M.base :=
    h.valid.p.src.trans (h.valid.i.src.symm.trans i.on.src)
  have k : M.Wit s.p.ker :=
    (i.wit_map_iff h.valid.mono (by rw [← e]; exact s.p.ker_le_full)).mp h.lo
  obtain ⟨Q,p,q⟩ := k.range e h.valid.epi
  exact ⟨Q,M,i,p,fun n => ⟨q (m n),m n⟩⟩

private theorem spec (h : P.SliceOK s) :
    P.Sliced s (P.slice s) ∧ (P.NL → (P.slice s).NL) :=
  let ⟨Q,M,i,p,n⟩ := exists_tight h
  Classical.epsilon_spec (p := fun Q => P.Sliced s Q ∧ (P.NL → Q.NL))
    ⟨Q,⟨h.valid,M,i,p⟩, fun a => (n a).1⟩

private theorem whole (P : Pack F L) : P.Sliced P.base.whole P :=
  ⟨P.base.valid_whole,P,.id P,.id P⟩

public theorem lawsSliced : Sliced.Laws F L where
  host hs := hs.sliced.host
  obj := obj
  ok := ok
  tgt {P Q s} hs := by
    apply D.chart_isom_eq
    rw [← show s.obj = D.η.ob Q.tgt from obj hs]
    exact hs.sliced.unique D.chart_law (D.chart_full.slice D.chart_law (ok hs).ok)
  price_pull_iff {P Q s x t} hs hx := by
    obtain ⟨M,i,p⟩ := hs.tight
    have e : D.deg P.tgt s.lo = D.deg M.tgt s.p.ker :=
      i.tight.deg_map_mono D.chart_law hs.valid.mono p.ker.reg
    rw [Slice.pull,i.price_map_iff hs.valid.mono (by rw [← p.on.src]; exact s.p.comap_le_full x), e]
    exact p.price_comap_iff hs.valid.epi (obj hs ▸ hx)
  pull := pull
  pull_iff := pull_iff
  push hs a b w := (pull_iff hs (hs.valid.push_le _)).mp (by rwa [hs.valid.pull_push a b])
  whole := whole
  one := by
    have h := whole (1 : Pack F L)
    rwa [base_one,Slice.whole_one] at h
  plus hs ht :=
    let ⟨_,i,p⟩ := hs.tight
    let ⟨_,j,q⟩ := ht.tight
    ⟨hs.valid.plus ht.valid,_,i.plus j,p.plus q⟩
  mul hs ht :=
    let ⟨_,i,p⟩ := hs.tight
    let ⟨_,j,q⟩ := ht.tight
    ⟨hs.valid.mul ht.valid,_,i.mul j,p.mul q⟩
  shift hs u :=
    let ⟨_,i,p⟩ := hs.tight
    ⟨hs.valid,_,i.shift u,p.shift u⟩
  over := over
  unique hs ht := same hs ht hs.valid.same
  congr := congr_sliced
  same {P Q s t} hs e := by
    have o := ok hs
    have ot : P.SliceOK t := ⟨e.tgt,e.host.symm.trans o.host,e.lo ▸ o.lo,e.hi ▸ o.hi⟩
    have ht := (spec ot).1
    exact congr_sliced ht (.refl _) (same ht hs e.symm)

variable [Sliced.Laws F L]

public theorem lawsSliceOK : SliceOK.Laws F L where
  sliced h := (spec h).1
  tgt h := (spec h).1.tgt
  nl h := (spec h).2
  exists_tight {P s} h :=
    let ⟨Q,M,i,p,n⟩ := exists_tight h
    let hs : P.Sliced s Q := ⟨h.valid,M,i,p⟩
    ⟨M,i,(Same.refl M).tight_congr (hs.unique (spec h).1) p,fun a => (n a).2⟩
  mul h k := ((spec h).1.mul (spec k).1).ok

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
