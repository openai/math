module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic

/-!
# API for flattening composed limits

Use `ν.exists_flat l m`, `ν.exists_outer l n` with matching condition
to produce composed generic links; correspondingly `ν.exists_bflat`,
`ν.exists_bouter` for bundle links. Variants `_of` prescribe actual
source, and `_given` for bundles to prescribe generic links.

For the special case of a composed limit where the inner row needn't
have UI, use `ν.exists_bm`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
open Sheet Filter Topology
universe u v w

variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
  (z : ∀ i, κ i → Ω)
  (W : Ω → Coh) {X : ι → Coh} {Y : Coh}
  (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i))
  (L : Limit U X Y) (M : Limit (fubiniOn U V z) W Y)

variable {z W K L M} {ν : Flatten z W K L M}
variable {l l' : ∀ i, (K i).g.UPLink} {m m' : L.g.UPLink} {n n' : M.g.UPLink}
variable {a a' : ∀ i, (K i).BLink} {b b' : L.BLink} {c c' : M.BLink}

namespace Glue

variable (h : ν.Glue l m n)
include h

theorem mid : ∀ᶠ i in U, (l i).tgt = m.src i := ν.glue_mid h

theorem src : ∀ᶠ i in U, ∀ᶠ j in V i, n.src (z i j) = (l i).src j := ν.glue_src h

theorem tgt : n.tgt = m.tgt := ν.glue_tgt h

theorem congr (e : ∀ᶠ i in U, l i = l' i) : ν.Glue l' m n := ν.glue_congr h e

theorem mul (h' : ν.Glue l' m' n') : ν.Glue (l * l') (m * m') (n * n') :=
  ν.glue_mul h h'

theorem plus (h' : ν.Glue l' m' n') :
    ν.Glue (fun i => (l i).plus (l' i)) (m.plus m') (n.plus n') :=
  ν.glue_plus h h'

theorem cut_iff {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f}
    (hde : ∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i)) :
    n.Cut d f ↔ m.Cut e f :=
  ν.glue_cut h hde

theorem arr_iff (h' : ν.Glue l' m' n')
    {d : ∀ ω, (W ω).G.Arr} {e : ∀ i, (X i).G.Arr} {f}
    (hde : ∀ᶠ i in U, (l i).Arr (l' i) (fun j => d (z i j)) (e i)) :
    n.Arr n' d f ↔ m.Arr m' e f :=
  ν.glue_arr h h' hde

theorem pass_iff {A : ∀ ω, (W ω).C.Ob} {B : ∀ i, (X i).C.Ob} {C}
    (hab : ∀ᶠ i in U, (K i).Pass (fun j => A (z i j)) (l i) (B i)) :
    M.Pass A n C ↔ L.Pass B m C :=
  ν.glue_pass h hab

theorem cut (d : ∀ ω, (W ω).G.Cut) :
    n.cut d = m.cut (fun i => (l i).cut (fun j => d (z i j))) := by
  let e i := (l i).cut (fun j => d (z i j))
  have hde : ∀ᶠ i in U, (l i).Cut
      (fun j => d (z i j) ⊓ (n.src (z i j)).full) (e i) := by
    filter_upwards [h.src] with i hi
    refine ((l i).cut_restrict (fun j => d (z i j))).congr ?_
    filter_upwards [hi] with j hj
    rw [hj]
  exact ((h.cut_iff (d := fun ω => d ω ⊓ (n.src ω).full) hde).mp
    (n.cut_restrict d)).eq.symm

end Glue

section
variable (ν l m n)

theorem exists_flat (hm : ∀ᶠ i in U, (l i).tgt = m.src i) :
    ∃ n, ν.Glue l m n := by
  obtain ⟨A,hA⟩ := ν.inj.extend (X := fun ω => (W ω).G.Ob) (fun i => (l i).src)
  obtain ⟨n,h,-⟩ := ν.exists_flat_of l m hm (A := A)
    (.of_forall fun i => .of_forall (hA i))
  exact ⟨n,h⟩

theorem exists_outer (hs : ∀ᶠ i in U, ∀ᶠ j in V i, n.src (z i j) = (l i).src j) :
    ∃ m, ν.Glue l m n := by
  obtain ⟨m,h,-⟩ := ν.exists_outer_of l n hs (B := fun i => (l i).tgt)
    (.of_forall fun _ => rfl)
  exact ⟨m,h⟩

end

namespace BMGlue

variable (h : ν.BMGlue l b c)
include h

theorem glue : ν.Glue l b.g c.g := ν.bm_glue h

theorem tgt : c.tgt = b.tgt := ν.bm_tgt h

theorem congr (e : ∀ᶠ i in U, l i = l' i) : ν.BMGlue l' b c :=
  ν.bm_congr h (h.glue.congr e) e (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)

theorem mul (h' : ν.BMGlue l' b' c') : ν.BMGlue (l * l') (b * b') (c * c') :=
  ν.bm_mul h h'

theorem plus (h' : ν.BMGlue l' b' c') :
    ν.BMGlue (fun i => (l i).plus (l' i)) (b.plus b') (c.plus c') :=
  ν.bm_plus h h'

variable {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f : Y.G.Cut} {t : ℝ}

theorem price
    (hde : ∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i))
    (ev : ∀ᶠ ω in fubiniOn U V z, (W ω).Reg (c.src ω) (d ω))
    (lim : Tendsto (fun ω => (W ω).deg (c.src ω) (d ω)) (fubiniOn U V z) (𝓝 t)) :
    (∀ᶠ i in U, (X i).Reg (b.src i) (e i)) ∧
      ∃ r, Tendsto (fun i => (X i).deg (b.src i) (e i)) U (𝓝 r) ∧ t ≤ r :=
  ν.bm_price h hde ev lim

theorem recover_outer
    (hde : ∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i))
    (hdf : c.Recover d f) : b.Recover e f := by
  obtain ⟨ev,r,lim,le⟩ := h.price hde hdf.ev hdf.lim
  have cut := (h.glue.cut_iff (d := d) hde).mp hdf.cut
  obtain ⟨reg,ge⟩ := b.relax.lower cut ev lim
  rw [h.tgt] at le
  exact ⟨cut,reg,ev,(le.antisymm ge) ▸ lim⟩

end BMGlue

variable (ν l c) in
theorem exists_bm
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, c.g.src (z i j) = (l i).src j) :
    ∃ b, ν.BMGlue l b c := by
  obtain ⟨_,h⟩ := ν.exists_outer l c.g hs
  obtain ⟨b,bm,-⟩ := ν.exists_bm_of c h
  exact ⟨b,bm⟩

namespace BGlue

variable (h : ν.BGlue a b c)
include h

theorem pass :
    ∀ᶠ i in U, (K i).Pass (fun j => c.src (z i j)) (a i).g (b.src i) := by
  filter_upwards [h.mid,h.src] with i hm hs
  rw [← hm]
  exact (a i).pass.congr (hs.mono fun _ e => e.symm)

theorem bm : ν.BMGlue (fun i => (a i).g) b c :=
  ν.bm_of_ui h.glue h.pass

theorem tgt : c.tgt = b.tgt := h.bm.tgt

theorem congr (e : ∀ᶠ i in U, a i = a' i) : ν.BGlue a' b c := by
  refine ⟨h.glue.congr (e.mono fun _ hi => congrArg _ hi), ?_, ?_⟩
  · filter_upwards [h.mid,e] with i hi he using he ▸ hi
  · filter_upwards [h.src,e] with i hi he using he ▸ hi

theorem mul (h' : ν.BGlue a' b' c') : ν.BGlue (a * a') (b * b') (c * c') := by
  refine ⟨h.glue.mul h'.glue, ?_, ?_⟩
  · filter_upwards [h.mid,h'.mid] with i hi hi' using congrArg₂ (· * ·) hi hi'
  · filter_upwards [h.src,h'.src] with i hi hi'
    filter_upwards [hi,hi'] with j hj hj' using congrArg₂ (· * ·) hj hj'

theorem plus (h' : ν.BGlue a' b' c') :
    ν.BGlue (fun i => (a i).plus (a' i)) (b.plus b') (c.plus c') := by
  refine ⟨h.glue.plus h'.glue, ?_, ?_⟩
  · filter_upwards [h.mid,h'.mid] with i hi hi' using congrArg₂ (· ⊞ ·) hi hi'
  · filter_upwards [h.src,h'.src] with i hi hi'
    filter_upwards [hi,hi'] with j hj hj' using congrArg₂ (· ⊞ ·) hj hj'

theorem arr_iff (h' : ν.BGlue a' b' c')
    {d : ∀ ω, (W ω).C.Arr} {e : ∀ i, (X i).C.Arr} {f}
    (hde : ∀ᶠ i in U, (a i).Arr (a' i) (fun j => d (z i j)) (e i)) :
    c.Arr c' d f ↔ b.Arr b' e f := by
  have hiff := h.glue.arr_iff h'.glue
    (d := fun ω => (W ω).η.arr (d ω)) (e := fun i => (X i).η.arr (e i))
    (f := Y.η.arr f) (hde.mono fun _ hi => hi.eta)
  constructor
  · intro hh
    refine ⟨?_, ?_, hiff.mp hh.eta⟩
    · filter_upwards [hde,h.mid,h'.mid] with i hi hm hm'
      rw [← hm, ← hm']
      exact hi.on
    · rw [← h.tgt, ← h'.tgt]
      exact hh.on
  · intro hh
    refine ⟨?_, ?_, hiff.mpr hh.eta⟩
    · rw [fubiniOn.eventually]
      filter_upwards [hde,h.src,h'.src] with i hi hs hs'
      filter_upwards [hi.host,hs,hs'] with j hj e e'
      rw [e,e']
      exact hj
    · rw [h.tgt, h'.tgt]
      exact hh.on

variable {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f : Y.G.Cut}

theorem recover_outer
    (hde : ∀ᶠ i in U, (a i).g.Cut (fun j => d (z i j)) (e i))
    (hdf : c.Recover d f) : b.Recover e f :=
  h.bm.recover_outer hde hdf

theorem recover
    (hde : ∀ᶠ i in U, (a i).Recover (fun j => d (z i j)) (e i))
    (hef : b.Recover e f) : c.Recover d f := by
  constructor
  · exact (h.glue.cut_iff (hde.mono fun _ hi => hi.cut)).mpr hef.cut
  · rw [h.tgt]
    exact hef.reg
  · rw [fubiniOn.eventually]
    filter_upwards [hde,h.src] with i hi hs
    filter_upwards [hi.ev,hs] with j hj he
    rw [he]
    exact hj
  · rw [h.tgt]
    refine fubiniOn.tendsto ?_ hef.lim
    filter_upwards [hde,h.src,h.mid] with i hi hs hm
    rw [← hm]
    exact hi.lim.congr' (hs.mono fun j hj => by dsimp; rw [hj])

theorem recover_iff
    (hde : ∀ᶠ i in U, (a i).Recover (fun j => d (z i j)) (e i)) :
    c.Recover d f ↔ b.Recover e f :=
  ⟨h.recover_outer (hde.mono fun _ hi => hi.cut), h.recover hde⟩

end BGlue

variable (ν)

theorem bglue_zero : ν.BGlue 0 0 0 :=
  ⟨ν.glue_zero, .of_forall fun _ => rfl, .of_forall fun _ => .of_forall fun _ => rfl⟩

theorem bglue_one : ν.BGlue 1 1 1 :=
  ⟨ν.glue_one, .of_forall fun _ => rfl, .of_forall fun _ => .of_forall fun _ => rfl⟩

theorem bm_zero : ν.BMGlue 0 0 0 := ν.bglue_zero.bm
theorem bm_one : ν.BMGlue 1 1 1 := ν.bglue_one.bm

section BundleExistence

variable (a b c)

/-- Compose inner bundle links and an outer bundle link.
Variant prescribing both the flat generic link and flat bundle source. -/
theorem exists_bflat_given_of
    (h : ν.Glue (fun i => (a i).g) b.g n)
    (hm : ∀ᶠ i in U, (a i).tgt = b.src i)
    {A : ∀ ω, (W ω).C.Ob}
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, A (z i j) = (a i).src j) :
    ∃ c, ν.BGlue a b c ∧ c.g = n ∧ c.src = A := by
  have hp : M.Pass A n b.tgt := by
    refine (h.pass_iff ?_).mpr b.pass
    filter_upwards [hs,hm] with i hi him
    rw [← him]
    exact (a i).pass.congr (hi.mono fun _ e => e.symm)
  exact ⟨⟨_,_,_,hp⟩,⟨h,hm,hs⟩,rfl,rfl⟩

theorem exists_bflat_given
    (h : ν.Glue (fun i => (a i).g) b.g n)
    (hm : ∀ᶠ i in U, (a i).tgt = b.src i) :
    ∃ c, ν.BGlue a b c ∧ c.g = n := by
  obtain ⟨A,hA⟩ := ν.inj.extend (X := fun ω => (W ω).C.Ob) (fun i => (a i).src)
  obtain ⟨c,g,e,-⟩ := ν.exists_bflat_given_of a b h hm (A := A)
    (.of_forall fun i => .of_forall (hA i))
  exact ⟨c,g,e⟩

theorem exists_bflat_of
    (hm : ∀ᶠ i in U, (a i).tgt = b.src i)
    {A : ∀ ω, (W ω).C.Ob}
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, A (z i j) = (a i).src j) :
    ∃ c, ν.BGlue a b c ∧ c.src = A := by
  have hm' : ∀ᶠ i in U, (a i).g.tgt = b.g.src i := by
    filter_upwards [hm,b.eta_src] with i hi he
    rw [← (a i).eta_tgt, hi, he]
  obtain ⟨_,h⟩ := ν.exists_flat _ _ hm'
  obtain ⟨c,g,-,e⟩ := ν.exists_bflat_given_of a b h hm hs
  exact ⟨c,g,e⟩

theorem exists_bflat
    (hm : ∀ᶠ i in U, (a i).tgt = b.src i) :
    ∃ c, ν.BGlue a b c := by
  obtain ⟨A,hA⟩ := ν.inj.extend (X := fun ω => (W ω).C.Ob) (fun i => (a i).src)
  obtain ⟨c,g,-⟩ := ν.exists_bflat_of a b hm (A := A)
    (.of_forall fun i => .of_forall (hA i))
  exact ⟨c,g⟩

/-- Complete the composition square, given inner and flat bundle links. -/
theorem exists_bouter_given_of
    (h : ν.Glue (fun i => (a i).g) m c.g)
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, c.src (z i j) = (a i).src j)
    {B : ∀ i, (X i).C.Ob}
    (hm : ∀ᶠ i in U, (a i).tgt = B i) :
    ∃ b, ν.BGlue a b c ∧ b.g = m ∧ b.src = B := by
  have hp : L.Pass B m c.tgt := by
    refine (h.pass_iff ?_).mp c.pass
    filter_upwards [hs,hm] with i hi him
    rw [← him]
    exact (a i).pass.congr (hi.mono fun _ e => e.symm)
  exact ⟨⟨_,_,_,hp⟩,⟨h,hm,hs⟩,rfl,rfl⟩

theorem exists_bouter_given
    (h : ν.Glue (fun i => (a i).g) m c.g)
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, c.src (z i j) = (a i).src j) :
    ∃ b, ν.BGlue a b c ∧ b.g = m := by
  obtain ⟨b,g,e,-⟩ := ν.exists_bouter_given_of a c h hs
    (B := fun i => (a i).tgt) (.of_forall fun _ => rfl)
  exact ⟨b,g,e⟩

theorem exists_bouter_of
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, c.src (z i j) = (a i).src j)
    {B : ∀ i, (X i).C.Ob}
    (hm : ∀ᶠ i in U, (a i).tgt = B i) :
    ∃ b, ν.BGlue a b c ∧ b.src = B := by
  have hs' : ∀ᶠ i in U, ∀ᶠ j in V i, c.g.src (z i j) = (a i).g.src j := by
    filter_upwards [hs,fubiniOn.eventually.mp c.eta_src] with i hi hi'
    filter_upwards [hi,hi',(a i).eta_src] with j e hc ha
    rw [← hc,e,ha]
  obtain ⟨_,h⟩ := ν.exists_outer (fun i => (a i).g) c.g hs'
  obtain ⟨b,g,-,e⟩ := ν.exists_bouter_given_of a c h hs hm
  exact ⟨b,g,e⟩

theorem exists_bouter
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, c.src (z i j) = (a i).src j) :
    ∃ b, ν.BGlue a b c := by
  obtain ⟨b,g,-⟩ := ν.exists_bouter_of a c hs
    (B := fun i => (a i).tgt) (.of_forall fun _ => rfl)
  exact ⟨b,g⟩

end BundleExistence

section Lines

variable {p : ∀ ω, (W ω).Place} {q : ∀ i, (X i).Place} {r : Y.Place}

include ν in
theorem lines_iff_ae
    (h : ∀ᶠ i in U, (K i).Lines (fun j => p (z i j)) (q i)) :
    M.Lines p r ↔ L.Lines q r := by
  constructor
  · intro hp
    constructor
    · filter_upwards [h,fubiniOn.eventually.mp hp.weight] with i hi hi'
      obtain ⟨j,hq,hr⟩ := (hi.weight.and hi').exists
      exact hq.symm.trans hr
    · intro t
      refine (ν.glue_one.pass_iff ?_).mp (hp.pass t)
      exact h.mono fun _ hi => hi.pass t
  · intro hq
    constructor
    · rw [fubiniOn.eventually]
      filter_upwards [h,hq.weight] with i hi hi'
      exact hi.weight.mono fun _ hj => hj.trans hi'
    · intro t
      refine (ν.glue_one.pass_iff ?_).mpr (hq.pass t)
      exact h.mono fun _ hi => hi.pass t

include ν in
theorem lines_iff
    (h : ∀ i, (K i).Lines (fun j => p (z i j)) (q i)) :
    M.Lines p r ↔ L.Lines q r :=
  ν.lines_iff_ae (.of_forall h)

theorem bglue_line
    (h : ∀ i, (K i).Lines (fun j => p (z i j)) (q i))
    (k : L.Lines q r) (u : M.Lines p r) (t : ℝ) :
    ν.BGlue (fun i => (h i).line t) (k.line t) (u.line t) :=
  ⟨ν.glue_one, .of_forall fun _ => rfl, .of_forall fun _ => .of_forall fun _ => rfl⟩

end Lines

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
