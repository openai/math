module

public import OAI.NumberTheory.BSD.C11.A.Grade.Quilt
public import OAI.NumberTheory.BSD.C11.A.Twin.Easel
public import OAI.NumberTheory.BSD.C11.A.Twin.Prefix
public import OAI.NumberTheory.BSD.C11.A.Bridge.Net
public import OAI.NumberTheory.BSD.C10.Spot.Restricts
public import OAI.NumberTheory.BSD.Central.Nearest.Def
public import OAI.NumberTheory.BSD.C03.Form.Tensor

import OAI.NumberTheory.BSD.C03.Form.Prod
import OAI.NumberTheory.BSD.C03.Slope.Tilt
import OAI.NumberTheory.BSD.C11.A.Twin.PadAPI
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.C11.A.Bridge.Strict
import OAI.NumberTheory.BSD.Central.Nearest.Env
import OAI.NumberTheory.BSD.Central.Nearest.Subquot
import OAI.NumberTheory.BSD.C03.Slope.SumTilt
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Penalty.EndpointClosed
import OAI.NumberTheory.BSD.Prob.Flags.Rect
import OAI.NumberTheory.BSD.C10.Reactor.FormTransport

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

/-!
## Threads

Cell choices for grading twins, shared for *all* variants (thus
including both protagonists in the prefix comparison).
The sockets realizing padding, decomposition and cell restrictions
are raw categorical data, independent of all forms, diagrams, etc.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.C11

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {X X' Y Y' : E.M.Obj}

structure Thread (m : Mural ι X Y) (_src : Easel false E X) (f : Easel true E Y) where
  z : ι → E.M.Obj
  k : m.Quilt z
  cell (i : ι) : Easel false E (z i)
  pad : Easel false E f.pad.val

namespace Thread

def canon (m : Mural ι X Y) (e : Easel false E X) (f : Easel true E Y)
    (pad : Easel false E f.pad.val) : Thread m e f where
  z := m.net.cell
  k := m.quilt
  cell _ := Easel.bare E _
  pad := pad

variable {m : Mural ι X Y} {m' : Mural κ X' Y'}
variable {e : Easel false E X} {f : Easel true E Y}
variable {e' : Easel false E X'} {f' : Easel true E Y'}
variable (w : Thread m e f) (v : Thread m' e' f')

def mSocket : Socket X (Y ⊗ₒ f.pad.val) f.pad.val w.z :=
  w.k.socket _

def nSocket : Socket e.n f.n w.pad.n (fun i => (w.cell i).n) :=
  w.mSocket.map e.viaRaw f.viaRaw w.pad.viaRaw (fun i => (w.cell i).viaRaw)

def socket : Socket e.y f.y w.pad.y (fun i => (w.cell i).y) :=
  w.nSocket.map e.gen f.gen w.pad.gen (fun i => (w.cell i).gen)

lemma mn : w.mSocket.Rel w.nSocket e.viaRaw f.viaRaw w.pad.viaRaw (fun i => (w.cell i).viaRaw) :=
  w.mSocket.rel_map ..

lemma ng : w.nSocket.Rel w.socket e.gen f.gen w.pad.gen (fun i => (w.cell i).gen) :=
  w.nSocket.rel_map ..

lemma hi (i) : (w.socket.q i).pull ⊤ = e.image (m.net.hi i) := by
  rw [← w.k.hi]
  exact (((w.mn.q i).trans_link (w.ng.q i)).pull (w.cell i).allRaw.rel_top).eq.symm

lemma lo (i) : (w.socket.q i).pull ⊥ = e.image (m.net.lo i) := by
  rw [← w.k.lo]
  exact (((w.mn.q i).trans_link (w.ng.q i)).pull (w.cell i).allRaw.rel_bot).eq.symm

lemma plug (a : m.net.Gr) :
    w.socket.plug (fun i => e.image (a i)) = f.image (m.pack a) := by
  have s := (f.all.rel_cut (m.pack a)).padRaw_true
  rw [← w.k.plug] at s
  change _ = f.all.cut (m.pack a)
  rw [← s.eq]
  have u (i) : e.gen.relCut (e.viaRaw.cut (a i).val) (e.image (a i)) :=
    (e.gen.comp_cut e.viaRaw _).symm
  exact ((w.mn.plug (fun _ => e.viaRaw.rel_cut _)).trans (w.ng.plug u)).eq.symm

/-! ### Tensoring -/

def tens : Thread (m.tens m') (e.tens e') (f.tens f') where
  z i := w.z i.1 ⊗ₒ v.z i.2
  k := w.k.tens v.k
  cell i := (w.cell i.1).tens (v.cell i.2)
  pad := w.pad.tens v.pad

lemma nSocket_tens : (w.tens v).nSocket = w.nSocket.tens v.nSocket := by
  have hm : (w.tens v).mSocket =
      (w.mSocket.tens v.mSocket).pull (interchange Y Y' _ _) :=
    w.k.socket_tens _ v.k _
  rw [nSocket, hm]
  exact ((w.mn.tens v.mn).pre _).eq

lemma socket_tens : (w.tens v).socket = w.socket.tens v.socket := by
  rw [socket, nSocket_tens]
  exact (w.ng.tens v.ng).eq

/-! ### Reindexing along matches -/

section
variable {n : Mural κ X Y} (u : κ ≃o ι) (h : n.Matches m u (.refl _) (.refl _))
include u h w

def reindex : Thread n e f where
  z j := w.z (u j)
  k := w.k.reindex u h
  cell j := w.cell (u j)
  pad := w.pad

lemma nSocket_reindex : (w.reindex u h).nSocket = w.nSocket.reindex u.toEquiv := by
  have hm : (w.reindex u h).mSocket = w.mSocket.reindex u.toEquiv :=
    w.k.socket_reindex _ u h
  rw [nSocket, hm]
  exact (w.mn.reindex _).eq

lemma socket_reindex : (w.reindex u h).socket = w.socket.reindex u.toEquiv := by
  rw [socket, nSocket_reindex]
  exact (w.ng.reindex _).eq

end

/-! ### Lifting to sheets -/

variable (t : Sheet Y) {n} (h : m.Columns (.copies _ t.idx) t (.refl _) n)
include h

def sheet : Thread n (e.sheet (.copies _ t.idx)) (f.sheet t) where
  z i := E.M.copies t.idx (w.z i)
  k := w.k.sheet t h
  cell i := (w.cell i).sheet (.copies _ t.idx)
  pad := w.pad

lemma nSocket_sheet : (w.sheet t h).nSocket = w.nSocket.copies t.idx := by
  have hm : (w.sheet t h).mSocket =
      (w.mSocket.copies t.idx).pull
        ((t.repr.tens (.refl _)).trans (piTens _ _)) :=
    w.k.socket_sheet _ t h
  rw [nSocket, hm]
  change Socket.map _ _ _ _ (fun i => ((w.cell i).sheet (.copies _ t.idx)).viaRaw) = _
  have fix {Z} (g : Easel false E Z) :
      (g.sheet (.copies _ t.idx)).viaRaw = AddFun.Link.pi (fun _ : t.idx => g.viaRaw) :=
    (g.viaRaw_sheet_false _).trans (g.viaRaw.copy_copies _)
  simp only [fix, Easel.viaRaw_sheet_true]
  exact ((w.mn.copies t.idx).pre _).eq

lemma socket_sheet : (w.sheet t h).socket = w.socket.copies t.idx := by
  rw [socket, nSocket_sheet]
  exact (w.ng.copies _).eq

end Thread
end OAI.NumberTheory.BSD.C11

end

/-!
## Prefix comparison through grading

A Sketch (prefix comparison with defect) continues to hold for the two
graded realizations, even after transporting the realization side into
a larger lattice via an escort that preserves defect.
-/

namespace OAI.NumberTheory.BSD.C11.Sketch

variable {L M L' M' : Type*} [RankLat L] [RankLat M] [RankLat L'] [RankLat M']
variable {D : Degree L} {H V : Degree M} {D' : Degree L'} {H' V' : Degree M'}
variable {d : M → ℝ} {d' : M' → ℝ}

theorem transfer
    {i : L → M} {i' : L' → M'} {f : L → L'} {j : M → M'}
    (h : Sketch D.reg i d H V)
    (hi : Embed 1 i) (ah : Matches i D H) (av : Matches i D V)
    (ch : H.Closed) (cv : V.Closed) (ch' : H'.Closed) (cv' : V'.Closed)
    (hf : D.FullEmbedding D' f) (eh : Escort j H H') (ev : Escort j V V')
    (sq : ∀ x, j (i x) = i' (f x))
    (de : ∀ x, d' (j x) = d x) :
    Sketch D'.reg i' d' H' V' := by
  intro a b ra rb le s
  dsimp only
  intro ε hε
  obtain ⟨a, rfl⟩ := hf.surj ra
  obtain ⟨b, rfl⟩ := hf.surj rb
  rw [hf.reg] at ra rb
  rw [hf.le_iff] at le
  obtain ⟨c, rc, l, r, k⟩ := h a b ra rb le s ε hε
  refine ⟨f c, (hf.reg _).mpr rc, hf.embed.mono l, hf.embed.mono r, ?_⟩
  rw [← sq c, ← sq a, ← sq b,
    ← eh.strictBetween ch ch' (ah _ ra).1 (ah _ rb).1 (hi.mono le),
    ← ev.strictBetween cv cv' (av _ ra).1 (av _ rb).1 (hi.mono le),
    eh.embed.dist_eq, eh.embed.dist_eq, one_mul, one_mul, de]
  exact k

variable {ι : Type} [Fintype ι] [PartialOrder ι]

private theorem strict_g {N : Net ι M} (hn : N.Flat H) (h : H.Closed) {s : ι → ℝ}
    {a b : N.Gr} (ra : (N.gShift hn s).reg a) (le : a ≤ b) (t : ℝ) (j : ι) :
    ((N.gShift hn s).strictBetween a b t j).val =
      H.strictBetween (a j) (b j) (t - s j) := by
  rw [Net.gShift, Degree.strictBetween_pi _ (fun _ => (h.interval ..).shift _) ra le]
  exact (Degree.Crops.interval_shift (hn.reg_lo j) (hn.reg_hi j) (s j)).strictBetween
    h (ra j) (le j) t

theorem grade
    (i : BoundedLatticeHom L M)
    (h : Sketch D.reg i d H V)
    (hi : Embed 1 i) (ah : Matches i D H) (av : Matches i D V)
    (ch : H.Closed) (cv : V.Closed)
    {N : Net ι L} (hn : N.Flat D) (s : ι → ℝ) :
    Sketch (N.gShift hn s).reg (N.pieces i) (fun x => ∑ j, d (x j))
      ((N.map i).gShift (ah.flat_map i hn) s)
      ((N.map i).gShift (av.flat_map i hn) s) := by
  intro a b ra rb le t p q ε hε
  have le' := (N.pieces_embed i hi).mono le
  have ph := strict_g _ ch ((ah.grade_net i hi hn s) _ ra).1 le' t
  have pv := strict_g _ cv ((av.grade_net i hi hn s) _ ra).1 le' t
  obtain ⟨δ, hδ, hδ'⟩ := Degree.exists_small_errors ι hε
  have one (j) :
      ∃ c, D.reg c ∧ (a j).val ≤ c ∧ c ≤ (b j).val ∧
        dist (i c) (p j).val ≤ dist (p j) (q j) + 2 * d (q j) + δ := by
    rw [show dist (p j) (q j) = dist (p j).val (q j).val from rfl]
    dsimp only [p, q]
    rw [ph, pv]
    exact h _ _ (ra j) (rb j) (le j) (t - s j) δ hδ
  choose c rc lo hi k using one
  let w : N.Gr := WProd.mk fun j => ⟨c j, (a j).2.1.trans (lo j), (hi j).trans (b j).2.2⟩
  refine ⟨w, rc, lo, hi, ?_⟩
  rw [LatPi.dist_eq, LatPi.dist_eq, Finset.mul_sum]
  apply le_trans _ (add_le_add le_rfl hδ'.le)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => k j

end OAI.NumberTheory.BSD.C11.Sketch

/-!
## Transport of pressure through grading

Compatibility ingredients:

* In an abstract tilted rectangle, if the right degree has Dirac
  law (unit mass), the left cylinder map is an Escort with shift
  the right slope. This follows by applying tilt to arbitrary
  penalties.
* For forms, direct sum gives an Escort from the product lattice,
  by the direct sum theorem for bundle pressure. This also holds
  for the cut map induced by any direct decomposition integral
  in both directions.
-/

namespace OAI.NumberTheory.BSD
open C11

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {D : Degree L} {E : Degree M} {F : Degree N}

/-- Between closed degrees, pressure preservation implies degree agreement. -/
theorem C11.Escort.of_pressure {f : L → M} (d : D.Closed) (e : E.Closed)
    (hf : Embed 1 f) (h : ∀ t p, E.pressure t (p.push f) = D.pressure t p) :
    Escort f D E where
  embed := hf
  pressure := h
  agree x hx := by
    have k (z : ℝ) : ↑z ≤ E.extd (f x) ↔ z ≤ D.d x := by
      conv_rhs => rw [← WithBot.coe_le_coe]
      rw [← D.extd_eq hx,
        d.le_extd_iff_capCost, e.le_extd_iff_capCost]
      simp_rw [capCost, ← h, Penalty.one_push, hf.len_eq, one_mul]
    obtain ⟨g, le⟩ := E.coe_le_extd.mp ((k _).mpr le_rfl)
    exact ⟨g, le_antisymm ((k _).mp (E.extd_eq g).ge) le⟩

theorem Rect.Tilted.escort_left {r : Rect L M N} (h : r.Tilted D E F)
    (d : D.Closed) (e : E.Closed) (c : F.Closed) {s : ℝ} (hs : E.law = Law.dirac s) :
    Escort r.left (D.shift s) F := by
  have v : total M = 1 := by rw [← e.mass_law, hs, Law.mass_dirac]
  apply Escort.of_pressure (d.shift _) c (v ▸ r.embed_left)
  intro t p
  have k := h p 0
  rw [Rect.penalty_zero_right, E.penalize_zero, hs] at k
  rw [D.pressure_shift, Degree.pressure, Degree.pressure,
    ← (c.penalize _).call_law, k, ← Law.shift, Law.call_shift,
    (d.penalize _).call_law, neg_add_rev, sub_eq_add_neg]

/-- Crops to framed cells with the same endpoints. -/
theorem Degree.Crops.full_embedding {f : L → N} {g : M → N} {s : ℝ}
    (h : F.Crops f D s) (k : F.Crops g E s)
    (lo : g ⊥ = f ⊥) (hi : g ⊤ = f ⊤)
    {p : L → M} (hp : ∀ x, g (p x) = f x) :
    D.FullEmbedding E p := by
  have hl (x) : len (p x) = len x := by rw [← k.len_eq, hp, lo, h.len_eq]
  refine .mk' {
    nonneg := zero_le_one
    top := k.injective ((hp _).trans hi.symm)
    mono := fun _ _ le => by rw [← k.le_iff, hp, hp, h.le_iff]; exact le
    len_eq := fun x => by rw [hl, one_mul]
    inf := fun x y => k.injective (by rw [k.inf, hp, hp, hp, h.inf])
  } ?_ ?_
  · intro x hx
    have hy : E.reg (p x) := by rw [← k.reg_iff, hp]; exact h.reg hx
    exact ⟨hy, by rw [k.d_eq hy, h.d_eq hx, hp, lo, hl]⟩
  · intro y hy
    obtain ⟨x, he⟩ := h.surj (lo.ge.trans (k.lo y)) ((k.hi y).trans hi.le)
    exact ⟨x, h.reg_iff.mp (he.symm ▸ k.reg hy), k.injective ((hp _).trans he)⟩

/-- Slots of the direct-sum isomorphism. -/
public lemma C11.iso_symm_single {C : Stage} {ι : Type} [Finite ι] [DecidableEq ι]
    {X : C.Obj} {Z : ι → C.Obj} (d : Direct X Z) (i) :
    d.iso.symm.hom ∘ₒ single Z i = d.inj i := Hom.ext fun _ =>
  d.iso.injective ((d.iso.apply_symm_apply _).trans (d.iso_inj _ _).symm)

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.AC.Form

open C11
variable {A : AC} {ι : Type} [Fintype ι] {Z : ι → A.G.Obj} {X Y : A.G.Obj}

theorem escort_pad [A.Tensor] [A.Tilted] (L : A.Form X) (P : A.Form Y)
    {s : ℝ} (hs : P.D.law = Law.dirac s) :
    Escort (fun x => x ⊗ₛ ⊤) (L.D.shift s) (L.tens P).D := by
  apply Rect.Tilted.escort_left (r := X.rect Y) _ L.closed_D P.closed_D (L.tens P).closed_D hs
  rw [tens, Bundle.form_D]
  exact Tilted.convolution L.bundle P.bundle

theorem escort_pi (L : ∀ i, A.Form (Z i)) :
    Escort (fun x => Cut.pi (fun i => x i)) (Degree.pi (fun i => (L i).D)) (pi L).D := by
  apply Escort.of_pressure (Degree.closed_pi _ (fun i => (L i).closed_D)) (pi L).closed_D
  · exact {
      nonneg := zero_le_one
      top := (Direct.pi Z).cut_top
      mono := fun _ _ h => Cut.pi_mono h
      inf := fun _ _ => Cut.pi_inf _ _
      len_eq := fun x => by simp [Cut.len_pi, WProd.len_eq]
    }
  · intro t p
    rw [pi, Bundle.form_D, Degree.pressure_pi]
    let q := p.push (fun x i => x i)
    simpa only [q, Penalty.push_push] using!
      Bundle.pressure_pi (fun i => (L i).bundle) q t

theorem escort_transport (L : A.Form X) (e : X ≅ₒ Y) :
    Escort e.cut L.D (L.transport e).D := by
  apply Escort.of_pressure L.closed_D (L.transport e).closed_D
  · exact {
      nonneg := zero_le_one
      top := map_top _
      mono := e.cut.monotone
      inf := map_inf _
      len_eq := fun x => by rw [e.len_cut, one_mul]
    }
  · exact L.pressure_transport_cut e

theorem escort_direct (L : ∀ i, A.Form (Z i)) (M : A.Form X) (d : Direct X Z)
    (hi : ∀ i, (L i).Integral M (d.inj i))
    (hp : ∀ i, M.Integral (L i) (d.proj i)) :
    Escort (fun x => d.cut (fun i => x i)) (Degree.pi (fun i => (L i).D)) M.D := by
  classical
  have h : (pi L).transport d.iso.symm = M := by
    refine transport_eq_iff.mpr ⟨pi_integral_iff.mpr fun i => ?_, ?_⟩
    · rw [iso_symm_single]; exact hi i
    · rw [Iso.symm_symm]; exact Integral.pi hp
  rw [← h]
  simp only [Direct.cut, Iso.comap_eq_cut]
  exact (escort_pi L).trans ((pi L).escort_transport _)

end OAI.NumberTheory.BSD.AC.Form

/-!
## Colored grading of forms

In each cell the original form restricts via the subquotient. Tensor
with a padding spectator form of rank 1 and prescribed slope (allowed
to vary with the cell). These padded cells assemble into the target form
via direct sum. This relation tensors, with slopes added across cells;
and it leads to an escort from shifted product-degree to the target.
-/

namespace OAI.NumberTheory.BSD.C11.Socket
open ShaFiniteness Stage Obj AC

variable {A : AC} [A.Tensor] {ι κ : Type} [Finite ι] [Finite κ]
variable {X Y P P' : A.G.Obj} {Z : ι → A.G.Obj}

/-- Form-level relation, with padding spectator. -/
@[expose] public def Color (s : Socket X Y P Z) (L : A.Form X) (M : A.Form Y) (u : ι → ℝ) : Prop :=
  ∀ i, ∃ W : A.Form (Z i), ∃ T : A.Form P,
    L.Restricts W (s.q i) ∧ T.D.law = Law.dirac (u i) ∧
    (W.tens T).Integral M (s.d.inj i) ∧
    M.Integral (W.tens T) (s.d.proj i)

variable {s : Socket X Y P Z} {L : A.Form X} {M : A.Form Y} {u : ι → ℝ}

namespace Color

public theorem reindex (h : s.Color L M u) (e : κ ≃ ι) :
    (s.reindex e).Color L M (u ∘ e) :=
  fun j => h (e j)

public theorem dirac_tens [A.Conv] {T : A.Form P} {T' : A.Form P'} {b b' : ℝ}
    (h : T.D.law = Law.dirac b) (h' : T'.D.law = Law.dirac b') :
    (T.tens T').D.law = Law.dirac (b+b') := by
  rw [Form.tens, Bundle.form_D, Law.dirac_add, ← h, ← h']
  exact T.bundle.law_tens T'.bundle

variable [A.Ambient]

theorem escort [PartialOrder ι] [Fintype ι] (h : s.Color L M u)
    (n : Net ι X.Cut) (flat : n.Flat L.D)
    (lo : ∀ i, (s.q i).pull ⊥ = n.lo i) (hi : ∀ i, (s.q i).pull ⊤ = n.hi i) :
    Escort (fun x => s.plug (fun i => (x i).val)) (n.gShift flat u) M.D := by
  choose W T a b c d using h
  have g (i) : Escort (fun x => (s.q i).part x.val ⊗ₛ ⊤)
      ((L.D.interval (flat.reg_lo i) (flat.reg_hi i)).shift (u i))
      ((W i).tens (T i)).D := by
    have k := (a i).crops.shift (u i)
    rw [zero_add] at k
    have pull (x : n.Cell i) : (s.q i).pull ((s.q i).part x.val) = x.val :=
      (s.q i).pull_part_of ((lo i).le.trans x.2.1) (x.2.2.trans (hi i).ge)
    exact ((Degree.Crops.interval_shift (flat.reg_lo i) (flat.reg_hi i) (u i)).full_embedding
      k (lo i) (hi i) pull)
      |>.escort.trans ((W i).escort_pad (T i) (b i))
  exact (Escort.pi g).trans
    (Form.escort_direct (fun i => (W i).tens (T i)) M s.d c d)

end Color
end OAI.NumberTheory.BSD.C11.Socket

/-!
## Transfer along a thread

Given colors (realization map agrees with grading with spectators),
transport the requisite properties (match, bridge, sketch).
This uses defect preservation on the realization side.
-/

namespace OAI.NumberTheory.BSD.C11

section
variable {C D : Stage} [D.Strict] {F : AddFun C D} [F.Exact] {ι : Type} [Fintype ι]
variable {X Y P : C.Obj} {x y p : D.Obj} {Z : ι → C.Obj} {z : ι → D.Obj}

private theorem defect_cut {l : F.Link X x} {m : ∀ i, F.Link (Z i) (z i)}
    {d : Direct X Z} {d' : Direct x z} (h : l.relDirect m d d')
    (u : ∀ i, (z i).Cut) :
    l.defect (d'.cut u) = ∑ i, (m i).defect (u i) := by
  rw [Direct.cut, h.iso.hom.defect_of_surjective d'.iso.bijective.2,
    AddFun.Link.defect_pi]

variable [C.Tensor] [D.Tensor] [F.Monoidal]

lemma Socket.Rel.defect_plug {l : F.Link X x} {m : F.Link Y y} {k : F.Link P p}
    {r : ∀ i, F.Link (Z i) (z i)} {s : Socket X Y P Z} {t : Socket x y p z}
    (h : s.Rel t l m k r) (c : F.Cylindrical) (vol : p.vol = 1)
    (u : ι → x.Cut) (lo : ∀ i, (t.q i).pull ⊥ ≤ u i) (hi : ∀ i, u i ≤ (t.q i).pull ⊤) :
    m.defect (t.plug u) = ∑ i, l.defect (u i) := by
  rw [Socket.plug, defect_cut h.d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c, vol, mul_one, ← (h.q i).defect_pull, (t.q i).pull_part_of (lo i) (hi i)]

end

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {ι : Type} [PartialOrder ι] [Fintype ι]
variable {X Y : E.M.Obj}
variable {m : Mural ι X Y} {e : Easel false E X} {f : Easel true E Y}

private def blh (e : Easel false E X) : BoundedLatticeHom X.Cut e.y.Cut where
  toFun := e.image
  map_bot' := e.embed_image.bot
  map_top' := e.embed_image.top
  map_inf' := e.embed_image.inf
  map_sup' := e.embed_image.sup

private theorem blh_embed (e : Easel false E X) : Embed 1 (blh e) := e.embed_image

namespace Thread

variable (w : Thread m e f)

private def route (u : (m.net.map (blh e)).Gr) : f.y.Cut :=
  w.socket.plug (fun i => (u i).val)

private lemma route_eq (a : m.net.Gr) :
    w.route (m.net.pieces (blh e) a) = f.image (m.pack a) :=
  w.plug a

private lemma defect_route (u : (m.net.map (blh e)).Gr) :
    f.gen.defect (w.route u) = ∑ i, e.gen.defect (u i) := by
  apply w.ng.defect_plug E.cylindrical_view (w.pad.all.vol.trans f.pad.2)
  · intro i; rw [w.lo]; exact (u i).2.1
  · intro i; rw [w.hi]; exact (u i).2.2

variable {d : Degree X.Cut} {d' : Degree Y.Cut} {q : ι → ℝ}
variable {L L' : E.B.Form e.y} {M M' : E.B.Form f.y}
variable (g : d.Grades d' m q)
include g

private lemma escort (h : w.socket.Color L M (-q)) (ha : Matches (blh e) d L.D) :
    Escort w.route
      ((m.net.map (blh e)).gShift (ha.flat_map (blh e) g.flat) (-q)) M.D :=
  h.escort _ _ w.lo w.hi

public theorem agreement (h : w.socket.Color L M (-q)) (ha : Matches e.image d L.D) :
    Matches f.image d' M.D :=
  (ha.grade_net (blh e) (blh_embed e) g.flat (-q)).transfer
    g.fullEmbedding_pack (w.escort g h ha) (fun a _ => w.route_eq a)

variable [_root_.OAI.NumberTheory.BSD.C11.BridgeGrade] in
public theorem bridge (h : w.socket.Color L M (-q)) (ha : Matches e.image d L.D)
    {β c : ℝ} (hβ : 0 < β) (hb : Bridge e.image d.reg d L.D β c) :
    Bridge f.image d'.reg d' M.D β (Bridge.cost d β c m.net.grading ((-q) ∘ m.net.idxEquiv.symm)) :=
  BridgeGrade.transfer
    (BridgeGrade.grade_net (blh e) hb (blh_embed e) ha hβ g.flat (-q))
    (m.net.pieces_embed _ (blh_embed e)) f.embed_image hβ
    g.fullEmbedding_pack (w.escort g h ha) (fun a _ => w.route_eq a)

public theorem sketch (h : w.socket.Color L M (-q)) (v : w.socket.Color L' M' (-q))
    (ah : Matches e.image d L.D) (av : Matches e.image d L'.D)
    (hs : Sketch d.reg e.image e.gen.defect L.D L'.D) :
    Sketch d'.reg f.image f.gen.defect M.D M'.D :=
  have ch := L.closed_D
  have cv := L'.closed_D
  have i := blh_embed e
  (hs.grade _ i ah av ch cv g.flat (-q)).transfer
    (m.net.pieces_embed _ i)
    (ah.grade_net _ i g.flat (-q)) (av.grade_net _ i g.flat (-q))
    (Net.closed_gShift _ _ _ ch) (Net.closed_gShift _ _ _ cv) M.closed_D M'.closed_D
    g.fullEmbedding_pack (w.escort g h ah) (w.escort g v av)
    w.route_eq w.defect_route

end Thread
end OAI.NumberTheory.BSD.C11
