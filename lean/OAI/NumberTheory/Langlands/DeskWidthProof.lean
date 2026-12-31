module

public import OAI.NumberTheory.Langlands.Recording.DeskWidth
import OAI.NumberTheory.Langlands.Recording.MatchProof
import OAI.NumberTheory.Langlands.LocalRecorder
import OAI.NumberTheory.Langlands.Recording.Desk.DeskComponent
import OAI.NumberTheory.Langlands.Recording.Record.RecordVia
import OAI.NumberTheory.Langlands.WidthTransport
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Recording.Record.RecordWidth

/-! Desk width as a consequence of the motion and parity drift theorems. -/

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace bipro

variable {C : Ac} {I J : Type*} [Finite I] [Finite J] (e : I ≃ J)
  {X : I → C} {Y : J → C}
  (u : ∀ i, IsoA (X i) (Y (e i)))

def shuffle : IsoA (bipro X) (bipro Y) :=
  (iso u).trans (reindex Y e)

lemma incl_shuffle (i) :
    incl X i ≫ₐ (shuffle e u).hom = (u i).hom ≫ₐ incl Y (e i) := by simp [shuffle]

variable [Abel C] [Measured C] [LengthComplete C]

lemma reindex_score_charge (Y : J → C) (x : J → ℝ) :
    (reindex Y e).score (Score.charge _ (x ∘ e)) = Score.charge Y x := by
  apply Score.ext
  funext t
  simp only [Score.charge, Score.ge_direct, IsoA.ge_score]
  ext z
  simp [IsoA.mem_sub, ← e.forall_congr_right]

lemma width_shuffle (x : J → ℝ) (F : Score (Sb (bipro X))) :
    ((shuffle e u).score F).width x = F.width (x ∘ e) := by
  rw [shuffle, IsoA.trans_score, Score.width,
    ← reindex_score_charge e Y x, ← reindex_score_charge e Y (-x),
    IsoA.npair_score, IsoA.npair_score]
  exact width_iso_score u F _

end bipro

namespace AF

open bipro

variable {C D : Ac} (f : AF C D) {I J : Type*} [Finite I] [Finite J] (e : I ≃ J)
  {X : I → C} {Y : J → D} (u : ∀ i, IsoA (f (X i)) (Y (e i)))

abbrev viaShuffle : IsoA (f (bipro X)) (bipro Y) :=
  (f.biproIso X).trans (shuffle e u)

lemma viaShuffle_incl (i) :
    f.Carries (u i) (f.viaShuffle e u) (incl X i) (incl Y (e i)) := by
  simp [Carries, viaShuffle, incl_shuffle]

lemma viaShuffle_of_incl {W : C} {Z : D} {i : IsoA (f W) Z}
    {a : Mor (bipro X) W} {b : Mor (bipro Y) Z}
    (h : ∀ s, f.Carries (u s) i (incl X s ≫ₐ a) (incl Y (e s) ≫ₐ b)) :
    f.Carries (f.viaShuffle e u) i a b := by
  rw [Carries, ← (f.biproIso X).inv_isIso.cancel_left]
  refine ext_out fun s => ?_
  rw [incl_biproIso_inv_seq, incl_biproIso_inv_seq, ← Mor.seq_assoc, ← map_seq,
    (h s).comm, ← Mor.seq_assoc, ← (f.viaShuffle_incl e u s).comm, Mor.seq_assoc]

end AF

namespace Recording.Desk

open CategoryTheory.Langlands

open bipro Record

variable {C D : Ac.{0}} [Tensor C] [Tensor D] {S I L : Type}

abbrev label : Label S I L (Answer I L) := fun _ => toLex

lemma ordered [LinearOrder I] [Finite I] [LinearOrder L] :
    Ordered (label (S := S) (I := I) (L := L)) :=
  ⟨fun _ => Pi.toLex_monotone, fun _ => toLex.injective⟩

def fiber (z : Answer I L) : S ≃ Fiber (label (S := S)) z where
  toFun s := ⟨(s,ofLex z), rfl⟩
  invFun a := a.1.1
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨s,l⟩,rfl⟩; rfl

variable [Finite I] [Finite S] [Finite L] {R : Desk C I L} {f : TFun C D}
  {p : S → Equiv.Perm I} {X : S → C} {Y : S → D}
  {B : Room I D} {Q : B.PairLayers L}
  (T : Transfer f.toAF X Y p R.roomPairs Q)

def blocks (z : Answer I L) :
    IsoA (bipro (R.sectorsAfter f X (ofLex z))) (bipro (out Y p Q label z)) :=
  shuffle (fiber z) (fun s => T.post (s,ofLex z))

attribute [local instance_reducible] Record.layers

lemma transfer :
    ((R.layers X p).map f.toAF).Link (Record.layers Y p Q label)
      T.total (fun z => (f.biproIso (R.pieces X (ofLex z))).trans (blocks T z)) := by
  intro z
  let u : ∀ s, IsoA (f (R.sources X (ofLex z) s)) (source Y p Q (fiber z s).val) :=
    fun s => T.pre (s,ofLex z)
  refine ⟨f.viaShuffle (fiber z) u, ?_, ?_⟩
  · change f.Carries _ _ ((R.layers X p).inc z) _
    apply f.viaShuffle_of_incl
    intro s
    rw [incl_inc, incl_layers_inc]
    exact T.inc (s,ofLex z)
  · change f.Carries _ _ ((R.layers X p).read z) _
    apply f.viaShuffle_of_incl
    intro s
    rw [incl_read, incl_layers_read]
    exact (T.read (s,ofLex z)).seq (f.viaShuffle_incl
      (X := R.pieces X (ofLex z)) (Y := out Y p Q label z) (fiber z)
      (fun s => T.post (s,ofLex z)) s)

variable [LinearOrder I] [LinearOrder L] [Abel C] [TensorExact C]
  [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
  (hf : f.Exact) (hr : R.Ready)
  {F : Score (Sb (bipro fun s => f (X s)))} {G : Score (Sb (bipro Y))}
  (h : T.total.score (R.start f F) = propagate B G)

include hf hr h

lemma run_eq (l : I → L) :
    (blocks T (toLex l)).score (R.run f p F l) = grade p Q label G (toLex l) := by
  have a := (R.valid_layers (X := X) p hr).map hf
  apply Score.ext
  funext t
  erw [run, ← IsoA.trans_score, IsoA.ge_score, a.ge_score, grade,
    ((transfer T).valid a).ge_score, ← h]
  exact (transfer T).cut _ _

lemma run_width (x : S → ℝ) (l : I → L) :
    (grade p Q label G (toLex l)).width (fun a => x a.val.1) = (R.run f p F l).width x := by
  erw [← run_eq T hf hr h, blocks, width_shuffle]
  rfl

end Recording.Desk
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac
open Desk Record

public theorem hasDeskWidth : HasDeskWidth := by
  let := hasMatchMotion
  let := hasLocalRecorder
  constructor
  intro C D _ _ _ _ _ _ _ _ _ I L S _ _ _ _ _ R f X p F K d B δ ε
    hex hr ha hf hl hx hk hd he hB hb hc x
  let := Fintype.ofFinite S
  let := Fintype.ofFinite (Answer I L)
  have hp : ∀ i j, (R.roomPairsVia f i j).Valid :=
    validViaPairs hex (fun i _ => hr i)
  have h : Drift p (R.roomPairsVia f) Desk.ordered F (2 * ε * d) := by
    apply drift_of_cheap hf hx hl ha hp _ hk hd he hB hb
    intro m hm
    obtain ⟨b,hpos,hcheap⟩ := hc m hm
    exact ⟨b,hpos,hcheap.cheap p ofLex⟩
  have w (l : I → L) :
      (grade p (R.roomPairsVia f) label F (toLex l)).width (fun a => x a.val.1) =
        (R.run f p F l).width x :=
    run_width (viaTransfer f X p R.roomPairs) hex hr (via_total f X F) x l
  have c (s : S) (l : I → L) :
      Record.chance p (R.roomPairsVia f) s l = R.chance f l := by
    refine Finset.prod_congr rfl fun i _ => congrArg (_ / ·) ?_
    exact (len D).iso (f.mul (R.left i) R.right)
  have a := h.width (by positivity) hf hp ha x
  rw [integrate_record _ p _ _ (fun z => (grade p _ label F z).width _)] at a
  simp only [label, w, c, ← Finset.sum_mul, bipro.sum_share hx, one_mul] at a
  rw [sub_le_iff_le_add]
  exact a.trans_eq (by ring)

end OAI.NumberTheory.Langlands.Recording
