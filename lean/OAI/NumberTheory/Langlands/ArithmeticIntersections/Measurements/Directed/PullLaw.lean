module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Move
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.AcBasic

/-! # Pullback of price laws -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

variable {C D : Ac.{0}} [Tensor C] [Tensor D] (F : TFun C D) {r : ℝ≥0}
open Rotor
open Tensor (Format)

variable {A B A' B' : Ports C} {good : C → Prop} {good' : D → Prop}

theorem Ports.At.send (r : ℝ≥0) {t c} (h : A.At t c) : (A.send F r).At t (r*c) :=
  fun i => ⟨(h i).1, by rw [Ports.send_color, (h i).2]⟩

theorem Config.Runs.send (r : ℝ≥0) {L S : Type} {x : Config A.pos B.pos S L}
    {f} (h : x.Runs A B f) :
    x.Runs (A.send F r) (B.send F r) (fun i => Rotor.send F A B (f i)) :=
  fun i => (h i).send F r

namespace Price.Embeds

section
variable {F} {H : Type} {p : Price D H} (h : p.Embeds F r good good')
include h

theorem good_send (ha : A.Good good) : (A.send F r).Good good' := by
  intro i
  rw [Ports.send_wire]
  exact h.maps_good (ha i)

theorem allowed {L S : Type} {G : Format S L} {s f} (hf : Allowed good A B G s f) :
    Allowed good' (A.send F r) (B.send F r) G s (fun i => send F A B (f i)) :=
  ⟨h.good_send hf.source, h.good_send hf.target, hf.scores, fun i => (hf.runs i).send F r⟩

theorem good_obj (ha : A.Good good) : good A.obj := by
  induction A using Ports.induction with
  | one => exact h.good_unit
  | leaf => exact ha ()
  | pair A B ih jh => exact h.good_tensor (ih ha.left) (jh ha.right)

variable [Zero H] (hp : p.Law good')
include hp

theorem joint_free (c) (ha : A.Good good) : p.FreeIso (r*c) (joint F A) := by
  induction A using Ports.induction with
  | one => exact h.unit _
  | leaf => exact .refl hp (h.maps_good (ha ()))
  | pair A B ih jh =>
    have ga := h.good_obj ha.left
    have gb := h.good_obj ha.right
    have ua := h.maps_good ga
    have ub := h.maps_good gb
    rw [joint_pair]
    exact .trans hp (hp.good_obj (h.good_send ha))
      (hp.good_tensor ua ub) (h.maps_good (h.good_obj ha))
      (.tensor hp (hp.good_obj (h.good_send ha.left)) ua (hp.good_obj (h.good_send ha.right)) ub
        (ih ha.left) (jh ha.right))
      (h.mul ga gb _)

private theorem fuse {t c} (ha : A.Good good) (i : A.At t c) :
    p.Move good' (A.send F r) ((Ports.leaf A.obj t c).send F r)
      (ship F A (.leaf A.obj t c) (.refl _)) := by
  have e : ship F A (.leaf A.obj t c) (.refl _) = joint F A := IsoA.ext (by
    change send F A (.leaf A.obj t c) (aid _) = _
    simp [send_def, joint_leaf, IsoA.refl])
  rw [e]
  exact .instant hp (h.good_send ha) (h.good_send (.leaf (h.good_obj ha)))
    (i.send F r) .leaf (h.joint_free hp c ha)

private theorem stay (ha : A.Good good) :
    p.Move good' (A.send F r) (A.send F r) (ship F A A (.refl _)) := by
  rw [show ship F A A (.refl _) = .refl _ from IsoA.ext (send_aid ..)]
  exact .refl hp (h.good_send ha)

private theorem fuseRight {t c} (ha : (A ⊗ₚ B).Good good) (i : B.At t c) :
    p.Move good' ((A ⊗ₚ B).send F r) ((A ⊗ₚ .leaf B.obj t c).send F r)
      (ship F _ _ (.refl _)) := by
  convert (h.stay hp ha.left).tensor hp (h.fuse hp ha.right i) using 1
  apply IsoA.ext
  change send F (A ⊗ₚ B) (A ⊗ₚ .leaf B.obj t c) (aid _) =
    send F A A (aid _) ⊗ₐ send F B (.leaf B.obj t c) (aid _)
  rw [←send_tensor, tMap_aid]

private theorem swap {L : Type} [Finite L] {G : Format (H × ℝ) L}
    {s f} (hf : Allowed good A B G s f)
    {a b} (i : p.Move good' (A.send F r) (A'.send F r) (ship F A A' a))
    (j : p.Move good' (B.send F r) (B'.send F r) (ship F B B' b)) :
    (p.pull F r).val A' B' G s (fun l => a.inv ≫ₐ f l ≫ₐ b.hom) =
    (p.pull F r).val A B G s f := by
  rw [pull_val, pull_val]
  simp only [send_seq F _ A, send_seq F A B]
  exact Move.eq hp (h.allowed hf) i j


theorem law : (p.pull F r).Law good where
  good_unit := h.good_unit
  good_tensor := h.good_tensor
  unit := by
    rw [scalar, pull_cost, send_aid]; exact hp.unit
  zero a b hs := by
    rw [pull_val]
    simp only [Pi.zero_apply, map_zero]
    exact hp.zero (h.good_send a) (h.good_send b) hs
  neg hf := by
    simp only [pull_val, Pi.neg_apply, map_neg]
    exact hp.neg (h.allowed hf)
  tensor hf hg := by
    simp only [pull_val, send_tensor]
    exact hp.tensor (h.allowed hf) (h.allowed hg)
  seq := by
    intro A B _ _ _ _ _ _ _ _ _ _ _ hf hg
    simp only [pull_val, send_seq F A B]
    exact hp.seq (h.allowed hf) (h.allowed hg)
  rewire := by
    intro A _ B _ _ _ _ _ _ _ _ hf i j
    simp only [pull_val, send_seq F _ A, send_seq F A B]
    exact hp.rewire (h.allowed hf) (i.send F r) (j.send F r)
  fuse_input hf i := by
    simpa [IsoA.refl] using
      h.swap hp hf (h.fuseRight hp hf.source i) (h.stay hp hf.target)
  fuse_output hf i := by
    simpa [IsoA.refl] using
      h.swap hp hf (h.stay hp hf.source) (h.fuseRight hp hf.target i)
  feedback := by
    intro A B Z L _ G s f g hf hg i
    exact hp.feedback (Z := Z.send F r) (h.allowed hf)
      (fun l => (hg l).send F r) (fun l => (i l).send F A B Z)
  shift hf c := hp.shift (h.allowed hf) c
  single x s f := hp.single x s (fun l => send F .one .one (f l))
  instant := by
    intro A B t c d L _ s f a b i j
    have hf : Allowed good A B (.single ((0 : H), t)) s f :=
      ⟨a, b, .single .., fun l => .instant i j _⟩
    rw [← h.swap hp hf (h.fuse hp a i) (h.fuse hp b j)]
    simp only [IsoA.refl, Mor.seq_aid, Mor.aid_seq, pull_val, send_leaf]
    exact hp.instant _ _ (h.good_send (.leaf (h.good_obj a)))
      (h.good_send (.leaf (h.good_obj b))) .leaf .leaf
  size_id a c := by
    rw [pull_size, F.map_aid]
    exact hp.size_id (h.maps_good a) _
  width_nonneg := hp.width_nonneg
  width_empty := hp.width_empty
  width_singleton := hp.width_singleton
  diag w i := by rw [pull_val, send_aid]; exact hp.diag w i
  direct := by
    intro A B _ _ _ _ w i G s f hw a b x y hf
    exact hp.direct w i hw (h.good_send a) (h.good_send b) x y (fun j => h.allowed (hf j))
  sum_le := by
    intro A B _ _ _ _ _ _ f w a b hs hf x y z
    rw [pull_val]
    simp only [map_finsum _ (Set.toFinite _)]
    exact hp.sum_le (A := A.send F r) (B := B.send F r)
      (fun i j => send F A B (f i j)) w (h.good_send a) (h.good_send b)
      hs (fun i j => (hf i j).send F r) x y z
  translate hf t := hp.translate (h.allowed hf) t
  erase := by
    intro A B L K _ _ G s f hf _ _ q er ht c hc
    classical
    rw [pull_val, pull_val]
    have eq : (fun k => send F A B (eraseSum q f k)) =
        eraseSum q (fun i => send F A B (f i)) := by
      ext k
      simp [eraseSum, map_finsum _ (Set.toFinite _), apply_ite (send F A B)]
    have nz : ∀ i, send F A B (f i) ≠ 0 → f i ≠ 0 :=
      fun _ h e => h (by rw [e, map_zero])
    rw [eq]
    refine hp.erase (h.allowed hf) q ?_ ht c (fun i h => hc i (nz i h))
    constructor
    · intro i hi e
      obtain ⟨x, hx⟩ := er.drop i (nz i hi) e
      exact ⟨x, fun j hj => hx j (nz j hj)⟩
    · exact fun i j hi hj => er.localize i j (nz i hi) (nz j hj)

end

variable {F}

theorem bookLaw {N : Type} {p : Price D (RayStar N)} (h : p.Embeds F r good good')
    (hp : p.BookLaw good') : (p.pull F r).BookLaw good where
  toLaw := h.law hp.toLaw
  width_apt := hp.width_apt
  width_pair := hp.width_pair
  joint a b _ _ _ _ _ G i f w x z hw hw' hz hs hx hz' :=
    hp.joint (h.good_send a) (h.good_send b) G i (fun l => send F _ _ (f l)) w x z
      hw hw' hz hs (fun j => (hx j).send F r) (hz'.send F r)

end Price.Embeds
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
