module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig.Radius
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Freeze
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Pdot
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree.RectFloat

/-!
# Compatibility in stars; gluing yields exact raw reconstruction
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] [DecidableEq J] [PaletteAPI K]
  {p : Panel K} {M : Roll F J} {spin : F.Spin} (r : Rig p S M spin)
  {x y : ℕ} (xy : x ≠ y) {e f : Seam K}
  {u : Leaf S F J d x} {v : Leaf S F J d y}

include r xy

open Fabric.Op

variable {A : Set (HD I K)}

omit xy [PaletteAPI K] in
private lemma flip_aux {E D : HS I K}
    (a : Envoy S x y E (toll S x)) (b : Envoy S y x D (toll S y))
    (t : D = turn E)
    (c : F.Covers {seam x y E} A) (d : F.Covers {seam y x D} A) :
    Same pureFees (mcomp (M.moveAt y x D (toll S y) d)
      (M.moveAt x y E (toll S x) c)) (mid F A J) := by
  subst t
  rw [r.league.glides.flipAt a b c (add_nonneg a.fee_nonneg b.fee_nonneg)]
  exact Same.symm (Same.pay _ _ (by simp [toll,pike]))

omit r xy [Stabilizers K] [SecondCountableTopology K] [HasContact K] [PaletteAPI K] in
lemma arc_turn :
    (edge y x (turn e) : Set (HD I K)) = edge x y e := by
  rw [edge, ← HS.turn_const, seam_turn]

lemma reverse (he : Postcard e) (h : Match S M (turn e) v u) : Match S M e u v := by
  have c : F.Covers (edge y x (turn e)) (edge x y e) := by
    rw [arc_turn]
    exact Fabric.Covers.refl F _
  have t := Step.restrict h c
  rw [restrict_inc, restrict_inc] at t
  have sits := r.sits xy he
  refine Step.back (nest_anti ..) (nest_anti ..) sits.strong t sits.feasible ?_
  have s := r.flip_aux (r.env xy.symm he.turn) (r.env xy he)
    (by rw [← HS.turn_const, turn_turn]) c (Fabric.Covers.refl F _)
  rw [M.moveAt_refl] at s
  exact s

variable {η : ℝ}

lemma reverse_rel (hη : 0 < η) (h : Related η M u v) : Related η M v u :=
  (r.related_iff xy.symm hη).mpr fun _ he =>
    r.reverse xy.symm he ((r.related_iff xy hη).mp h _ he.turn)

variable {z : ℕ} (xz : x ≠ z) (yz : y ≠ z)

include xz yz

lemma star (he : Postcard e) (hf : Postcard f)
    (ce : F.Covers (edge x y e) A) (cf : F.Covers (edge x z f) A)
    (strong : Strong pureFees F A)
    {vv : Leaf S F J d z} {g : Seam K} (hg : Postcard g) (t : Triad e f g)
    (h : Match S M g v vv)
    {w : Pad S F J d x y e} {ww : Pad S F J d x z f}
    (send : Sent M v w) (send' : Sent M vv ww) :
    restrict ce w = restrict cf ww := by
  have a := r.env xy he
  have b := r.env xy.symm he.turn
  have c := r.env xz hf
  have o := r.env yz hg
  have flip : F.Covers (edge y x (turn e)) A := by rw [arc_turn]; exact ce
  have tr := r.league.triangle b c o (by
    rw [← HS.turn_const, turn_turn]
    exact (Slices.reel_triad (HS.draw_const ..) (HS.draw_const ..) (HS.draw_const ..)).mpr
      (Filter.Eventually.of_forall fun _ _ => t))
  have h' := Step.restrict h (tr.covers cf flip)
  have s := Step.restrict send ce
  have s' := Step.restrict send' cf
  rw [restrict_inc, restrict_inc] at h'
  rw [restrict_inc] at s s'
  refine Step.unique (nest_anti ..) strong ((s.comp h').same ?_) s'
  refine triangle_same _ _ _ _ ?_ (r.flip_aux b a (by simp [← HS.turn_const]) flip ce)
  exact ⟨_,le_rfl,le_add_of_nonneg_left c.fee_nonneg,by simp,
    by simp [toll,pike],tr.eqnAt c b o cf flip _ _⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] [DecidableEq J] [PaletteAPI K]
  {p : Panel K} {M : Roll F J} {spin : F.Spin} (r : Rig p S M spin)
  {x y : ℕ} (xy : x ≠ y) {e f : Seam K}
  {u : Leaf S F J d x} {v : Leaf S F J d y}

include r xy

lemma tree (he : Postcard e) :
    LoomTree (hRoad I K) {x,y} (edge x y e) :=
  let g := r.env xy he
  LoomTree.edge xy g.nonneg g.short g.short.turn

omit xy [PaletteAPI K] in
lemma pins : S.Nonempty := let ⟨a,h,_⟩ := r.finite; ⟨a,h⟩

variable [Fabric.ForestTheorem] {c : Poles K}

omit [PaletteAPI K] in
lemma cut_injective (he : Heavy (burden p c y) e) :
    Function.Injective
      (inc F (edge x y e) : Leaf S F J (offset I c) x →ₗ[R] _) :=
  inc_injective (nest_anti ..) (arc_pos he.card.nonneg)
    (Filter.Eventually.of_forall fun _ =>
      freeze_one r.use.loom r.pins xy he _ (by decide))

lemma bind_star_pull {y' : ℕ} (xz : x ≠ y') (yz : y ≠ y')
    (he : Heavy (burden p c y) e) (hf : Heavy (burden p c y') f)
    {a : Leaf S F J (offset I c) y} {b : Leaf S F J (offset I c) y'}
    (h : ∀ g, Postcard g → Match S M g a b) :
    ∃ m : Leaf S F J (offset I c) x,
      (GoodLeaf spin a → GoodLeaf spin m) ∧ Match S M e m a ∧ Match S M f m b := by
  obtain ⟨g,hg,t⟩ := heavy_triad he hf
  obtain ⟨j,js⟩ := r.send xy he.card a
  obtain ⟨k,ks⟩ := r.send xz hf.card b
  have e' := r.env xy he.card
  have f' := r.env xz hf.card
  have monic := r.use.monic
    (.fork xy xz yz e'.nonneg f'.nonneg e'.short f'.short)
  have strong : Strong pureFees F {arc x y e, arc x y' f} := by
    have q := (r.tree xz hf.card).insert_seam
      (x:=x) (y:=y) (by simp) (by simp [xy.symm,yz]) e'.nonneg e'.short e'.short.turn
    exact fun _ flat => (q.floating_unary r.use.loom flat).monic
  obtain ⟨m,rfl,rfl⟩ := glue (nest_anti ..) (arc_pos hf.card.nonneg) monic
    (Filter.Eventually.of_forall fun _ => freeze_one r.use.loom r.pins xy he _ (by decide))
    (Filter.Eventually.of_forall fun _ =>
      freeze_two r.use.loom r.pins xy xz yz he hf _ (by decide))
    (r.star xy xz yz he.card hf.card _ _ strong hg t (h g hg) js ks)
  exact ⟨m,fun ga => Plain.of_inc (Step.plain (r.sits xy he.card).strong
    (r.league.stirs e' Laid.e Laid.e) js (Plain.restrict ga _)) (r.cut_injective xy he),
    js,ks⟩

lemma bind_star {y' : ℕ} (xz : x ≠ y') (yz : y ≠ y')
    (he : Heavy (burden p c y) e) (hf : Heavy (burden p c y') f)
    {a : Leaf S F J (offset I c) y} {b : Leaf S F J (offset I c) y'}
    (ga : GoodLeaf spin a)
    (h : ∀ g, Postcard g → Match S M g a b) :
    ∃ m : Leaf S F J (offset I c) x,
      GoodLeaf spin m ∧ Match S M e m a ∧ Match S M f m b := by
  obtain ⟨m,u,h'⟩ := r.bind_star_pull xy xz yz he hf h
  exact ⟨m,u ga,h'⟩

omit xy

lemma has_binder {η : ℝ} (hη : 0 < η) (dots : Bool) :
    Nonempty (Binder (Leaf S F J (offset I c))
      (fun v => if dots then GoodLeaf spin v else True)
      (fun a b => Related η M a b)) :=
  ⟨{
    Test := fun _ y => {e // Heavy (burden p c y) e}
    Pass := fun e => Match S M e.val
    has := fun _ => let ⟨e,h⟩ := heavy (K:=K) _; ⟨⟨e,h⟩⟩
    iff := fun xy => (r.related_iff_heavy xy hη _).trans
      ⟨fun h e => h e.val e.property, fun h e k => h ⟨e,k⟩⟩
    uniq := fun {_ _ e _ _ _} xy h h' =>
      r.cut_injective xy e.property (r.unique xy e.property.card h h')
    sym := fun xy => r.reverse_rel xy hη
    triangle := fun xy xz yz gy _ h e f => by
      obtain ⟨m,u,h'⟩ := r.bind_star_pull xy xz yz e.property f.property
        ((r.related_iff yz hη).mp h)
      refine ⟨m,?_,h'⟩
      cases dots
      · exact trivial
      · exact u gy
  }⟩

lemma recovers {η : ℝ} (hη : 0 < η) :
    Recovers S η M spin (offset I c) :=
  (r.has_binder (c:=c) hη true).elim fun b => Binder.recovers b

end OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig
