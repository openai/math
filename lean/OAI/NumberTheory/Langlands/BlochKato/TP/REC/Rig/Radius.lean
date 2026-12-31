module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Seats
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Cards
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Charts

/-!
# Independence of the span cutoff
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

lemma env (he : Postcard e) : Envoy S x y (HS.const I e) (toll S x) :=
  (cardWise r.use).envoy xy he

lemma sits (he : Postcard e) : Seats S F x y e :=
  get_seats r.use xy he

omit r xy in
abbrev Sent (M : Roll F J) {e : Seam K}
    (v : Leaf S F J d y) (w : Pad S F J d x y e) :=
  Step pureFees (bus S M x y e) (inc F _ v) w

lemma send (he : Postcard e) (v : Leaf S F J d y) :
    ∃ w : Pad S F J d x y e, Sent M v w :=
  (r.sits xy he).feasible.step (nest_anti ..) (r.sits xy he).strong _

variable {w w' : Pad S F J d x y e}

lemma unique (he : Postcard e) (h : Sent M v w) (h' : Sent M v w') : w = w' :=
  Step.unique (nest_anti ..) (r.sits xy he).strong h h'

lemma shrink (he : Postcard e) (hf : Postcard f) (le : f ≤ e)
    (c : F.Covers (edge x y e) (edge x y f)) (h : Sent M v w) :
    Sent M v (restrict c w) := by
  have g := Step.restrict h c
  rw [restrict_inc] at g
  exact g.same ⟨_,le_rfl,le_rfl,by simp,by simp,
    r.league.glides.smaller (r.env xy he) (r.env xy hf) (hsc_mono le) c _ _⟩

private lemma after_cut (he : Postcard e) {a : Seam K} (ha : 0 ≤ a) (le : a ≤ e)
    (c : F.Covers (edge x y e) (edge x y (e-a)))
    (h : Sent M v w) (ha' : Match S M (e-a) u v) :
    restrict c w = restrict c (inc F _ u) := by
  rw [restrict_inc]
  have ea := card_sub he (sub_nonneg.mpr le) (sub_le_self e ha)
  exact r.unique xy ea (r.shrink xy he ea (sub_le_self _ ha) c h) ha'

lemma reads (u : Leaf S F J d x) (v : Leaf S F J d y) :
    Reads (fun e => Match S M e u v) where
  mono he hf le h := by
    simpa only [restrict_inc] using r.shrink xy he hf le (cover_edge hf.nonneg le) h
  split he ha ae hb be gap h k := by
    obtain ⟨w,s⟩ := r.send xy he v
    have eq := detect_edges r.snip (r.env xy he) ha ae hb be gap
      (cover_edge (sub_nonneg.mpr ae) (sub_le_self _ ha))
      (cover_edge (sub_nonneg.mpr be) (sub_le_self _ hb))
      (r.after_cut xy he ha ae _ s h) (r.after_cut xy he hb be _ s k)
    rw [eq] at s
    exact s

variable {η : ℝ}

lemma related_iff (hη : 0 < η) :
    Related η M u v ↔ ∀ e, Postcard e → Match S M e u v :=
  ⟨fun h _ => (r.reads xy u v).short hη
    (fun e he => (ride_iff _ _ (r.sits xy he.1)).mp (h e he)),
   fun h e he => (ride_iff _ _ (r.sits xy he.1)).mpr (h e he.1)⟩

lemma related_iff_heavy (hη : 0 < η) (m : ℝ) :
    Related η M u v ↔ ∀ e, Heavy m e → Match S M e u v := by
  rw [r.related_iff xy hη]
  exact ⟨fun h e he => h e he.card, fun h _ => (r.reads xy u v).heavy h⟩

omit xy

lemma volume_le (hη : 0 < η) {η'} (hη' : 0 < η') {A} :
    volume S η A M spin d ≤ volume S η' A M spin d := by
  intro u hu
  let v : Volume S η A M spin d := ⟨u,hu⟩
  refine ⟨v.fair.outside,v.fair.keeps,v.fair.dot,fun x y e hx hy xy => ?_⟩
  exact (r.related_iff xy hη').mpr ((r.related_iff xy hη).mp (v.rel x hx y hy xy)) e

lemma eta (hη : 0 < η) {A} :
    volume S η A M spin d = volume S 0.06 A M spin d :=
  le_antisymm (r.volume_le hη (by norm_num)) (r.volume_le (by norm_num) hη)

end OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig
