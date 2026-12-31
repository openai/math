module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Tap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atlas.Cube
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CamBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Amber

/-! Products of views. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}


namespace Track
omit [T.Full] [TopologicalSpace H]
variable {Q Q' : T.B} {B X : Clear U R} (x : r.Spot Q B)

include x in
theorem brank_eq : brank Q = len _ B :=
  (cam x).rank_eq r.tight

theorem pre_iff (x' : r.Spot Q' B) (e : IsoA Q Q') :
    x = r.trace.pre x' e ↔ (cam x).send (cam x') e.hom = aid _ := by
  rw [← x.hom_epic.cancel, Mor.seq_aid]
  have h : x.hom ≫ₐ (cam x).send (cam x') e.hom = (r.trace.pre x' e).hom :=
    Lens.commute ..
  rw [h]
  exact ⟨fun k => k ▸ rfl, fun he => IsoA.ext he.symm⟩

variable {x}
    {B' X' : Clear U R} {x' : r.Spot Q' B'}

theorem Exposed.tensor (venue : r.Venue p)
    {j : Mor B X} {j' : Mor B' X'} {a a'}
    (h : r.Exposed p a j x) (h' : r.Exposed p a' j' x') :
    r.Exposed p (a.tensor a') (j ⊗ₐ j') (r.trace.pair x x') := by
  obtain ⟨z,hz,f,g,hf,hg⟩ := h
  obtain ⟨z',hz',f',g',hf',hg'⟩ := h'
  refine ⟨_, venue.tensor hz hz', f ⊗ₐ f', g ⊗ₐ g', ?_, ?_⟩
  · rw [amber_map_tensor, ← hf, ← hf']
    exact Cam.send_tensor (cam x) (cam x') z z' f f'
  · rw [tMap_seq_tMap, hg, hg']
    simp

variable {w w' : Tree} (j : Mor B (w.eval X)) (x)

theorem anchor_monic (mono : j.Monic) : (r.anchor j x).Monic :=
  x.hom_monic.seq (((amber_exact ..).map_monic mono).seq (IsoA.hom_monic _))

theorem pre_anchor (x' : r.Spot Q' B) (e : IsoA Q Q') :
    (fiber r.g).map e.hom ≫ₐ r.anchor j x' = r.anchor j (r.trace.pre x' e) :=
  (Mor.seq_assoc ..).symm

theorem anchor_pair (j' : Mor B' (w'.eval X)) (x' : r.Spot Q' B') :
    r.anchor (w := w.pair w') (j ⊗ₐ j') (r.trace.pair x x') =
      pairAnchor r.g (r.anchor j x) (r.anchor j' x') := by
  have h : (amberLens X (w.pair w')).i.hom =
      ((amber U R).mul _ _).inv ≫ₐ (amberLens X w).i.hom ⊗ₐ (amberLens X w').i.hom := rfl
  rw [amber_mul] at h
  rw [anchor,h,amber_map_tensor]
  change (_ ≫ₐ x.hom ⊗ₐ x'.hom) ≫ₐ _ ≫ₐ aid _ ≫ₐ _ = _
  rw [Mor.seq_assoc,Mor.aid_seq,tMap_seq_tMap,tMap_seq_tMap]
  rfl

end Track

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {N J : Type} [Fintype N] [Nonempty N] [Fintype J]
    {i : Atlas.Index N}
    {t : Preset D X M i.w}
    {B : Spindle.Clear U R} {j : Mor B (i.w.eval X)}
    {e : Set (Ward M Λ N)} {μ : J ↪ N}


omit [T.Full] [Division] [TorsionData] [Code.Phases] [Nonempty N] in
theorem Track.Projects.shows
    {onCorner : On j (a.atIndex i) e}
    {Q : T.B} {x : r.Spot Q B}
    {Y : Type} [MeasurableSpace Y] {y : Ward M Λ N → Y} {hy : Measurable y}
    {n} (h : r.Projects (extract onCorner hy) x n) :
    Shows r.trace x n ((amber U R).map j)
      ((a.atIndex i).push (amberCut _)) y := by
  intro E hE
  rw [h E,extract,Meter.cell_map _ hE]
  exact ((amber_exact U R).sub_pull j _).le

namespace Panorama

variable (h : Panorama r p s c k ρ a)
include h

theorem view (hj : On j (a.atIndex i) e) (pos : 0 < len _ B)
    (ht : t.Offer k ρ) (μ : J ↪ N) :
    ∃ A x, View r p s c i t j μ A x := by
  obtain ⟨S,hS⟩ := (h.factory hj pos ht).seats μ
  obtain ⟨A,z,-,hv⟩ := hS none trivial t (fun _ => rfl) ht
  exact ⟨_,_,hv⟩

variable {x : Panel D X M N} {A : Diagram J T.B} {b : r.Spot (A 0) B}
variable {N' J' : Type} [Fintype N'] [Nonempty N'] [Fintype J']
    {i' : Atlas.Index N'} {B' : Spindle.Clear U R} {j' : Mor B' (i'.w.eval X)}
    {e' : Set (Ward M Λ N')} {μ' : J' ↪ N'} {x' : Panel D X M N'}

omit [Fintype N] [Nonempty N] [Fintype N'] [Nonempty N'] in
/-- Adding a spectator to a view. -/
theorem right
    (v : View r p s c i (x.set i) j μ A b)
    {Q} {b' : r.Spot Q B'} (pos' : 0 < len _ B')
    (ex : r.Exposed p (x'.set i').root j' b') :
    View r p s c (i.pair i') ((x.pair x').set _)
      (j ⊗ₐ j') (μ.trans .inl) (A.post (tRight Q)) (r.trace.pair b b') where
  horiz := v.horiz.spect h.valid ((Track.brank_eq b').symm ▸ pos')
  exposed := Track.Exposed.tensor h.venue v.exposed ex
  beacon := by
    have he : c.amp (i.pair i').w ∘ markAxis (i.pair i') (μ.trans .inl) =
        rightAmp _ (c.amp i.w ∘ markAxis i μ) :=
      funext fun u => funext fun _ => h.steady.left _ _ (markAxis i μ u) _
    rw [he, Track.anchor_pair]
    exact h.crossings.right v.beacon _

omit [Nonempty N] in
/-- Product view. -/
theorem product
    (hj : On j (a.atIndex i) e) (pos : 0 < len _ B) (hx : x.Lit k ρ)
    (v : View r p s c i (x.set i) j μ A b)
    (hj' : On j' (a.atIndex i') e') (pos' : 0 < len _ B') (hx' : x'.Lit k ρ)
    {A' b'} (v' : View r p s c i' (x'.set i') j' μ' A' b') :
    ∃ Z, ∃ (g : Spec.TensorSplit A A' Z),
      View r p s c (i.pair i') ((x.pair x').set _)
        (j ⊗ₐ j') (μ.sumMap μ') Z (r.trace.pre (r.trace.pair b b') (Spec.baseSplit g)) := by
  have pos'' : 0 < len _ (B ⊗ₒ B') := by rw [len_tObj]; exact mul_pos pos pos'
  have u := h.woven.corner hj hj'
  have ht := (hx.pair hx').offer (i.pair i')
  obtain ⟨Z,z,V⟩ := h.view u pos'' ht (μ.sumMap μ')
  obtain ⟨f,rfl⟩ := (h.factory u pos'' ht).unique V.exposed
    (Track.Exposed.tensor h.venue v.exposed v'.exposed)
  have he : c.amp (i.pair i').w ∘ markAxis (i.pair i') (μ.sumMap μ') =
      duetAmp (c.amp i.w ∘ markAxis i μ) (c.amp i'.w ∘ markAxis i' μ') := by
    funext n t
    cases n with
    | inl n => exact h.steady.left _ _ (markAxis i μ n) t
    | inr n => exact h.steady.right _ _ (markAxis i' μ' n) t
  have beacon := V.beacon
  rw [he] at beacon
  obtain ⟨g,hg⟩ := h.crossings.splay v.horiz v'.horiz V.horiz v.beacon v'.beacon beacon (by
    rw [← Track.anchor_pair]
    exact Track.anchor_monic _ _ u.monic) f (by rw [← Track.anchor_pair, Track.pre_anchor])
  subst f
  exact ⟨_,g,V⟩

end Panorama
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
