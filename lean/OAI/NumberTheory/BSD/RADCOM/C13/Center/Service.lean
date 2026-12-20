module
public import OAI.NumberTheory.BSD.RADCOM.C13.CenterDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Center.Route
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations

/-!
# Straight comparison service

Pass to actual integral comparisons by iso saturation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Center

open Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR

private lemma right_proj {C : Sheet} {f : C.Arr} {X Y}
    (on : f :ₒ X ⟶ Y) (i : f.Iso) :
    (X.snd Y).map f.graph = Y.full := by
  rw [← on.src, ← on.tgt, ← f.im_via_graph]
  exact i.epi

variable {W : Coh} {α I : Type} {v : α → W.Place}

private lemma approx {A B : W.C.Ob} {s : ℕ → W.G.Arr}
    (h : ∀ n, W.SpecIso v A B (s n)) (r : ∀ n, W.Rational A B (s n)) :
    W.ApproxSpecIso v A B (fun n => (s n).graph) where
  left := (h 0).left
  right := (h 0).right
  rk := by
    have he := (h 0).iso.rk_eq
    rw [(h 0).on.src, (h 0).on.tgt] at he
    exact he
  host := Eventually.of_forall fun n => (r n).graph.toHost
  length := tendsto_const_nhds.congr fun n => by rw [Arr.len_graph, (h n).on.src]; rfl
  fst := tendsto_const_nhds.congr fun n => by rw [(h n).on.isGraph.total]; rfl
  snd := tendsto_const_nhds.congr fun n => by rw [right_proj (h n).on (h n).iso]; rfl
  red_fst k {z} hz := tendsto_const_nhds.congr fun n => by
    have p := (h n).specializes k hz
    rw [p.graph, p.on'.isGraph.total]
    rfl
  red_snd k {z} hz := tendsto_const_nhds.congr fun n => by
    have p := (h n).specializes k hz
    rw [p.graph, right_proj p.on' ((h n).shadow_iso k hz)]
    rfl

private lemma graph_map {C : Sheet} {f g a b : C.Arr} {X Y U V}
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ U ⟶ V)
    (ha : a :ₒ X ⟶ U) (hb : b :ₒ Y ⟶ V)
    (comm : g ⊚ a = b ⊚ f) : (a ⊞ b).map f.graph ≤ g.graph :=
  (Arr.map_graph_le_iff (by wt) (by wt)).mpr comm.symm

section
variable [W.Strict] {T : Tower}

private lemma realize (sat : W.IsoSat v) (p : W.IsoSatParams)
    {F : I → Pen T W.C} {Q R : HMat ℕ}
    {cost : ℕ → I → ℝ}
    (routes : ∀ n, ∃ s, Route v F Q R (cost n) s)
    (free : ∀ i, Tendsto (fun n => cost n i) atTop (𝓝 0))
    (left : ∀ i, Q ∈ (F i).dom) (right : ∀ i, R ∈ (F i).dom)
    (deg : ∀ i, W.d ((F i).obj Q) = W.d ((F i).obj R)) :
    ∃ S, Straight v p F Q R S := by
  choose s h using routes
  let A i := (F i).obj Q
  let B i := (F i).obj R
  obtain ⟨r,out⟩ := sat.realize p A B (fun i n => (s n i).graph)
    (fun i => approx (fun n => (h n).specIso i) (fun n => (h n).rational i))
  have lo (i) (c) (hc : c < W.d (A i)) :
      ∀ᶠ n in atTop, c ≤ W.deg (A i ⊞ B i) (s n i).graph := by
    filter_upwards [(free i).eventually (ge_mem_nhds (sub_pos.mpr hc))] with n hn
    have hle : W.d (A i) - W.deg (A i ⊞ B i) (s n i).graph ≤ W.d (A i) - c :=
      ((h n).pole i).trans hn
    linarith only [hle]
  have good i := out.integral i (deg i) (Eventually.of_forall fun n => ((h n).rational i).graph) (lo i)
  refine ⟨fun i => W.lift (A i) (B i) (r i), fun i => W.lift_on .., fun i => (good i).2, ?_, ?_⟩
  · intro i j f hf hx hy
    rw [(good j).1.eta_lift, (good i).1.eta_lift]
    have a := hf.on ⟨left i,left j⟩
    have b := hf.on ⟨right i,right j⟩
    exact out.natural i j hx hy a b (Eventually.of_forall fun n =>
      graph_map ((h n).specIso i).on ((h n).specIso j).on a b ((h n).natural i j hf))
  · intro i j k z f hz hf hx hy
    rw [← ((good j).1.specializes _ hz).shadow, ← ((good i).1.specializes _ hz).shadow]
    have a := hf.on ⟨left i,left j⟩
    have b := hf.on ⟨right i,right j⟩
    refine out.shadow_natural i j k hz hx hy a b (Eventually.of_forall fun n => ?_)
    have g m := ((h n).specIso m).specializes k hz
    rw [(g i).graph, (g j).graph]
    exact graph_map (g i).on' (g j).on' a b ((h n).natural_red i j k hz hf)

end

public theorem provide [Pen.Steps] : Service where
  degree e a ha t r := e.degree ha t r
  straight Y l α v hv sat p I F h a ha t := by
    choose ρ D c vert using h
    cases isEmpty_or_nonempty I with
    | inl hi => exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
    | inr hi =>
      obtain ⟨i⟩ := hi
      rw [show diagWidth Y a = width Y l a 0 0 by simp [width],
        show centerWidth Y (fun _ => l) a t = width Y l a t 0 by simp [width]]
      refine realize sat p (fun n => route hv vert (vert i).frame ha n 0 t) ?_
        (fun j => (vert j).width_mem ha _ _) (fun j => (vert j).width_mem ha _ _) ?_
      · intro j
        exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      · intro j
        rw [(vert j).degree ha, (vert j).degree ha]
  cost e X reg lex a ha hp t := e.cost reg lex ha hp t

end OAI.NumberTheory.BSD.RADCOM.C13.Center
