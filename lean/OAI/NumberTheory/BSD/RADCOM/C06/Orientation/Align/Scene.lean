module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Align.Beacon
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Align.Ent
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle

/-!
# Coherence of scene and labels of gauges

* An oriented scene is preserved under joins, since both marginals
  are recovered under trimming (up to weighting).
* Under a frame arrow exhibiting a smaller scene with a spectator in
  a larger one (recopied, restricted), the labels of gauges match.
* Thus the pair gauge label satisfies the cocycle equation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Filter MeasureTheory

private lemma same_map {C : Sheet} [C.Length] [C.Ranked] {X Y : C.Ob}
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {L : Label X.End A} {M : Label Y.End A} (h : L.Same M) (f : A → B) :
    (L.map f).Same (M.map f) := by
  cases h.obj; rw [h.eq]

namespace SF.Sample
open Equiv (Perm)

lemma recopy_inv (s : Sample) (σ : Perm ℕ) : (s.recopy σ).recopy σ.symm = s := by
  refine Sample.ext fun W => ?_
  rw [v_recopy,v_recopy,HMat.ren_ren,recopyAxes_comp_symm,HMat.ren_id]

lemma embed_recopy (σ : Perm ℕ) : MeasurableEmbedding (fun s : Sample => s.recopy σ) := by
  let e : Sample ≃ᵐ Sample :=
    ⟨⟨_,_,fun s => recopy_inv s σ,fun s => recopy_inv s σ.symm⟩,
     (continuous_recopy _).measurable,(continuous_recopy _).measurable⟩
  exact e.measurableEmbedding

/-- Port from larger sample to smaller. -/
def port (σ : Perm ℕ) (c : Set ℕ) (s : Sample) :=
  (s.recopy σ).trim (cloud c)

lemma measurable_port (σ c) : Measurable (port σ c) :=
  (continuous_trim _).measurable.comp (continuous_recopy _).measurable

lemma view_port {σ : Perm ℕ} {c d : Set ℕ} (h : Set.MapsTo σ c d) (s : Sample) :
    View (port σ c s) s c d σ where
  maps := h
  val hu := by rw [port,v_trim,ite_eq_left hu,v_recopy]

end SF.Sample
namespace SF.Disintegration

open scoped Quaternion
open Sample Loop
open Equiv (Perm swap)

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length] [C.Ranked]
  {D : Disintegration T C}
  {F G P : Frame T C} {c d : Set ℕ} {f : C.Arr} {σ : Perm ℕ} {β : ℍ}

lemma Scene.recopy [T.Laws] (h : D.Scene c F β) (σ : Perm ℕ) :
    D.Scene (σ ⁻¹' c) (F.recopy σ) β := by
  have r := h.ready.recopy (recopy_cloud σ c)
  refine ⟨r, by simpa [Frame.r] using h.one, ?_⟩
  have a := D.ae_regular r
  rw [(D.recopy h.ready σ).law_eq,
    Label.law_map _ (embed_recopy σ).measurable,
    (embed_recopy σ).ae_map_iff] at a ⊢
  exact (h.oriented.and a).mono fun _ ⟨s,t⟩ => s.recopy σ t

lemma Scene.recopyOne [T.Laws] {m n} (h : D.Scene {m} F β) (e : σ n = m) :
    D.Scene {n} (F.recopy σ) β := by
  have p : σ ⁻¹' {m} = {n} := by ext; simp [← e]
  exact p ▸ h.recopy σ

lemma label_port [T.BasicLaws] (D : Disintegration T C) (m : Set.MapsTo σ c d)
    (h : G.Ready (cloud d)) :
    (D.label c (G.recopy σ)).Same ((D.label d G).map (port σ c)) := by
  rw [D.trim (h.recopy (recopy_cloud σ d)) (show c ⊆ σ ⁻¹' d from m)]
  have e := same_map (D.recopy h σ) (fun s => s.trim (cloud c))
  rw [Label.map_map _ (continuous_trim _).measurable (embed_recopy _).measurable] at e
  exact e

/-- Label of gauge. -/
def hue (D : Disintegration T C) (c : Set ℕ) (F : Frame T C) (i j : ℕ) :
    Label (F.obj 0).End Gauge :=
  (D.label c F).map (gauge c i j)

variable [Frame.Laws T C] {X : C.Ob}

lemma see_tensor (D : Disintegration T C)
    (h : F.Ready (cloud c)) (k : G.Ready (cloud c))
    (e : (F.tensor X).Ent (cloud c) G f) :
    ((D.label c F).tensorRight X).Intertwines (D.label c G) f :=
  D.tensor h X ▸ D.intertwines (h.tensor X) k e

variable [C.Rectangle] [C.ProductLength]

lemma see_hue (D : Disintegration T C)
    (h : F.Ready (cloud c)) (k : G.Ready (cloud c))
    (e : (F.tensor X).Ent (cloud c) G f) (i j) :
    ((D.hue c F i j).tensorRight X).Intertwines (D.hue c G i j) f := by
  rw [hue, ← Label.map_tensorRight _ _ (measurable_gauge _ _ _)]
  exact (D.see_tensor h k e).map (measurable_gauge _ _ _)

lemma Scene.inherit (h : D.Scene c F β) (k : G.Ready (cloud c))
    (e : (F.tensor X).Ent (cloud c) G f) (p : f.Epi) :
    ∀ᵐ s ∂(D.label c G).law, Oriented s c β :=
  (h.oriented.filter_mono ((D.label c F).ae_tensorRight X)).filter_mono
    (ae_mono ((D.see_tensor h.ready k e).law_ge p))

private lemma sceneTrim (h : D.Scene c F β) (k : G.Ready (cloud d)) (le : c ⊆ d)
    (e : (F.tensor X).Ent (cloud c) G f) (p : f.Epi) :
    ∀ᵐ s ∂(D.label d G).law, Oriented (s.trim (cloud c)) c β := by
  have a := h.inherit (k.mono (cloud_mono le)) e p
  rw [D.trim k le] at a
  exact ((D.label d G).ae_map (continuous_trim _).measurable).eventually a

/--
The hue labels agree between two scenes over an equivariant epi from
the smaller scene (plus spectator) to the larger scene restricted.
-/
lemma Scene.project [T.BasicLaws]
    (h : D.Scene c F β) (k : D.Scene d G β)
    (m : Set.MapsTo σ c d)
    (e : (F.tensor X).Ent (cloud c) (G.recopy σ) f) (p : f.Epi)
    {i j} (hi : i ∈ c) (hj : j ∈ c) :
    ((D.hue c F i j).tensorRight X).Intertwines (D.hue d G (σ i) (σ j)) f := by
  have r := k.ready.recopy (Frame.maps_reindex m)
  have a := h.inherit r e p
  have z := D.label_port m k.ready
  rw [z.law_eq] at a
  have eq : gauge d (σ i) (σ j) =ᵐ[(D.label d G).law] gauge c i j ∘ port σ c := by
    filter_upwards [((D.label d G).ae_map (measurable_port ..)).eventually a,k.oriented]
      with s hs ks
    exact (view_port m s).gauge_eq hs.toBright ks.toBright hi hj
  have w := same_map z (gauge c i j)
  rw [Label.map_map _ (measurable_gauge ..) (measurable_port ..),
      ← Label.map_congr _ (measurable_gauge ..)
        ((measurable_gauge ..).comp (measurable_port ..)) eq] at w
  exact (D.see_hue h.ready r e i j).of_same (.refl _) w.symm

variable [T.Laws]
open OAI.NumberTheory.BSD.RADCOM.SF.Frame

lemma Scene.join
    (h : D.Scene c F β) (k : D.Scene d G β)
    (s : Join (cloud c) (cloud d) F G P) :
    D.Scene (c ∪ d) P β where
  ready := s.ready
  one := by
    rw [Frame.r,s.obj_zero,Ob.rk_mul]
    change F.r 0 * G.r 0 = _
    rw [h.one,k.one,mul_one]
  oriented := by
    have r : P.Ready (cloud (c ∪ d)) := s.ready
    filter_upwards [D.ae_regular r,
      sceneTrim h r Set.subset_union_left s.in_left (by simp),
      sceneTrim k r Set.subset_union_right s.in_right (by simp)]
      with x u v w
    exact u.merge v w

lemma Scene.square (h : D.Scene {0} F β) (s : Square F P) :
    D.Scene two P β :=
  h.join (h.recopyOne (Equiv.swap_apply_left ..)) s.toJoin

lemma Scene.cube (h : D.Scene {0} F β) (s : Cube F P G) :
    D.Scene three G β :=
  (h.square s.sq).join (h.recopyOne (Equiv.swap_apply_left ..)) s.join

/-- Gauge label of square on its product host. -/
def pairLabel (D : Disintegration T C) (F P : Frame T C) :
    Label (F.obj 0 * F.obj 0).End Gauge :=
  (D.hue two P 0 1).rehost _

omit [T.Laws] [C.Rectangle] [C.ProductLength] [Frame.Laws T C] in
lemma pairLabel_same (D : Disintegration T C) (s : Square F P) :
    (D.pairLabel F P).Same (D.hue two P 0 1) :=
  Label.rehost_same _ s.base

omit [T.Laws] [C.Rectangle] [C.ProductLength] [Frame.Laws T C] in
lemma Scene.isProd (h : D.Scene c F β) {i j k} (hi : i ∈ c) (hj : j ∈ c) (hk : k ∈ c) :
    (D.hue c F i j).IsProd (D.hue c F j k) (D.hue c F i k) := by
  have ei := measurable_gauge c i j
  have ej := measurable_gauge c j k
  have ek := measurable_gauge c i k
  have eq : (D.label c F).map (fun s => gauge c i j s * gauge c j k s) =
      (D.label c F).map (gauge c i k) :=
    Label.map_congr _ (ei.mul ej) ek (h.oriented.mono fun _ x => x.mul hi hj hk)
  rw [hue,hue,hue, ← eq]
  exact Label.isProd_map _ ei ej (fun _ => rfl)

private lemma placement (h : D.Scene {0} F β) (s : Cube F P G)
    {i j} (hi : i ∈ three) (hj : j ∈ three) (si : σ 0 = i) (sj : σ 1 = j)
    (e : (P.tensor (F.obj 0)).Ent (cloud two) (G.recopy σ) f) (p : f.Epi) :
    ((D.pairLabel F P).tensorRight (F.obj 0)).Intertwines
      (D.hue three G i j) f := by
  subst i j
  have m : Set.MapsTo σ two three := by
    rintro _ (rfl|rfl)
    · exact hi
    · exact hj
  exact ((h.square s.sq).project (h.cube s) m e p
    (i:=0) (j:=1) (by simp [two]) (by simp [two])).of_same
    ((D.pairLabel_same s.sq).tensorRight _) (.refl _)

variable [JoinLaws T C]

/-- Cocycle via triple comparison. -/
lemma Scene.isCocycle (h : D.Scene {0} F β) (sq : Square F P) :
    (D.pairLabel F P).IsCocycle := by
  obtain ⟨G,s⟩ := sq.cube
  let X := F.obj 0
  let L := D.pairLabel F P
  have a : 0 ∈ three := by simp [three,two]
  have b : 1 ∈ three := by simp [three,two]
  have c : 2 ∈ three := by simp [three]
  unfold Label.IsCocycle Label.Triangle
  refine ((h.cube s).isProd a b c).of_same ?_ ?_ ?_
  · have p := placement h s (σ:=.refl _) a b rfl rfl s.ent01 (by simp)
    rw [congrArg Ob.id s.base] at p
    exact (L.tensorRight X).intertwines_id.same_tgt (by simp) p
  · refine (Label.rehost_same _ (mul_assoc _ _ _).symm).trans ?_
    let σ : Perm ℕ := (swap 1 2).trans (swap 0 1)
    have e : σ 0 = 1 := rfl
    have g : σ 1 = 2 := rfl
    have p := placement h s b c e g (s.ent12 e g) (by simp)
    exact (L.swap_tensorRight X).same_tgt (by simp) p
  · let σ := swap (1:ℕ) 2
    have e : σ 0 = 0 := rfl
    have g : σ 1 = 2 := rfl
    have p := placement h s a c e g (s.ent02 e g) (by wt)
    exact (L.into_insert_right X).same_tgt (by wt) p

end SF.Disintegration
end OAI.NumberTheory.BSD.RADCOM
