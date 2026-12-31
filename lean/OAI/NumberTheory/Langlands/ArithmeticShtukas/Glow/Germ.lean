module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Grasp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.BenchNear
public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox
import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Shifted displays are mild

We use P4 venues with benchmarked prices, zooming along one
direction H. Height tends to infinity and real part is much more
negative still.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter LatticeModifications Lab

variable {ι : Type} {L : Lab ι}
    {U V W : Venue L} {x : ι → ℝ}

def pole (H : ι → ℝ) (t : ℝ × ℝ) : ι → ℂ :=
  (⟨-t.2,t.1⟩ : ℂ) • rc H

abbrev scope (V : Venue L) (H : ι → ℝ) : Zoom V.C :=
  fun t => V.P.price (pole H t)

lemma eye_height (a : ℝ) : ∀ᶠ t in horizon, a ≤ t.1 :=
  horizon_iff.mpr ((eventually_ge_atTop a).mono fun _ h => Eventually.of_forall fun _ => h)

lemma eye_wet : ∀ᶠ t in horizon, 0 < t.1 :=
  (eye_height 1).mono fun _ h => lt_of_lt_of_le zero_lt_one h

lemma im_pole (H : ι → ℝ) (t) : im (pole H t) = t.1 • H := by
  funext i; change (_ * (H i : ℂ)).im = t.1 * H i
  simp

lemma pole_inside {H} (h : L.Pos H) : ∀ᶠ t in horizon, pole H t ∈ L.tube :=
  eye_wet.mono fun t w => mem_tube.mpr (by rw [im_pole]; exact h.smul w)

structure Equipped (V : Venue L) : Prop where
  desk : V.Staffed
  complete ⦃z⦄ : z ∈ L.tube → (V.P.price z).DirectComplete

lemma Equipped.ready {H} (v : Equipped V) (h : L.Pos H) : (scope V H).Ready :=
  (pole_inside h).mono fun _ hz => v.complete hz

lemma add_real {z} (hz : z ∈ L.tube) (x) : z + rc x ∈ L.tube := by
  simpa [mem_tube] using hz

def Truck (U V : Venue L) (f : U.C.Obj ⥤ V.C.Obj) :=
  ∀ ⦃z⦄, z ∈ L.tube → (U.P.price z).Display (V.P.price z) f

lemma Truck.shows {H} {f} (t : Truck U V f) (h : L.Pos H) :
    (scope U H).Shows (scope V H) f :=
  (pole_inside h).mono fun _ hz => t hz

def Van (U V : Venue L) (x : ι → ℝ) (f : U.C.Obj ⥤ V.C.Obj) :=
  ∀ ⦃z⦄, z ∈ L.tube → (U.P.price z).Display (V.P.price (z + rc x)) f

namespace Van

variable {f : U.C.Obj ⥤ V.C.Obj}

lemma iso {g} (h : Van U V x f) (e : f ≅ g) : Van U V x g :=
  fun _ z => (h z).of_iso e

lemma via {g} (h : Van U V x f) (w : Truck W U g) : Van W V x (g ⋙ f) :=
  fun _ z => (w z).trans (h z)

variable [Price.InitialAPI] {H : ι → ℝ}

/-- Global estimates, displacement does not cost width; mass ratio does. -/
lemma sends {d} (v : Van U V x f) (b : V.P.Bench d) {z w} (hz : z ∈ L.tube)
    (hw : w ∈ L.tube) :
    (U.P.price z).Sends (V.P.price w) f (4*d) := by
  simpa using! (v hz).sends.trans (b.disp (add_real hz x) hw).sends

lemma loaded {d} (v : Van U V x f) (b : V.P.Bench d) {z} (hz : z ∈ L.tube)
    {s : ℝ} (hs : 0 < s) (k : L.Fits x (s • im z)) :
    (U.P.price z).Sends (V.P.price z) f (4*d*s) ∧
    ∀ X, (V.P.price z).mass (f.obj X) ≤ Real.exp (4*d*s) * (U.P.price z).mass X := by
  have q := (b.ride_real hz hs k).2
  exact ⟨by simpa using! (v hz).sends.trans q.disp.symm.sends,fun X => by
    rw [← (v hz).mass X]; exact q.mass' _⟩

private lemma small {d} (v : Van U V x f) (b : V.P.Bench d) (h : L.Pos H) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ t in horizon,
      (scope U H t).MapBounded (scope V H t) f ∧
      (scope U H t).Sends (scope V H t) f ε := by
  obtain ⟨k,_,w⟩ := h.exists_fits x
  let s := ε / (4*d+1)
  have hs : 0 < s := by unfold s; positivity
  filter_upwards [pole_inside h, eye_height (k/s)] with t hz ht
  obtain ⟨n,m⟩ := v.loaded b hz hs (by
    rw [im_pole, smul_smul]
    apply w.mono
    apply h.nn.le_smul
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp ht)
  refine ⟨⟨⟨_,n⟩,_,m⟩, n.mono ?_⟩
  unfold s
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

lemma mild (v : Van U V x f) (e : Equipped V) (h : L.Pos H) :
    (scope U H).Mild (scope V H) f :=
  ⟨(v.small e.desk.bench h zero_lt_one).mono fun _ => And.left,
    fun _ he => (v.small e.desk.bench h he).mono fun _ => And.right⟩

end Van
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Drives are mild
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter LatticeModifications Lab

variable {ι : Type} {L : Lab ι}
    {U V W : Venue L} {x : ι → ℝ}

open UpperHalfPlane

abbrev ascend (U : Venue L) (H : ι → ℝ) (z : ℍ) :=
  U.P.price ((z : ℂ) • rc H)

lemma ascends {H} {p : Price U.C.triCat → Prop} {k : ℝ}
    (h : ∀ z : ℍ, k ≤ z.im → p (ascend U H z)) :
    ∀ᶠ t in horizon, p (scope U H t) := by
  filter_upwards [eye_wet,eye_height k] with t ht hu
  exact h ⟨⟨-t.2,t.1⟩,ht⟩ hu

namespace Drive

variable {H : ι → ℝ} {g : ℕ} {a : Bow U.C.triCat} {w : ℝ}
    (d : Drive (ascend U H) g a w)

include d

lemma src : (scope U H).Mild (scope U H) a.A where
  bounds := ascends (p := fun P => P.MapBounded P a.A) (k := 0) (fun z _ => by
    obtain ⟨s,hs,e⟩ := d.passive
    refine (d.sends z).mapBounded a.exactA le_rfl (by norm_num) (K := s) ?_
    intro X
    rw [e,norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left ((ascend U H z).norm_Z_le_mass X) hs.le)
  sends ε he := ascends (p := fun P => P.Sends P a.A ε) (k := 0)
    (fun z _ => (d.sends z).mono he.le)

private lemma tame {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in horizon, (scope U H t).MapBounded (scope U H t) a.T ∧
      (scope U H t).Sends (scope U H t) a.T ε := by
  let δ := min ε 1
  have hs : 0 < δ := lt_min he zero_lt_one
  obtain ⟨r,b⟩ := d.drift
  apply ascends (p := fun P => P.MapBounded P a.T ∧ P.Sends P a.T ε)
    (k := r / δ ^ g)
  intro z hz
  obtain ⟨s,⟨k,_,h⟩,-⟩ := stable d.pos hs.le (min_le_right ..) a.exactT
    (b δ hs (min_le_right ..) z (by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hz))
  exact ⟨⟨⟨_,s⟩,k,h⟩,s.mono (min_le_left ..)⟩

lemma tgt : (scope U H).Mild (scope U H) a.T :=
  ⟨(d.tame zero_lt_one).mono fun _ => And.left,
    fun _ he => (d.tame he).mono fun _ => And.right⟩

end Drive
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Fitting a frame up to display
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter LatticeModifications Lab

variable {ι : Type} {L : Lab ι}
    {U V W : Venue L} {x : ι → ℝ}

variable {G J : Graph}

def Fitter (U : Venue L) (g : G.Rep U.C.Obj) : Prop :=
  ∀ {V W : Venue L} {x : ι → ℝ} {f : Enh U.C W.C} {r : Enh V.C W.C},
    Equipped V → Equipped W → Van U W x f.h → Truck V W r.h →
    ∀ (m : G.Rep V.C.Obj), (m.post r.h ≅ g.post f.h) →
    ∃ s : Enh U.C V.C, Van U V x s.h ∧ Nonempty (m ≅ g.post s.h)

namespace Fitter

open Graph

variable {g : G.Rep U.C.Obj}

lemma iso {g'} (p : Fitter U g) (e : g ≅ g') : Fitter U g' := by
  intro V W x f r v w a b m i
  obtain ⟨s,h,⟨j⟩⟩ := p v w a b m (i ≪≫ Rep.isoPost e.symm _)
  exact ⟨s,h,⟨j ≪≫ Rep.isoPost e _⟩⟩

lemma pre (p : Fitter U g) (d : J.Map G) (k : G.Map J)
    (dk : d.comp k = Map.id _) (kd : k.comp d = Map.id _) :
    Fitter U (g.pre d) := by
  intro V W x f r v w a b m i
  let z : (m.pre k).post r.h ≅ (g.post f.h).pre (k.comp d) := Rep.isoPre i k
  have y : Nonempty ((m.pre k).post r.h ≅ g.post f.h) := by
    have t := z
    rw [kd] at t
    exact ⟨t⟩
  obtain ⟨s,h,⟨l⟩⟩ := p v w a b (m.pre k) y.some
  have n : m.pre (d.comp k) ≅ (g.pre d).post s.h := Rep.isoPre l d
  rw [dk] at n
  exact ⟨s,h,⟨n⟩⟩

private def fill (J : Graph) {C : Type} [Category.{0} C] (m : G.Rep C) :
    (G.box J).Rep C where
  obj v := m.obj v.1
  map e := match e with
    | .horizontal u _ => m.map u
    | .vertical _ _ => 𝟙 _

variable [Subsingleton J.Obj] {xg : (G.box J).Rep U.C.Obj}

private theorem extend (a : J.Obj)
    (rest : ∀ v k (e : J.edge k k), xg.map (.vertical v e) = 𝟙 _)
    {m : G.Rep V.C.Obj} {f : U.C.Obj ⥤ W.C.Obj} {r : V.C.Obj ⥤ W.C.Obj}
    (i : m.post r ≅ (xg.row a).post f) :
    Nonempty ((fill J m).post r ≅ xg.post f) := by
  let j v := Rep.isoAt i v
  let c (v : G.Obj) (b : J.Obj) : r.obj (m.obj v) ≅ f.obj (xg.obj (v,b)) :=
    j v ≪≫ eqToIso (congrArg (fun b => f.obj (xg.obj (v,b))) (Subsingleton.elim a b))
  have id v : (c v a).hom = (j v).hom := Category.comp_id _
  refine ⟨Rep.isoMk (fun w => c w.1 w.2) ?_⟩
  intro v z e
  cases e with
  | @horizontal v z u b =>
      obtain rfl : a = b := Subsingleton.elim ..
      change _ ≫ (c z _).hom = (c v _).hom ≫ _
      rw [id,id]
      exact i.hom.naturality u
  | @vertical v b k e =>
      obtain rfl : b = k := Subsingleton.elim ..
      change r.map (𝟙 _) ≫ (c v _).hom = (c v _).hom ≫ f.map (xg.map _)
      rw [rest,r.map_id,f.map_id,Category.id_comp]
      exact (Category.comp_id _).symm

lemma row (p : Fitter U xg) (a)
    (rest : ∀ v k (e : J.edge k k), xg.map (.vertical v e) = 𝟙 _) :
    Fitter U (xg.row a) := by
  intro V W x f r v w h b m i
  obtain ⟨s,u,⟨j⟩⟩ := p v w h b (fill J m) (extend a rest i).some
  exact ⟨s,u,⟨Rep.isoPre j (Graph.row G J a)⟩⟩

private lemma done (v : Equipped V) (x : ι → ℝ) {z} (hz : z ∈ L.tube) :
    Seal.Mode.direct.Complete (V.P.price (z + rc x)) :=
  ⟨fun _ => v.complete (add_real hz x),fun k => k.elim⟩

theorem of_scene [SealLaw] {A : Scene L} (c : A.Ready) :
    Fitter (A.sec .direct) (A.gen .direct) := by
  intro V W x f r v w a b m i
  let q z := W.P.price (z + rc x)
  let p z := V.P.price (z + rc x)
  let k := DMap.mk r
  have h : A.At .direct q (m.post k.h) (1 * 1) (DMap.mk f) := by
    rw [one_mul]
    refine ⟨⟨(A.gen _).postIso (DMap.hMk f) ≪≫ i.symm ≪≫ m.postIso (DMap.hMk r).symm⟩,
      fun _ hz => DMap.shows_one.mpr ((a hz).of_iso (DMap.hMk f).symm)⟩
  have z : A.At .direct p m 1 (A.go .direct p m) :=
    (c.lift (fun _ => done v x) (fun _ => done w x)
      (fun _ hz => DMap.shows_one.mpr ((b (add_real hz x)).of_iso (DMap.hMk r).symm)) h).1
  exact ⟨(A.go .direct p m).rep,(fun _ hz => DMap.shows_one.mp (z.shows hz)),⟨z.gen.some.symm⟩⟩

end Fitter
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end
