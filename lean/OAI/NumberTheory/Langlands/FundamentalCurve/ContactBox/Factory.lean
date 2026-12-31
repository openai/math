module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Lab.Product

/-! Producing box families and verifying all local-law interface axioms. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup _root_.Topology
open LocalLaw hiding scale scale_one scale_pos scale_inv scale_mul continuous_scale
open Street

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    {S : Site K} {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    {I : Type} [Fintype I]

namespace Lab

variable (L : Lab S I)

/-- Effect of a sequence of ray tests. -/
def play {α : Type} (src tgt : α → I) (beam : α → Ray K) (l : List α) : L.B.Action :=
  (l.map (fun x => L.act (src x) (tgt x) (beam x))).prod

def turner (a : I → S.D) {α : Type} (src tgt : α → I) (f : α → Light K)
    (x : α) : Ray K :=
  (f x).ray.turn (a (src x)) (a (tgt x))

def readout (w : Shape I) (P : L.B.Action) (s t : Set (I → ℝ)) : ℝ :=
  gap ((P.act w).img ((L.B.b w).cube.cut s)) ((L.B.b w).cube.cut t)

/-- Transport rule: turn origins of tests and scale widths. -/
def Tracks : Prop :=
  ∀ (w u : Shape I) (a : I → S.D), (∀ i, u i = scale (a i).val * w i) →
  ∀ {α : Type} (src tgt : α → I) (f : α → Light K) (l : List α),
    let stretch (x : I → ℝ) (i : I) := scale (a i).val * x i
    ∀ s t, UpperEvent s → UpperEvent t →
      L.readout u (L.play src tgt (turner a src tgt f) l) s t =
        (∏ i, scale (a i).val) *
          L.readout w (L.play src tgt (fun x => (f x).ray) l) (stretch ⁻¹' s) (stretch ⁻¹' t)

omit [T2Space K] [CompactSpace K] in
lemma play_comm {α : Type} (s t : α → I) (p : α → Ray K)
    (i j r) (l : List α) :
    Commute (L.play s t p l) (L.act i j r) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons x l ih => exact (L.commute ..).mul_left ih

omit [T2Space K] [CompactSpace K] in
lemma play_mono {α : Type} (s t : α → I) (p q : α → Ray K)
    (h : ∀ x, (L.act (s x) (t x) (p x)).kerMark ≤ (L.act (s x) (t x) (q x)).kerMark)
    (l : List α) :
    (L.play s t p l).kerMark ≤ (L.play s t q l).kerMark := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact Action.ker_mul (h x) ih (L.play_comm ..) (L.play_comm ..)

omit [T2Space K] [CompactSpace K] in
lemma readout_play_congr {α : Type} (s t : α → I) (p q : α → Ray K)
    (h : ∀ x, (L.act (s x) (t x) (p x)).kerMark = (L.act (s x) (t x) (q x)).kerMark)
    (w l A B) :
    L.readout w (L.play s t p l) A B = L.readout w (L.play s t q l) A B := by
  unfold readout
  rw [RMap.gap_img,RMap.gap_img,Action.pre_eq _ ⟨_,rfl⟩]
  exact le_antisymm (L.play_mono _ _ _ _ (fun x => (h x).le) _)
    (L.play_mono _ _ _ _ (fun x => (h x).ge) _)

omit [T2Space K] [CompactSpace K] in
lemma turn_away (F : Light K) (hF : F.Away) (a : TimeGroup K) :
    (F.ray.turn a a).val.Away := by
  have hs : support (F.ray.turn a a).val ⊆
      (fun z => a*z*a⁻¹) ⁻¹' tsupport F := by
    intro z hz
    apply subset_closure
    exact fun he => hz (by rw [Ray.turn_val, Light.ray_val, he, mul_zero])
  intro hc
  apply hF
  have : a*1*a⁻¹ ∈ tsupport F := closure_minimal hs
    ((isClosed_tsupport F).preimage (by fun_prop)) hc
  simpa using this

variable (O : Outlet S D)

lemma liftLaw [SecondCountableTopology K] (h : L.Tracks)
    (w u : Shape I) (b : I → D) (he : ∀ i, u i = LocalLaw.scale (b i) * w i) :
    (L.box O w).LiftLaw (L.box O u) b := by
  choose a ha using fun i => O.surj (b i)
  have sc (i) : LocalLaw.scale (b i) = scale (a i).val := by rw [← ha,O.scale_eq]
  let f (p : Label D I) := O.write p.f
  let q := turner a Label.i Label.j f
  have hk (p : Label D I) :
      (L.edge O (p.lift b)).kerMark = (L.act p.i p.j (q p)).kerMark := by
    apply L.edge_value_ray O (p := p.lift b)
    · intro z
      unfold q turner
      rw [Ray.turn_val,Light.ray_val]
      change scale (a p.i).val * (O.write p.f) (a p.i * z * (a p.j)⁻¹ : S.D) =
        LocalLaw.scale (b p.i) * p.f (b p.i * O.π z * (b p.j)⁻¹)
      rw [sc,(O.write_spec p.test).1,map_mul,map_mul,map_inv,ha,ha]
    · intro (hp : p.i = p.j)
      unfold q turner
      rw [hp]
      exact turn_away _ (valid O p hp) _
  unfold Box.LiftLaw
  simp only [sc]
  intro l s t hs ht
  have e := L.readout_play_congr Label.i Label.j
    (fun p => (f (p.lift b)).ray) q hk u l s t
  have tr := e.trans (h w u a (by intro i; rw [he,sc]) Label.i Label.j f l s t hs ht)
  simp only [readout,play,Action.prod_act,List.map_map] at tr
  rw [Box.tests,Box.tests,List.map_map]
  exact tr

end Lab

/-- A family of labs, one per index type. -/
structure Factory (S : Site K) where
  lab (I : Type) [Fintype I] : Lab S I

namespace Factory

variable (F : Factory S) (O : Outlet S D)

def boxes : BoxFamily D where
  box := fun {I} _ w hw => (F.lab I).box O ⟨w,hw⟩

variable [SecondCountableTopology K]

/-- Finishing hypotheses for the labs. `glue` and `pad` are directly
properties of boxes using any valid outlet. -/
structure Sound : Prop where
  illum (I : Type) [Fintype I] : Illuminated (F.lab I)
  tracks (I : Type) [Fintype I] : (F.lab I).Tracks
  glue {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
      (O : Outlet S D) {I : Type} [Fintype I] (w : Shape I) :
    ((F.lab I).box O w).Glue
  pad {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
      (O : Outlet S D)
      {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
      {u : Shape I} {v : Shape J} {w : Shape H}
      {e : I ↪ H} {f : J ↪ H} (h : Shape.Split u v w e f) :
    let U := (F.lab I).box O u
    let V := (F.lab J).box O v
    let W := (F.lab H).box O w
    ∃ P : IndepPair U.L V.L W.L, U.Pads W e P.left ∧ V.Pads W f P.right

lemma bound {s : Set D} {r C} (hr : Outlet.Reach s r C) :
    (F.boxes O).Bound s r C :=
  fun {I} _ w hw _ ne hs _ hm => (F.lab I).size O hr ne hs hm ⟨w,hw⟩

lemma shorten : (F.boxes O).Shorten := by
  intro f hf ha c hc hd
  obtain ⟨U,hU,d,hδ,h⟩ := O.shortening hf ha hc hd
  refine ⟨U,hU,d,hδ, ?_⟩
  intro g hg hs hb I _ w hw i j ne
  obtain ⟨G,H,Y,e,p,a,s,c'⟩ := h g hg hs hb
  exact (F.lab I).short O (.edge i j ne g hg) (.edge i j ne f hf) ne rfl rfl e p a s hc c' ⟨w,hw⟩

theorem goodBoxFamily (h : F.Sound) : GoodBoxFamily (F.boxes O) where
  comparison := fun {I} _ w hw => (F.lab I).comparison O (h.illum I) ⟨w,hw⟩
  self := fun {I} _ w hw => (F.lab I).self O ⟨w,hw⟩
  bound K hK r hr he := by
    obtain ⟨C,hc⟩ := Outlet.reach_compact hK hr he
    exact ⟨C,hc.cost,F.bound O hc⟩
  bound_slice hp _ _ hr he := F.bound O (Outlet.reach_slice hp hr he)
  shorten := F.shorten O
  erode := fun {I} _ w hw u hu i a b ha hb hi hj =>
    (F.lab I).erode O (u := ⟨u,hu⟩) (w := ⟨w,hw⟩) ⟨i,a,b,ha,hb,hi.symm,hj⟩
  pad u hu v hv w hw _ _ e p q := h.pad O (u := ⟨u,hu⟩) (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) ⟨e,p,q⟩
  lift := fun {I} _ w hw u hu => (F.lab I).liftLaw O (h.tracks I) ⟨w,hw⟩ ⟨u,hu⟩
  glue w hw := h.glue O ⟨w,hw⟩

end Factory

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
