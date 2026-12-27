module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Link

/-!
## Distinguished windows

Mapping boxes on the distinguished axes into global sensors, including
jet levels. This gives a pinned realization and link: its rectangles and
jets are the privacy fields at these sensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped Classical

namespace BSD.P2.SensorAtlas
open SharedCat Colors _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Frame

/-- Choose labels for the distinguished axes, independently
of the atlas (and even the law and resulting model). -/
structure Marked extends SensorAtlas where
  labels : Equiv.Perm ℝ

namespace Marked

variable (A : Marked)

/-- From label permutations to permutations of copies
(we use the same labeling on every color). -/
def direct : A.C.Γ ≃* A.C.Γ := MulAut.conj (fun _ => A.labels)

theorem direct_label (γ : A.C.Γ) (c x) :
    A.direct γ c (A.labels x) = A.labels (γ c x) := by
  change A.labels (γ c (A.labels.symm _)) = _
  rw [Equiv.symm_apply_apply]

abbrev Rect := Box ℝ A.ref

/-- Distinguished block. -/
def star : ℝ ↪ A.Block := ⟨fun r => (none,A.labels r),
  fun _ _ e => A.labels.injective (congrArg Prod.snd e)⟩

/-- Distinguished axis. -/
def spot : ℝ ↪ A.Axis :=
  ⟨fun r => ⟨A.star r, (0 : Fin 1)⟩,fun _ _ e => A.star.injective (congrArg Sigma.fst e)⟩

variable {ι κ : Type} [Finite ι] [Finite κ]

def win (k : ι ↪ ℝ) : A.Plan ι where
  X := (Set.finite_range (k.trans A.star)).toFinset
  pos := k.trans A.spot
  range := by
    ext ⟨b,i⟩
    rw [mem_axes, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j,congrArg Sigma.fst h⟩
    · rintro ⟨j,rfl⟩
      have z : (0 : Fin 1) = i := Subsingleton.elim ..
      subst i
      exact ⟨j,rfl⟩

abbrev window (k : ι ↪ ℝ) (p : ι → Pole) : A.Frame :=
  (A.win k).frame p

theorem mass_win (k : ι ↪ ℝ) : A.mass (A.win k).X = A.b ^ Nat.card ι := by
  let := Fintype.ofFinite ι
  have : (A.win k).X = Finset.univ.map (k.trans A.star) := by ext; simp [win]
  rw [mass,this,Finset.prod_map]
  change (∏ _ : ι, A.weight none) = _
  simp [weight_none,Nat.card_eq_fintype_card]

theorem sends_win (k : ι ↪ ℝ) (γ : A.C.Γ) :
    Sends (A.C.ordinary (A.direct γ)) (A.win k) (A.win (k.trans (γ none).toEmbedding)) :=
  Sends.of_ordinary fun i => congrArg (fun x => (⟨(none,x),(0 : Fin 1)⟩ : A.Axis))
    (A.direct_label γ none (k i))

theorem away_win (k : ι ↪ ℝ) (T : Set A.Block) (h : ∀ i, A.star (k i) ∉ T) :
    Away (A.win k).X T := by
  intro b hb
  obtain ⟨i,rfl⟩ := (A.win k).covers_block hb
  exact h i

/-! Independence of window for rectangles and jets. -/

attribute [local instance 2000] Preorder.smallCategory

section

variable (k : ι ↪ ℝ) (p : ι → Pole)

theorem passive_axis (i : ι) (he : p i = A.ref) :
    ∃ h : (A.block (A.star (k i))).Fits (A.window k p),
      h.cyl (token (A.star (k i))) = ⊤ := by
  let f : Fin 1 ↪ ι := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩
  have pos (j : Fin 1) :
      (A.window k p).pos (f j) = (A.block (A.star (k i))).pos j := by
    rw [show j = 0 from Subsingleton.elim ..]
    rfl
  refine ⟨⟨f,pos,fun _ => he.ge⟩,?_⟩
  rw [Fits.cyl_as _ f pos (fun _ => he.ge)]
  exact (A.J.W.cyl_top_eq_cut f (fun _ => he.ge) (le_refl p) (fun _ => he)
    (fun _ _ => rfl)).trans (Sheet.cut_refl ..)

variable (l : κ ↪ ℝ) (q : κ → Pole)
  (e : Box.window A.ref k p = Box.window A.ref l q)

include e

theorem extra_axis (b) (hb : b ∈ (A.win l).X) (hn : b ∉ (A.win k).X) :
    ∃ h : (A.block b).Fits (A.window l q), h.cyl (token b) = ⊤ := by
  obtain ⟨j,rfl⟩ := (A.win l).covers_block hb
  apply A.passive_axis
  rw [← Box.window_hit (r := A.ref) l q j,← e,Box.window_miss]
  rintro ⟨i,h⟩
  change A.star (l j) ∉ _ at hn
  rw [← h] at hn
  exact hn ((A.win k).hit i)

variable (f : ι ↪ κ) (hf : ∀ i, l (f i) = k i)

include hf

theorem match_axis : p = fun i => q (f i) := by
  funext i
  rw [← Box.window_hit (r := A.ref) k p i,e,← hf,Box.window_hit]

theorem window_extend {x} (hx : A.Sensor p x) :
    (A.window k p).put x = (A.window l q).put
      (A.J.W.cyl f q (A.match_axis k p l q e f hf).le x) := by
  have pos (i) : (A.win l).pos (f i) = (A.win k).pos i := congrArg A.spot (hf i)
  have le := (A.match_axis k p l q e f hf).le
  have h : A.window k p ≤ A.window l q :=
    ⟨⟨f,pos,le⟩, fun hb hn => (A.extra_axis k p l q e _ hb hn).choose⟩
  have : widen h x = h.fits.cyl x := le_antisymm (widen_le ..)
    (le_widen h le_rfl fun b hb hn =>
      LE.le.trans le_top (A.extra_axis k p l q e b hb hn).choose_spec.ge)
  rw [← put_widen h hx,this,h.fits.cyl_as f pos le]

theorem window_top :
    (A.window k p).put ⊤ = (A.window l q).put ⊤ := by
  rw [A.window_extend k p l q e f hf (IsSensor.top _)]
  obtain rfl := A.match_axis k p l q e f hf
  rw [Wire.cyl_full_top]

theorem window_atom (i) (x : Cell ⊕ JetIndex) (t) :
    (A.window k p).put ((A.readings p (i, x)).level t) =
      (A.window l q).put ((A.readings q (f i, x)).level t) := by
  rw [A.window_extend k p l q e f hf (IsSensor.atom _ _ _)]
  have m := A.match_axis k p l q e f hf
  exact congrArg _ (A.J.W.cyl_eval_level f A.J.j m.le m (.atom (i,x)) t)

end

omit [Finite ι] in
lemma lift_range (k : ι ↪ ℝ) (T : Set ℝ) (h : T ⊆ Set.range k) :
    ∃ f : T ↪ ι, ∀ i, k (f i) = i.val := by
  choose f hf using fun i : T => h i.property
  exact ⟨⟨f, fun i j e => Subtype.ext ((hf i).symm.trans ((congrArg k e).trans (hf j)))⟩, hf⟩

/-- Global rectangle sensor. -/
def rect (D : A.Rect) : A.S :=
  letI := D.finite_live.to_subtype
  (A.window (Function.Embedding.subtype (· ∈ D.live)) (fun i => D i)).put ⊤

theorem rect_window (k : ι ↪ ℝ) (p : ι → Pole) :
    A.rect (Box.window A.ref k p) = (A.window k p).put ⊤ := by
  obtain ⟨f,hf⟩ := lift_range k _ (Box.window_live (r := A.ref) k p)
  let := (Box.window A.ref k p).finite_live.to_subtype
  exact A.window_top _ _ _ _ (Box.window_self _ _ (fun _ h => ⟨⟨_,h⟩,rfl⟩)) f hf

/-- Global atom sensor. -/
def point (D : A.Rect) (r : ℝ) (x : Cell ⊕ JetIndex) (t : ℝ) : A.S :=
  letI := (D.finite_live.insert r).to_subtype
  let p (i : ↥(insert r D.live)) := D i
  (A.window (Function.Embedding.subtype _) p).put
    ((A.readings p (⟨r, Set.mem_insert ..⟩, x)).level t)

theorem point_window (k : ι ↪ ℝ) (p : ι → Pole) (i x t) :
    A.point (Box.window A.ref k p) (k i) x t =
      (A.window k p).put ((A.readings p (i,x)).level t) := by
  have h := Box.window_live (r := A.ref) k p
  obtain ⟨f,hf⟩ := lift_range k _ (Set.insert_subset (Set.mem_range_self i) h)
  let := ((Box.window A.ref k p).finite_live.insert (k i)).to_subtype
  refine (A.window_atom (Function.Embedding.subtype _) _ k p (Box.window_self _ _
    (fun _ h => ⟨⟨_,.inr h⟩,rfl⟩)) f hf _ _ _).trans ?_
  rw [show f ⟨k i,_⟩ = i from k.injective (hf _)]

theorem free_rect (T : Set A.Block) (D : A.Rect) (h : ∀ i, A.star i ∈ T → D i = A.ref) :
    Free T (A.rect D) :=
  letI := D.finite_live.to_subtype
  Frame.free (A.away_win _ T (fun i hi => i.property (h _ hi))) (IsSensor.top _)

theorem free_point (T : Set A.Block) (D : A.Rect) (h : ∀ i, A.star i ∈ T → D i = A.ref)
    (r) (hr : A.star r ∉ T) (x t) :
    Free T (A.point D r x t) :=
  letI := (D.finite_live.insert r).to_subtype
  Frame.free (A.away_win _ T (fun i hi =>
    i.property.elim (fun e => hr (e ▸ hi)) (fun n => n (h _ hi)))) (IsSensor.atom _ _ _)

theorem as_windows (D E : A.Rect) (r : ℝ) :
    ∃ (ι : Type) (_ : Finite ι) (k : ι ↪ ℝ) (p q : ι → Pole) (i : ι),
      Box.window A.ref k p = D ∧ Box.window A.ref k q = E ∧ k i = r := by
  let inst := ((D.finite_live.union E.finite_live).insert r).to_subtype
  exact ⟨_, inst,
    Function.Embedding.subtype _,_,_,⟨r,Set.mem_insert ..⟩,
    Box.window_self _ _ (fun _ h => ⟨⟨_,.inr (.inl h)⟩,rfl⟩),
    Box.window_self _ _ (fun _ h => ⟨⟨_,.inr (.inr h)⟩,rfl⟩),rfl⟩

theorem rect_base : A.rect Box.base = A.O := by
  let k : Fin 1 ↪ ℝ := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim ..⟩
  have h : A.win k = A.blockPlan (A.star 0) := Plan.ext fun i => by
    rw [show i = 0 from Subsingleton.elim ..]; rfl
  rw [← Box.window_base k,A.rect_window,window,h]
  exact put_token (A.star 0)

theorem point_le_rect (D r x t) : A.point D r x t ≤ A.rect D := by
  obtain ⟨ι,inst,k,p,_,i,rfl,-,rfl⟩ := A.as_windows D D r
  rw [rect_window,point_window]
  exact (A.window k p).put_mono le_top

theorem v_rect (D) : A.v (A.rect D) = ∏ᶠ i, (D i).width⁺ / A.b := by
  obtain ⟨ι,inst,k,p,_,_,rfl,-,-⟩ := A.as_windows D D 0
  let := Fintype.ofFinite ι
  rw [rect_window,Frame.v_put _ (IsSensor.top _)]
  change size (⊤ : A.L p) / A.mass (A.win k).X = _
  rw [A.size_top,mass_win,finprod_eq_prod_of_mulSupport_subset _
    (s := Finset.univ.map k)]
  · simp [Finset.prod_div_distrib,Nat.card_eq_fintype_card]
  · intro r hr
    have : r ∈ Set.range k := by
      by_contra h
      exact hr (by beta_reduce; rw [Box.window_miss _ _ h,width_ref,
        posPart_eq_self.mpr A.pos.le,div_self A.pos.ne'])
    simpa using this

theorem window_push (k : ι ↪ ℝ) {p p' : ι → Pole} (h : p ≤ p')
    {x} (hx : A.Sensor p x) :
    (A.window k p').put (x.push ((A.J.W.rect ι).incl h)) =
      (A.window k p).put x :=
  (A.win k).put_push h hx

theorem window_cut (k : ι ↪ ℝ) {p p' : ι → Pole} (h : p ≤ p') :
    (A.window k p').put ((A.J.W.rect ι).cut h) = A.rect (Box.window A.ref k p) := by
  rw [rect_window,Sheet.cut_eq_image,← Subobject.push_top]
  exact A.window_push k h (IsSensor.top _)

theorem sensor_cut {p p' : ι → Pole} (h : p ≤ p') :
    A.Sensor p' ((A.J.W.rect ι).cut h) := by
  rw [Sheet.cut_eq_image,← Subobject.push_top]
  exact (IsSensor.top _).push_onRect A.J.standard.hasLengths A.J.restricts h

theorem rect_inf (D E) : A.rect (D ⊓ E) = A.rect D ⊓ A.rect E := by
  obtain ⟨ι,inst,k,p,q,_,rfl,rfl,-⟩ := A.as_windows D E 0
  have e : Box.window A.ref k p ⊓ Box.window A.ref k q = Box.window A.ref k (p ⊓ q) := by
    apply Box.ext
    intro r
    by_cases h : r ∈ Set.range k
    · obtain ⟨_,rfl⟩ := h; simp
    · simp [h]
  have hp : p ≤ p ⊔ q := le_sup_left
  have hq : q ≤ p ⊔ q := le_sup_right
  rw [e,← A.window_cut k hp,← A.window_cut k hq,
    ← put_inf _ (A.sensor_cut hp) (A.sensor_cut hq),Sheet.meet,A.window_cut]

theorem reindex_window (k : ι ↪ ℝ) (p : ι → Pole) (e : Equiv.Perm ℝ) :
    Box.reindex e (Box.window A.ref k p) =
      Box.window A.ref (k.trans e.toEmbedding) p := by
  apply Box.ext
  intro r
  obtain ⟨r,rfl⟩ := e.surjective r
  rw [Box.reindex_apply,e.symm_apply_apply]
  by_cases h : r ∈ Set.range k
  · obtain ⟨i,rfl⟩ := h
    rw [Box.window_hit]
    exact (Box.window_hit (k.trans e.toEmbedding) p i).symm
  · rw [Box.window_miss _ _ h,Box.window_miss]
    rintro ⟨i,hi⟩; exact h ⟨i,e.injective hi⟩

theorem act_rect (γ : A.C.Γ) (D) :
    act (A.C.ordinary (A.direct γ)) (A.rect D) = A.rect (Box.reindex (γ none) D) := by
  obtain ⟨ι,inst,k,p,_,_,rfl,-,-⟩ := A.as_windows D D 0
  rw [A.reindex_window,A.rect_window,A.rect_window]
  exact (A.sends_win k γ).act_put p (IsSensor.top _)

theorem act_point (γ : A.C.Γ) (D r x t) :
    act (A.C.ordinary (A.direct γ)) (A.point D r x t) =
      A.point (Box.reindex (γ none) D) (γ none r) x t := by
  obtain ⟨ι,inst,k,p,_,i,rfl,-,rfl⟩ := A.as_windows D D r
  rw [A.reindex_window,A.point_window]
  refine ((A.sends_win k γ).act_put p (IsSensor.atom _ _ _)).trans ?_
  exact (A.point_window _ p i x t).symm

/-- Jet; on non-indexed input, fill arbitrarily by the rectangle. -/
def jet (D : A.Rect) (r : ℝ) (p : Pencil) (n : ℕ) (a : ℚ) (x : p.Point) (t : ℝ) : A.S :=
  if h : p.Coded ∧ 0 < a then
    A.point D r (.inr ⟨⟨p,h.1,a,h.2,n⟩,x⟩) t
  else A.rect D

theorem jet_index (D r) (x : JetIndex) (t) :
    A.jet D r x.1.P x.1.tag x.1.a x.2 t = A.point D r (.inr x) t :=
  _root_.dite_eq_left ⟨x.1.coded,x.1.pos⟩

theorem jet_le_rect (D r p n a x t) :
    A.jet D r p n a x t ≤ A.rect D := by
  unfold jet
  split
  · apply point_le_rect
  · exact le_rfl

theorem free_jet (T : Set A.Block) (D : A.Rect) (h : ∀ i, A.star i ∈ T → D i = A.ref)
    (r) (hr : A.star r ∉ T) (p n a x t) :
    Free T (A.jet D r p n a x t) := by
  unfold jet
  split
  · exact A.free_point T D h r hr _ _
  · exact A.free_rect T D h

theorem act_jet (γ : A.C.Γ) (D r p n a x t) :
    act (A.C.ordinary (A.direct γ)) (A.jet D r p n a x t) =
      A.jet (Box.reindex (γ none) D) (γ none r) p n a x t := by
  unfold jet
  split
  · exact A.act_point γ _ _ _ _
  · exact A.act_rect γ _

variable (N : A.Model)

theorem model_maps (g : A.C.G) {s t} (h : act g s = t) :
    (N.symm g).Maps (N.alg s) (N.alg t) :=
  h ▸ N.maps_alg g s

def realization : Realization where
  b := A.b
  b_pos := A.pos
  P := N.P
  B := N.B
  q := N.q
  Ω := A.Code
  symm := (N.symm.comp A.C.ordinary).comp A.direct.toMonoidHom
  rect D := N.alg (A.rect D)
  jetFilter := A.u.u
  jet D r p n a x t := N.alg (A.jet D r p n a x t)
  symm_maps_q _ := N.maps_q _
  symm_scale γ := NNReal.coe_injective <| (N.scale_eq (A.C.ordinary (A.direct γ))).trans (by
    change A.v (act _ A.O) = 1
    rw [ordinary_O,v_O])
  q_le_rect _ := N.F.mono bot_le
  rect_inf D E := by rw [rect_inf,N.inf]
  symm_maps_rect γ D := A.model_maps N _ (A.act_rect γ D)
  rect_width D := by
    have h := N.width (A.rect D)
    rw [v_rect] at h
    exact h
  q_le_jet _ _ _ _ _ _ _ := N.F.mono bot_le
  jet_le_rect _ _ _ _ _ _ _ := N.mono (A.jet_le_rect ..)

theorem realization_base : (A.realization N).rect Box.base = N.alg A.O :=
  congrArg N.alg A.rect_base

theorem maps_jet (γ : A.C.Γ) (D r p n a x t) :
    ((A.realization N).symm γ).Maps
      ((A.realization N).jet D r p n a x t)
      ((A.realization N).jet (Box.reindex (γ none) D) (γ none r) p n a x t) :=
  A.model_maps N _ (A.act_jet γ D r p n a x t)

def link : (A.realization N).Link A.J.W A.J.j where
  standard := A.J.standard
  restricts := A.J.restricts
  field k p := (A.window k p).alg N
  calibrated k p := by
    change Calibrated _ _ _ (A.b ^ Nat.card _)⁻¹
    rw [← A.mass_win k]
    exact (A.window k p).calibrated N
  top k p := congrArg N.alg (A.rect_window k p).symm
  jet k p i x t := congrArg N.alg ((A.jet_index _ _ x t).trans
    (A.point_window k p i _ t)).symm
  push k _ _ h _ hx := congrArg N.alg (A.window_push k h hx)
  equiv γ k _ _ hx := A.model_maps N _ ((A.sends_win k γ).act_put _ hx)

end Marked
end BSD.P2.SensorAtlas

end OAI.NumberTheory.BirchSwinnertonDyer
