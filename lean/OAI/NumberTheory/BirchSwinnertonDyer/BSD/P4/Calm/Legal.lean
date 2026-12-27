module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.SumAtlas

/-!
# Arrows respecting pilots
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open Shore Tide
variable {X Y Z : Calm R}
abbrev Hom.qdeck (f : X ⟶ Y) := f.tide.push (rat R)
abbrev Hom.deck (f : X ⟶ Y) := f.tide.push R.W.extend
abbrev qdeck (R : Realization) := forget R ⋙ Tide.pushFunctor (rat R)

@[simp] theorem qdeck_id (X : Calm R) : Hom.qdeck (𝟙 X) = 𝟙 _ := (qdeck R).map_id _
@[simp] theorem qdeck_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).qdeck = f.qdeck ≫ g.qdeck := (qdeck R).map_comp _ _

/-- A calm arrow whose action descends to layer readings. -/
structure Legal (p : X.QPilot) (p' : Y.QPilot) (f : X ⟶ Y) : Prop where
  respects : p.atlas.Respects p'.atlas f.qdeck

namespace Legal

variable {p : X.QPilot} {p' : Y.QPilot} {p'' : Z.QPilot}
  {f f' : X ⟶ Y} {g : Y ⟶ Z}

theorem deck (hf : Legal p p' f) :
    p.chart.Respects p'.chart f.deck := fun h =>
  (hf.respects h).iter (Raw.baseChange R.W.aqΛ)

theorem id (p : X.QPilot) : Legal p p (𝟙 _) := by
  constructor
  rw [qdeck_id]
  exact Atlas.Respects.id _

theorem comp (hf : Legal p p' f) (hg : Legal p' p'' g) : Legal p p'' (f ≫ g) := by
  constructor; rw [qdeck_comp]
  exact fun h => (hf.respects h).comp (hg.respects h)

theorem zero (p : X.QPilot) (p' : Y.QPilot) : Legal p p' (0 : X ⟶ Y) := by
  constructor
  rw [show (0 : X ⟶ Y).qdeck = 0 from (qdeck R).map_zero X Y]
  exact Atlas.Respects.zero _ _

theorem add (hf : Legal p p' f) (hf' : Legal p p' f') : Legal p p' (f + f') := by
  constructor
  rw [show (f + f').qdeck = f.qdeck + f'.qdeck from (qdeck R).map_add]
  exact fun h => (hf.respects h).add (hf'.respects h)

theorem neg (hf : Legal p p' f) : Legal p p' (-f) := by
  constructor
  rw [show (-f).qdeck = - f.qdeck from (qdeck R).map_neg]
  exact fun h => (hf.respects h).neg

theorem sub (hf : Legal p p' f) (hf' : Legal p p' f') : Legal p p' (f - f') :=
  sub_eq_add_neg f f' ▸ hf.add hf'.neg

variable {I : Type}

theorem sum {t : I → (X ⟶ Y)} (s : Finset I) (ht : ∀ i, Legal p p' (t i)) :
    Legal p p' (∑ i ∈ s, t i) := by
  constructor
  rw [show (∑ i ∈ s, t i).qdeck = ∑ i ∈ s, (t i).qdeck from (qdeck R).map_sum ..]
  exact fun h => .sum _ (fun i => (ht i).respects h)

variable {q r : ℝ} (h : q ≤ r)
-- map on rational pilot atlas
abbrev map (hf : Legal p p' f) : p.atlas.K h ⟶ p'.atlas.K h := (hf.respects h).map


@[simp] theorem map_id (p : X.QPilot) : (id p).map h = 𝟙 _ :=
  ((id p).respects h |>.congr_map (qdeck_id X)).trans (Step.Respects.map_id _)

theorem map_map (hf : Legal p p' f) (hg : Legal p' p'' g) :
    hf.map h ≫ hg.map h = (hf.comp hg).map h :=
  ((hf.respects h).map_map (hg.respects h)).trans
    (Step.Respects.congr_map _ (qdeck_comp f g).symm)

theorem congr_map (hf : Legal p p' f) (e : f = f') :
    hf.map h = (show Legal p p' f' from e ▸ hf).map h := by subst f'; rfl

@[simp] theorem map_zero : (zero p p').map h = 0 :=
  ((zero p p').respects h |>.congr_map (show (0 : X ⟶ Y).qdeck = 0 from (qdeck R).map_zero X Y)).trans
    Step.Respects.map_zero

theorem map_add (hf : Legal p p' f) (hf' : Legal p p' f') :
    (hf.add hf').map h = hf.map h + hf'.map h :=
  ((hf.add hf').respects h |>.congr_map
    (show (f + f').qdeck = f.qdeck + f'.qdeck from (qdeck R).map_add)).trans
    ((hf.respects h).map_add (hf'.respects h))

theorem map_sum {t : I → (X ⟶ Y)} (s : Finset I) (ht : ∀ i, Legal p p' (t i)) :
    (sum s ht).map h = ∑ i ∈ s, (ht i).map h :=
  ((sum s ht).respects h |>.congr_map
    (show (∑ i ∈ s, t i).qdeck = ∑ i ∈ s, (t i).qdeck from (qdeck R).map_sum ..)).trans
    (Step.Respects.map_sum s (fun i => (ht i).respects h))

theorem deck_map (hf : Legal p p' f) :
    (hf.deck h).map = (Raw.baseChange R.W.aqΛ).map (hf.map h) :=
  (hf.respects h).iter_map (Raw.baseChange R.W.aqΛ)

theorem map_proj {s t} (hf : Legal p p' f) (k : s ≤ t) (l : q ≤ s) (u : t ≤ r) :
    hf.map h ≫ p'.atlas.proj h k l u = p.atlas.proj h k l u ≫ hf.map k :=
  Atlas.Respects.map_proj (fun j => hf.respects j) h k l u

abbrev dmap (hf : Legal p p' f) : p.chart.K h ⟶ p'.chart.K h := (hf.deck h).map

lemma dmap_eq (hf : Legal p p' f) :
    hf.dmap h = (Raw.baseChange R.W.aqΛ).map (hf.map h) := hf.deck_map h

@[simp] theorem dmap_id (p : X.QPilot) : (id p).dmap h = 𝟙 _ := by
  rw [dmap_eq, map_id]
  exact CategoryTheory.Functor.map_id ..

theorem dmap_dmap (hf : Legal p p' f) (hg : Legal p' p'' g) :
    hf.dmap h ≫ hg.dmap h = (hf.comp hg).dmap h := by
  rw [dmap_eq,dmap_eq,dmap_eq,← map_map h hf hg]
  exact ((Raw.baseChange R.W.aqΛ).map_comp _ _).symm

theorem congr_dmap (hf : Legal p p' f) (e : f = f') :
    hf.dmap h = (show Legal p p' f' from e ▸ hf).dmap h := by subst f'; rfl

@[simp] theorem dmap_zero : (zero p p').dmap h = 0 := by
  rw [dmap_eq,map_zero,Functor.map_zero]

theorem dmap_add (hf : Legal p p' f) (hf' : Legal p p' f') :
    (hf.add hf').dmap h = hf.dmap h + hf'.dmap h := by
  rw [dmap_eq,dmap_eq,dmap_eq,map_add h hf hf',Functor.map_add]

theorem dmap_sum {t : I → (X ⟶ Y)} (s : Finset I) (ht : ∀ i, Legal p p' (t i)) :
    (sum s ht).dmap h = ∑ i ∈ s, (ht i).dmap h := by
  simp only [dmap_eq]
  rw [map_sum h s ht,Functor.map_sum]

theorem dmap_proj {s t} (hf : Legal p p' f) (k : s ≤ t) (l : q ≤ s) (u : t ≤ r) :
    hf.dmap h ≫ p'.chart.proj h k l u = p.chart.proj h k l u ≫ hf.dmap k :=
  Atlas.Respects.map_proj (fun j => hf.deck j) h k l u

theorem dmap_pair {g : Y ⟶ X} (hf : Legal p p' f) (hg : Legal p' p g)
    (e : f ≫ g = 𝟙 _) : hf.dmap h ≫ hg.dmap h = 𝟙 _ := by
  rw [dmap_dmap,(hf.comp hg).congr_dmap h e,dmap_id]

theorem dmap_inject {s t} (hf : Legal p p' f) (k : s ≤ t) (l : q ≤ s) (u : t ≤ r) :
    hf.dmap k ≫ p'.chart.inject h k l u = p.chart.inject h k l u ≫ hf.dmap h :=
  Atlas.Respects.map_inject (fun j => hf.deck j) h k l u

/-- Detect zero slots. -/
theorem zero_K (p : X.QPilot) (e : Limits.IsZero X) : Limits.IsZero (p.chart.K h) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← dmap_id h p, congr_dmap _ _ (Limits.IsZero.iff_id_eq_zero _ |>.mp e),
    dmap_zero]

end Legal

variable {I : Type} [Fintype I] {W : I → Calm R}

structure Lines (A : ∀ i, (W i).QPilot) (X : Calm R) where
  enter (i : I) : W i ⟶ X
  leave (i : I) : X ⟶ W i
  total : ∑ i, leave i ≫ enter i = 𝟙 _
  legal (i j : I) : Legal (A i) (A j) (enter i ≫ leave j)

namespace Lines

variable {A : ∀ i, (W i).QPilot} (L : Lines A X)

@[instance_reducible]
def raw : Atlas.Lines (fun i => (A i).atlas) X.rational where
  toLane i := (L.enter i).qdeck
  fromLane i := (L.leave i).qdeck
  total := by
    have := congrArg (qdeck R).map L.total
    simp only [Functor.map_sum, Functor.map_comp] at this
    exact this.trans ((qdeck R).map_id X)
  comp i j := by
    rw [← qdeck_comp]
    exact fun h => (L.legal _ _).respects h
  reg := X.regular
  berth h := (X.berth' (Raw.pack _) h).push _


/-- Pilot descended through a family of stars. -/
def pilot : X.QPilot where
  regular := X.regular
  read h := (L.raw.atlas (Raw.pack _)).read h
  lo h := ((L.raw.atlas (Raw.pack _)).step h).read_lo
  eq := L.raw.read_at (Raw.pack _)
  nested h k l u := ⟨_, (L.raw.atlas (Raw.pack _)).post_proj h k l u⟩

theorem legal_enter (i : I) : Legal (A i) L.pilot (L.enter i) :=
  ⟨fun h => L.raw.respects_to (Raw.pack _) i h⟩
theorem legal_leave (i : I) : Legal L.pilot (A i) (L.leave i) :=
  ⟨fun h => L.raw.respects_from (Raw.pack _) i h⟩

theorem legal_of_enter {p : Y.QPilot} {f : X ⟶ Y}
    (hf : ∀ i, Legal (A i) p (L.enter i ≫ f)) : Legal L.pilot p f := by
  rw [← Category.id_comp f, ← L.total, Preadditive.sum_comp]
  simp only [Category.assoc]
  exact Legal.sum _ (fun i => (L.legal_leave i).comp (hf i))

theorem legal_of_leave {p : Y.QPilot} {f : Y ⟶ X}
    (hf : ∀ i, Legal p (A i) (f ≫ L.leave i)) : Legal p L.pilot f := by
  rw [← Category.comp_id f, ← L.total, Preadditive.comp_sum]
  simp only [← Category.assoc]
  exact Legal.sum _ (fun i => (hf i).comp (L.legal_enter i))

end Lines
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm
