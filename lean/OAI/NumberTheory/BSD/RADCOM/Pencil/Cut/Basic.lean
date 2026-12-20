module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs

/-!
# Elementary operations on cuts of a pencil module

Most properties here do not require ambient module laws.
For interactions with pencil exactness see subsequent files.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet Arr

variable {T : Tower} {C : Sheet} {F G : Pen T C} {X Y : HMat ℕ → C.Cut}
  {D : Set (HMat ℕ)} {u v d : HMat ℕ} {s t : T.A}

lemma Stable.maps (h : F.Stable X) (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hs : s ∈ T.H (v-u)) {x} (hx : x ∈ X u) : F.map u v s x ∈ X v :=
  map_le_iff.mp (h.action hu hv hs) x hx

lemma detect_iff :
    F.Detect X u v s t ↔
    ∀ x ∈ (F.obj u).full, F.map u v s x ∈ X v → F.map u v t x ∈ X v → x ∈ X u := by
  simp only [Detect, Cut.le_def, Cut.mem_inf, mem_comap, src_map]
  exact ⟨fun h _ hx hs ht => h ⟨⟨hx, hs⟩, hx, ht⟩, fun h _ hx => h _ hx.1.1 hx.1.2 hx.2.2⟩

lemma generate_iff :
    F.Generate X u v s t ↔
    ∀ z ∈ X v, ∃ x ∈ X u, ∃ y ∈ X u, F.map u v s x + F.map u v t y = z := by
  constructor
  · intro h z hz
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := Cut.mem_sup.mp (h hz)
    exact ⟨x, hx, y, hy, hxy⟩
  · intro h z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := h z hz
    exact Cut.add_mem_sup (mem_map_of_mem _ hx) (mem_map_of_mem _ hy)

lemma Detect.mem_iff (h : F.Detect X u v s t) (hX : F.Stable X)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u))
    {x} (hx : x ∈ (F.obj u).full) :
    x ∈ X u ↔ F.map u v s x ∈ X v ∧ F.map u v t x ∈ X v :=
  ⟨fun hz => ⟨hX.maps hu hv hs hz, hX.maps hu hv ht hz⟩,
    fun hz => detect_iff.mp h x hx hz.1 hz.2⟩

lemma stable_bot (F : Pen T C) : F.Stable ⊥ where
  le _ := bot_le
  action _ _ _ := (map_bot _).le

lemma stable_full (F : Pen T C) : F.Stable F.full where
  le _ := le_rfl
  action _ _ _ := map_le_iff.mpr fun _ _ => (F.map_on ..).apply_mem _

lemma detect_full : F.Detect F.full u v s t :=
  detect_iff.mpr fun _ h _ _ => h

lemma generate_bot : F.Generate ⊥ u v s t := bot_le

lemma lexCut_full (F : Pen T C) : F.LexCut F.full where
  toStable := F.stable_full
  detect _ _ _ _ := detect_full

lemma LexCut.flatCut_bot (h : F.LexCut ⊥) : F.FlatCut ⊥ where
  toLexCut := h
  generate _ _ _ _ _ := generate_bot

lemma Stable.inf (hX : F.Stable X) (hY : F.Stable Y) : F.Stable (X ⊓ Y) where
  le hu := inf_le_left.trans (hX.le hu)
  action hu hv hs := map_le_iff.mpr fun _ hx =>
    ⟨hX.maps hu hv hs hx.1, hY.maps hu hv hs hx.2⟩

lemma Detect.inf (hX : F.Detect X u v s t) (hY : F.Detect Y u v s t) :
    F.Detect (X ⊓ Y) u v s t :=
  detect_iff.mpr fun _ hx hs ht =>
    ⟨detect_iff.mp hX _ hx hs.1 ht.1, detect_iff.mp hY _ hx hs.2 ht.2⟩

lemma LexCut.inf (hX : F.LexCut X) (hY : F.LexCut Y) : F.LexCut (X ⊓ Y) where
  toStable := hX.toStable.inf hY.toStable
  detect hu hv hd hp := (hX.detect hu hv hd hp).inf (hY.detect hu hv hd hp)

lemma Stable.sup (hX : F.Stable X) (hY : F.Stable Y) : F.Stable (X ⊔ Y) where
  le hu := sup_le (hX.le hu) (hY.le hu)
  action hu hv hs :=
    (Arr.map_sup _ _ _).le.trans (sup_le_sup (hX.action hu hv hs) (hY.action hu hv hs))

lemma Generate.sup (hX : F.Generate X u v s t) (hY : F.Generate Y u v s t) :
    F.Generate (X ⊔ Y) u v s t := by
  unfold Generate at *
  exact sup_le
    (hX.trans (sup_le_sup (Arr.map_mono _ le_sup_left) (Arr.map_mono _ le_sup_left)))
    (hY.trans (sup_le_sup (Arr.map_mono _ le_sup_right) (Arr.map_mono _ le_sup_right)))

lemma Stable.over (h : F.Stable X) (hD : D ⊆ F.dom) : (F.over D).Stable X where
  le hu := h.le (hD hu)
  action hu hv := h.action (hD hu) (hD hv)

lemma LexCut.over (h : F.LexCut X) (hD : D ⊆ F.dom) : (F.over D).LexCut X where
  toStable := h.toStable.over hD
  detect hu hv := h.detect (hD hu) (hD hv)

lemma FlatCut.over (h : F.FlatCut X) (hD : D ⊆ F.dom) : (F.over D).FlatCut X where
  toLexCut := h.toLexCut.over hD
  generate hu hv hw := h.generate (hD hu) (hD hv) (hD hw)

lemma Stable.congr (h : F.Stable X) (he : Set.EqOn X Y F.dom) : F.Stable Y where
  le hu := by rw [← he hu]; exact h.le hu
  action hu hv hs := by rw [← he hu, ← he hv]; exact h.action hu hv hs

lemma LexCut.congr (h : F.LexCut X) (he : Set.EqOn X Y F.dom) : F.LexCut Y where
  toStable := h.toStable.congr he
  detect hu hv hd hp := by
    unfold Detect
    rw [← he hu, ← he hv]
    exact h.detect hu hv hd hp

lemma FlatCut.congr (h : F.FlatCut X) (he : Set.EqOn X Y F.dom) : F.FlatCut Y where
  toLexCut := h.toLexCut.congr he
  generate hu hv hw hd hp := by
    unfold Generate
    rw [← he hv, ← he hw]
    exact h.generate hu hv hw hd hp

lemma Stable.change (h : F.Stable X) (hg : G.dom ⊆ F.dom)
    (he : F.EqOn G G.dom) : G.Stable X where
  le hu := by rw [← he.obj hu]; exact h.le (hg hu)
  action hu hv hs := by rw [← he.map hu hv hs]; exact h.action (hg hu) (hg hv) hs

private lemma diffmem {s : T.A} (u) (hs : s ∈ T.H d) : s ∈ T.H (u+d-u) := by
  rwa [add_sub_cancel_left]

lemma LexCut.change (h : F.LexCut X) (hg : G.dom ⊆ F.dom)
    (he : F.EqOn G G.dom) : G.LexCut X where
  toStable := h.toStable.change hg he
  detect hu hv hd hp := by
    unfold Detect
    rw [← he.map hu hv (diffmem _ hp.left), ← he.map hu hv (diffmem _ hp.right)]
    exact h.detect (hg hu) (hg hv) hd hp

lemma FlatCut.change (h : F.FlatCut X) (hg : G.dom ⊆ F.dom)
    (he : F.EqOn G G.dom) : G.FlatCut X where
  toLexCut := h.toLexCut.change hg he
  generate hu hv hw hd hp := by
    unfold Generate
    rw [← he.map hv hw (diffmem _ hp.left), ← he.map hv hw (diffmem _ hp.right)]
    exact h.generate (hg hu) (hg hv) (hg hw) hd hp

variable {a : HMat ℕ → C.Arr}

private lemma comap_el (ha : F.HomOn G a D) (hu : u ∈ D) (hv : v ∈ D)
    (hs : s ∈ T.H (v-u)) (x : C.El) :
    a v (F.map u v s x) = G.map u v s (a u x) :=
  congr_apply (ha.natural hu hv hs).symm _

lemma Stable.comap (h : G.Stable Y) (hD : F.dom ⊆ G.dom)
    (ha : F.HomOn G a F.dom) : F.Stable (fun u => (a u).comap (Y u)) where
  le hu := (ha.on hu).src ▸ comap_le_full _ _
  action hu hv hs := map_le_iff.mpr fun x hx =>
    mem_comap.mpr
      ⟨by rw [(ha.on hv).src]; exact (F.map_on ..).apply_mem _,
       by rw [comap_el ha hu hv hs]; exact h.maps (hD hu) (hD hv) hs hx.2⟩

lemma Stable.map (h : F.Stable X) (hD : G.dom ⊆ F.dom)
    (ha : F.HomOn G a G.dom) : G.Stable (fun u => (a u).map (X u)) where
  le hu := (ha.on hu).tgt ▸ map_le_full _ _
  action hu hv hs := by
    rw [← map_comp, ha.natural hu hv hs, map_comp]
    exact Arr.map_mono _ (h.action (hD hu) (hD hv) hs)

lemma Detect.comap (h : G.Detect Y u v s t) (ha : F.HomOn G a D)
    (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u)) :
    F.Detect (fun w => (a w).comap (Y w)) u v s t := by
  apply detect_iff.mpr
  intro x hx h₁ h₂
  apply mem_comap.mpr
  rw [(ha.on hu).src]
  refine ⟨hx, detect_iff.mp h _ ((ha.on hu).apply_mem _) ?_ ?_⟩
  · rw [← comap_el ha hu hv hs]; exact h₁.2
  · rw [← comap_el ha hu hv ht]; exact h₂.2

lemma LexCut.comap (h : G.LexCut Y) (hD : F.dom ⊆ G.dom)
    (ha : F.HomOn G a F.dom) : F.LexCut (fun u => (a u).comap (Y u)) where
  toStable := h.toStable.comap hD ha
  detect hu hv hd hp :=
    (h.detect (hD hu) (hD hv) hd hp).comap ha hu hv (diffmem _ hp.left) (diffmem _ hp.right)

lemma Generate.map (h : F.Generate X u v s t) (ha : F.HomOn G a D)
    (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u)) :
    G.Generate (fun w => (a w).map (X w)) u v s t := by
  unfold Generate
  rw [← map_comp, ← map_comp, ha.natural hu hv hs, ha.natural hu hv ht,
    map_comp, map_comp, ← Arr.map_sup]
  exact Arr.map_mono _ h

lemma Detect.map_iso (h : F.Detect X u v s t) (ha : F.IsoOn G a D)
    (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u)) :
    G.Detect (fun w => (a w).map (X w)) u v s t := by
  apply detect_iff.mpr
  intro y hy hy₁ hy₂
  rw [← (ha.on hu).tgt] at hy
  obtain ⟨x, hx, rfl⟩ := (ha.isIso hu).epi.surj hy
  rw [(ha.on hu).src] at hx
  apply mem_map_of_mem
  apply detect_iff.mp h _ hx
  · rw [← (ha.isIso hv).mono.apply_mem_map_iff, comap_el ha.toHomOn hu hv hs]
    · exact hy₁
    · rw [(ha.on hv).src]; exact (F.map_on ..).apply_mem _
  · rw [← (ha.isIso hv).mono.apply_mem_map_iff, comap_el ha.toHomOn hu hv ht]
    · exact hy₂
    · rw [(ha.on hv).src]; exact (F.map_on ..).apply_mem _

lemma LexCut.map_iso (h : F.LexCut X) (hD : G.dom ⊆ F.dom)
    (ha : F.IsoOn G a G.dom) : G.LexCut (fun u => (a u).map (X u)) where
  toStable := h.toStable.map hD ha.toHomOn
  detect hu hv hd hp :=
    (h.detect (hD hu) (hD hv) hd hp).map_iso ha hu hv (diffmem _ hp.left) (diffmem _ hp.right)

lemma Generate.comap_of_le (h : G.Generate Y u v s t) (ha : F.HomOn G a D)
    (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u))
    (hm : (a v).Mono) (hy : Y u ≤ (a u).im) :
    F.Generate (fun w => (a w).comap (Y w)) u v s t := by
  unfold Generate
  rw [← hm.map_le_map_iff (comap_le_full ..), map_comap, Arr.map_sup,
    ← map_comp, ← map_comp, ← ha.natural hu hv hs, ← ha.natural hu hv ht,
    map_comp, map_comp, map_comap_of_le hy]
  exact inf_le_right.trans h

lemma FlatCut.map_iso (h : F.FlatCut X) (hD : G.dom ⊆ F.dom)
    (ha : F.IsoOn G a G.dom) : G.FlatCut (fun u => (a u).map (X u)) where
  toLexCut := h.toLexCut.map_iso hD ha
  generate hu hv hw hd hp :=
    (h.generate (hD hu) (hD hv) (hD hw) hd hp).map ha.toHomOn hv hw
      (diffmem _ hp.left) (diffmem _ hp.right)

lemma FlatCut.comap_of_le (h : G.FlatCut Y) (hD : F.dom ⊆ G.dom)
    (ha : F.HomOn G a F.dom) (hm : ∀ u ∈ F.dom, (a u).Mono)
    (hy : ∀ u ∈ F.dom, Y u ≤ (a u).im) :
    F.FlatCut (fun u => (a u).comap (Y u)) where
  toLexCut := h.toLexCut.comap hD ha
  generate hu hv hw hd hp :=
    (h.generate (hD hu) (hD hv) (hD hw) hd hp).comap_of_le ha hv hw
      (diffmem _ hp.left) (diffmem _ hp.right) (hm _ hw) (hy _ hv)

lemma FlatCut.comap_iso (h : G.FlatCut Y) (hD : F.dom ⊆ G.dom)
    (ha : F.IsoOn G a F.dom) : F.FlatCut (fun u => (a u).comap (Y u)) :=
  h.comap_of_le hD ha.toHomOn (fun _ hu => (ha.isIso hu).mono) fun _ hu => by
    rw [(ha.isIso hu).epi.im, (ha.on hu).tgt]; exact h.le (hD hu)

lemma Lex.toSeparated (h : F.Lex) : F.Separated where
  toDomain := h.toDomain
  map_one := h.map_one
  map_add := h.map_add
  map_comp := h.map_comp
  mono hu ho hd hp := (h.lexAt hu ho hd hp).mono

lemma RawFlatCut.toRawLexCut (h : F.RawFlatCut X) : F.RawLexCut X where
  toStable := h.toStable
  axes hi := by
    obtain ⟨q,s,t,hq,hp,hx⟩ := h.axes hi
    exact ⟨q,s,t,hq,hp,fun u hu => (hx u hu).1⟩

section Slice

variable (S : Finset ℕ) (b : HMat ℕ)

lemma Stable.slice (h : F.Stable X) :
    (F.slice S b).Stable (fun u => X (u+b)) where
  le hu := h.le hu.2
  action hu hv hs := h.action hu.2 hv.2 (by rwa [add_sub_add_right_eq_sub])

lemma LexCut.slice (h : F.LexCut X) :
    (F.slice S b).LexCut (fun u => X (u+b)) where
  toStable := h.toStable.slice ..
  detect {u d s t} hu hv hd hp := by
    change F.Detect X (u+b) (u+d+b) s t
    rw [add_right_comm]
    exact h.detect hu.2 (by rw [add_right_comm]; exact hv.2) hd hp

lemma FlatCut.slice (h : F.FlatCut X) :
    (F.slice S b).FlatCut (fun u => X (u+b)) where
  toLexCut := h.toLexCut.slice ..
  generate {u d s t} hu hv hw hd hp := by
    change F.Generate X (u+d+b) (u+d+d+b) s t
    rw [add_right_comm (u+d) d b, add_right_comm u d b]
    exact h.generate hu.2 (by rw [add_right_comm]; exact hv.2)
      (by rw [add_right_comm u b d, add_right_comm (u+d) b d]; exact hw.2) hd hp

end Slice

lemma closeCut_char (U : C.Cut)
    (h : ∀ x, x ∈ U ↔ x ∈ (F.obj u).full ∧
      ∀ v ∈ D, ∀ s ∈ T.H (v-u), F.map u v s x ∈ X v) :
    F.closeCut D X u = U := by
  have ex : ∃ Y : C.Cut, ∀ x, x ∈ Y ↔ x ∈ (F.obj u).full ∧
      ∀ v ∈ D, ∀ s ∈ T.H (v-u), F.map u v s x ∈ X v := ⟨U, h⟩
  exact Cut.ext fun x => (Classical.epsilon_spec ex x).trans (h x).symm

lemma Stable.closeCut_apply [T.BasicLaws] (h : (F.over D).Stable X)
    (hF : F.Act) (hD : D ⊆ F.dom) (hu : u ∈ D) : F.closeCut D X u = X u := by
  apply closeCut_char
  intro x
  constructor
  · exact fun hx => ⟨h.le hu hx, fun _ hv _ hs => h.maps hu hv hs hx⟩
  · rintro ⟨hx, htest⟩
    have hz := htest u hu 1 (by rw [sub_self, Tower.H_zero, Submodule.mem_one]; exact ⟨1, map_one _⟩)
    rwa [hF.map_one (hD hu), Ob.id_apply hx] at hz

end OAI.NumberTheory.BSD.RADCOM.Pen
