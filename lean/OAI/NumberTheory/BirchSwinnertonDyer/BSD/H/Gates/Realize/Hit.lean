module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Spectrum

@[expose] public section
noncomputable section

/-!
Extracting modes in a single chart.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize
open Filter Topology
open scoped RealInnerProductSpace

variable {A : Type} [CommRing A] {p : Prism A} {P Q : Page} {x y : A} {U V : Cell} {e : Axis}

/-- A more resolved mode, as an ultrafilter on Plane.
Every eventual open polyhedral cell has nonzero projection.
The ultrafilter need not avoid walls. -/
def Hit (p : Prism A) (P : Page) (x : A) (u : Ultrafilter Plane) :=
  ∀ U : Cell, (U : Set Plane) ∈ u → p.proj P U x ≠ 0

namespace Hit

variable {u v : Ultrafilter Plane}

lemma ne (h : Hit p P x u) : x ≠ 0 := by
  simpa using h ⊤ (show Set.univ ∈ (u : Filter Plane) from univ_mem)

lemma of_neg (h : Hit p P (-x) u) : Hit p P x u := by
  intro U hU
  simpa using h U hU

lemma of_add (h : Hit p P (x+y) u) : Hit p P x u ∨ Hit p P y u := by
  by_contra! g
  unfold Hit at g
  push Not at g
  obtain ⟨⟨U,hU,z⟩,⟨V,hV,z'⟩⟩ := g
  apply h (U ⊓ V) (inter_mem hU hV)
  rw [map_add, p.proj_zero_mono inf_le_left z, p.proj_zero_mono inf_le_right z', add_zero]

lemma of_proj (h : Hit p P (p.proj P U x) u) : Hit p P x u := by
  intro V hV z
  apply h V hV
  rw [p.proj_proj,p.proj_zero_mono inf_le_left z]

/-! Extract a mode with any prescribed family of eventual cells. -/

private lemma compact {α ι : Type} (C : ι → α → Prop)
    (h : ∀ s : Finset ι, ∃ a, ∀ i ∈ s, C i a) :
    ∃ v : Ultrafilter α, ∀ i, {a | C i a} ∈ v := by
  classical
  choose f hf using h
  refine ⟨(Ultrafilter.of atTop).map f, fun i =>
    Ultrafilter.mem_map.mpr <| Ultrafilter.of_le _ ?_⟩
  filter_upwards [eventually_finset_atTop_subset {i}] with s hs
  exact hf _ _ (hs (by simp))

private lemma combine (C : Cell → Prop)
    (t : ∃ U, C U) (i : ∀ U V, C U → C V → C (U ⊓ V))
    (s : Finset Cell) : ∃ U, C U ∧ ∀ V ∈ s, C V → U ≤ V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert V s _ ih =>
    obtain ⟨U,hU,g⟩ := ih
    by_cases a : C V
    · refine ⟨_,i V U a hU,?_⟩
      simp only [Finset.forall_mem_insert]
      exact ⟨fun _ => inf_le_left, fun _ h k => inf_le_right.trans (g _ h k)⟩
    · exact ⟨_,hU,by simpa [a]⟩

private lemma decide_tile {q : Plane} (h : U ≤ V ∨ Disjoint U V)
    (hu : q ∈ U) (hn : p.proj P U x ≠ 0) (hv : q ∈ V) : p.proj P V x ≠ 0 := by
  rcases h with h|h
  · exact fun z => hn (p.proj_zero_mono h z)
  · exact (Cell.disjoint_iff.mp h hu hv).elim

lemma extract (C : Cell → Prop)
    (t : ∃ U, C U) (i : ∀ U V, C U → C V → C (U ⊓ V))
    (nz : ∀ U, C U → p.proj P U x ≠ 0) :
    ∃ u, Hit p P x u ∧ ∀ U, C U → (U : Set Plane) ∈ u := by
  obtain ⟨u,hu⟩ := compact (fun U q => (q ∈ U → p.proj P U x ≠ 0) ∧ (C U → q ∈ U)) (by
    intro s
    obtain ⟨U,hU,g⟩ := combine C t i s
    obtain ⟨a,ha,dec⟩ := exists_tiles s
    have h : ∑ V ∈ a, p.proj P (V ⊓ U) x ≠ 0 := by
      have eq := p.proj_tiling P (ha.inter U) x
      simp only [id,top_inf_eq] at eq
      rw [eq]
      exact nz U hU
    obtain ⟨V,hV,r⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨q,qV,qU⟩ := (V ⊓ U).exists_mem (fun e => r (by simp [e]))
    exact ⟨q,fun W hW => ⟨decide_tile (dec V hV W hW) qV
      (fun z => r (p.proj_zero_mono inf_le_left z)), fun c => g _ hW c qU⟩⟩)
  refine ⟨u,fun U hU => ?_, fun U c => ?_⟩
  · obtain ⟨_,⟨r,-⟩,m⟩ := Filter.nonempty_of_mem (inter_mem (hu U) hU)
    exact r m
  · exact Filter.mem_of_superset (hu U) fun _ h => h.2 c

lemma extract_single (nz : p.proj P U x ≠ 0) :
    ∃ u, Hit p P x u ∧ (U : Set Plane) ∈ u := by
  simpa using extract (· = U) ⟨_,rfl⟩ (by simp) (by simpa using nz)

lemma switch (h : Hit p P x u) (Q : Page) :
    ∃ v, Hit p Q x v ∧ ∀ U : Cell,
      (U : Set Plane) ∈ u ∧ (∀ y, p.proj P U y = p.proj Q U y) →
      (U : Set Plane) ∈ v := by
  apply extract
  · exact ⟨⊤,(Filter.univ_mem (f := (u : Filter Plane))),by simp⟩
  · rintro U V ⟨a,b⟩ ⟨c,d⟩
    exact ⟨inter_mem a c, by simp [← p.proj_proj,b,d]⟩
  · rintro U ⟨a,b⟩; rw [← b]; exact h _ a

lemma of_mul (h : Hit p P (x*y) u) :
    ∃ w : Ultrafilter (Plane × Plane),
      Hit p P x (w.map Prod.fst) ∧ Hit p P y (w.map Prod.snd) ∧
      ∀ U : Cell, (U : Set Plane) ∈ u → {q | q.1 + q.2 ∈ U} ∈ w := by
  obtain ⟨w,hw⟩ := compact (fun U (q : Plane × Plane) =>
    (q.1 ∈ U → p.proj P U x ≠ 0) ∧ (q.2 ∈ U → p.proj P U y ≠ 0) ∧
    ((U : Set Plane) ∈ u → q.1 + q.2 ∈ U)) (by
      intro s
      obtain ⟨U,hU,g⟩ := combine (fun U => (U : Set Plane) ∈ u)
        ⟨⊤,Filter.univ_mem (f := (u : Filter Plane))⟩ (fun _ _ => inter_mem) s
      obtain ⟨a,ha,dec⟩ := exists_tiles s
      have t (z) : ∑ V ∈ a, p.proj P V z = z := by simpa using p.proj_tiling P ha z
      have b := h U hU
      rw [← t x, ← t y, Finset.sum_mul,map_sum] at b
      obtain ⟨V,hV,b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
      rw [Finset.mul_sum,map_sum] at b
      obtain ⟨W,hW,b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
      obtain ⟨q,qV,r,rW,qr⟩ := p.mul_support (p.proj_idem ..) (p.proj_idem ..) b
      refine ⟨(q,r),fun T hT => ⟨?_,?_, fun e => g _ hT e qr⟩⟩
      · exact decide_tile (dec V hV T hT) qV fun z => b (by simp [z])
      · exact decide_tile (dec W hW T hT) rW fun z => b (by simp [z]))
  refine ⟨w, fun U hU => ?_, fun U hU => ?_, fun U hU => ?_⟩
  · obtain ⟨_,⟨r,-⟩,m⟩ := Filter.nonempty_of_mem (inter_mem (hw U) (Ultrafilter.mem_map.mp hU))
    exact r m
  · obtain ⟨_,⟨-,r,-⟩,m⟩ := Filter.nonempty_of_mem (inter_mem (hw U) (Ultrafilter.mem_map.mp hU))
    exact r m
  · exact Filter.mem_of_superset (hw U) fun _ h => h.2.2 hU

end Hit

/-- Read a single mark. -/
def mark (u : Ultrafilter Plane) (d : Plane) : EReal :=
  (u.map fun q => (⟪d,q⟫ : EReal)).lim

namespace mark

lemma tendsto (u : Ultrafilter Plane) (d) :
    Tendsto (fun q => (⟪d,q⟫ : EReal)) u (𝓝 (mark u d)) :=
  Ultrafilter.le_nhds_lim (u.map _)

@[simp] lemma neg (u : Ultrafilter Plane) (d) : mark u (-d) = -mark u d := by
  refine tendsto_nhds_unique (tendsto ..) ?_
  simpa only [inner_neg_left,EReal.coe_neg] using (tendsto u d).neg

variable {u v : Ultrafilter Plane} {d : Plane} {b : ℝ}

lemma cut_mem (hb : b ≠ 0) (h : mark u d < b) :
    (Cell.cut d b : Set Plane) ∈ u := by
  have g := (tendsto u d).eventually (gt_mem_nhds h)
  exact Filter.mem_of_superset g fun _ e =>
    (Cell.mem_cut hb).mpr (EReal.coe_lt_coe_iff.mp e)

lemma cut_bound (hb : b ≠ 0) (h : (Cell.cut d b : Set Plane) ∈ u) :
    mark u d ≤ b :=
  le_of_tendsto (tendsto ..) <| Filter.mem_of_superset h fun _ e =>
    EReal.coe_le_coe_iff.mpr ((Cell.mem_cut hb).mp e).le

lemma cut_eq
    (h : ∀ x : Plane, x = d ∨ x = -d → ∀ b : ℝ,
      (Cell.cut x b : Set Plane) ∈ u → (Cell.cut x b : Set Plane) ∈ v) :
    mark v d = mark u d := by
  have g (x : Plane) (hx : x = d ∨ x = -d) : mark v x ≤ mark u x := by
    by_contra! e
    obtain ⟨a,ha,ga⟩ := EReal.exists_between_coe_real e
    by_cases nz : a ≠ 0
    · exact ga.not_ge (cut_bound nz (h x hx a (cut_mem nz ha)))
    · obtain ⟨b,hb,gb⟩ := EReal.exists_between_coe_real ga
      have b0 : b ≠ 0 := by simpa [not_ne_iff.mp nz] using (EReal.coe_lt_coe_iff.mp hb).ne'
      exact gb.not_ge (cut_bound b0 (h x hx b (cut_mem b0 (ha.trans hb))))
  exact le_antisymm (g d (.inl rfl)) (by simpa using g _ (.inr rfl))

private lemma add_tendsto {α : Type} {l : Filter α} {x y : EReal} {f g : α → EReal}
    (h : Tendsto f l (𝓝 x)) (k : Tendsto g l (𝓝 y))
    (e : x ≠ ⊤ ∨ y ≠ ⊥) (d : x ≠ ⊥ ∨ y ≠ ⊤) :
    Tendsto (fun q => f q + g q) l (𝓝 (x+y)) :=
  Tendsto.comp (EReal.continuousAt_add (p := (x,y)) e d) (h.prodMk_nhds k)

private lemma map_tendsto {α : Type} (w : Ultrafilter α) (f : α → Plane) (d) :
    Tendsto (fun q => (⟪d,f q⟫ : EReal)) w (𝓝 (mark (w.map f) d)) :=
  tendsto_map'_iff.mp (tendsto (w.map f) d)

lemma sum {w : Ultrafilter (Plane × Plane)}
    (h : ∀ U : Cell, (U : Set Plane) ∈ u → {q | q.1 + q.2 ∈ U} ∈ w)
    (a : mark (w.map Prod.fst) d ≠ ⊥)
    (b : mark (w.map Prod.snd) d ≠ ⊥) :
    mark u d = mark (w.map Prod.fst) d + mark (w.map Prod.snd) d := by
  have : mark (w.map fun q => q.1 + q.2) d = mark u d :=
    cut_eq fun _ _ _ m => Ultrafilter.mem_map.mpr (h _ m)
  rw [← this]
  refine tendsto_nhds_unique (map_tendsto ..) ?_
  simp only [inner_add_right,EReal.coe_add]
  exact add_tendsto (map_tendsto ..) (map_tendsto ..) (.inr b) (.inl a)

lemma affine (e : Plane) (a : ℝ) (h : mark u d = b) :
    mark u (a • d + e) = ((a*b : ℝ) : EReal) + mark u e := by
  refine tendsto_nhds_unique (tendsto ..) ?_
  simp only [inner_add_left,real_inner_smul_left,EReal.coe_add]
  refine add_tendsto ?_ (tendsto ..) (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul])
  exact EReal.tendsto_coe.mpr <| Tendsto.const_mul a <| EReal.tendsto_coe.mp (h ▸ tendsto ..)

end mark

namespace Hit

variable {u : Ultrafilter Plane} {d : Plane} {b : ℝ}

lemma cut_zero (h : Hit p P x u) (hb : b ≠ 0) (z : p.proj P (.cut d b) x = 0) :
    (b : EReal) ≤ mark u d := by
  by_contra! e
  exact h _ (mark.cut_mem hb e) z

lemma cone_lower (h : Hit p P x u) (z : ∀ t < 0, p.proj P (.cut d t) x = 0) :
    0 ≤ mark u d := by
  by_contra! e
  obtain ⟨a,ha,ga⟩ := EReal.exists_between_coe_real e
  have a0 : a < 0 := by exact_mod_cast ga
  exact ha.not_ge (h.cut_zero a0.ne (z a a0))

lemma of_cut (h : Hit p P (p.proj P (.cut d b) x) u) (hb : b ≠ 0) :
    mark u d ≤ b := by
  simpa using h.cut_zero (neg_ne_zero.mpr hb)
    (p.proj_disjoint (Cell.disjoint_cut d hb).symm ..)

lemma of_one (h : Hit p P 1 u) (d) : mark u d = 0 := by
  have g (d) : 0 ≤ mark u d := h.cone_lower fun t ht =>
    p.proj_one_eq_zero (by rw [Cell.mem_cut ht.ne,inner_zero_right]; exact ht.not_gt) _
  exact le_antisymm (by simpa using g (-d)) (g d)

lemma turn (h : Hit p P x u) (Q : Page) :
    ∃ v, Hit p Q x v ∧ ∀ d, P.place d = Q.place d → P.place (-d) = Q.place (-d) →
      mark v d = mark u d := by
  obtain ⟨v,g,k⟩ := h.switch Q
  refine ⟨v,g,fun d a b => mark.cut_eq ?_⟩
  rintro _ (rfl|rfl) _ m
  · exact k _ ⟨m,p.proj_cut_eq a b _⟩
  · exact k _ ⟨m,p.proj_cut_eq b (by simpa) _⟩

end Hit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize
