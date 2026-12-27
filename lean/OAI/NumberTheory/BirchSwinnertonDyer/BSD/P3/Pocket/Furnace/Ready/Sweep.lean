module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Fold

/-!
# Pocket: sweeping the state filtration

MS single-state comparisons, including the natural discrepancy.

To use the state filtration, we sweep literally on representatives:
to lift to a new stage, successively match more readings. We need
surjectivity on the relative cell (for easy moves); or compute with
exactly the discrepancy at the one exceptional state (for hard moves).

* `easy_drop`, `easy_kernel`: epic with kernel identified via the row.
* `hard_drop`, `hard_cokernel`: for enlarged overlap, monic with
  discrepancy identified via the row. Compute discrepancy
  (MS: actual minus prescribed) on representatives already adjusted
  to have prior readings zero: now simply read the new overlap!
  The criterion for vanishing even works with only *ancestors* zero
  (earlier and packed inside); useful to check naturality.
* `identify`: how to see isomorphism *as diagrams*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
  {I P κ : Type*} [LinearOrder I] [Preorder P] [LinearOrder κ]
  {V : Finset ℝ} {E : Faces V ⥤ C}
  {S : Type*} [AddCommGroup S] [Module (R C) S]
  {k : Kit I P} {r : Rack I P κ}
  {F : Furnace E S k r} (h : F.Ready) {m : Finset ℝ}

variable {p q : k.Stage m} {a : I}

section Sweep
variable {s : Faces V}

lemma tone_other (le : p ≤ q) (step : k.easy a p q ∨ k.hard a p q)
    {b} (ne : b ≠ a) (o) (x) :
    h.tone q s b o x = 0 ↔ h.tone p s b o x = 0 := by
  rw [tone_zero,tone_zero]
  exact forall_congr' fun hs => by rw [(h.moves le s hs).other a step b ne o]

lemma easy_view (le : p ≤ q) (step : k.easy a p q)
    {x} (hx : h.view p a true s x = 0) :
    ∃ y, h.view q a true s y = 0 ∧ h.view p a false s y = h.view p a false s x := by
  by_cases hs : m ⊆ s.val
  · obtain ⟨y,hy,d⟩ := (h.moves le s hs).easy a step x ((h.view_zero ..).mp hx hs)
    exact ⟨y,(h.view_zero ..).mpr fun _ => hy,sub_eq_zero.mp (by
      rw [← map_sub, view_zero]
      exact fun _ => d)⟩
  · exact ⟨x,(h.view_zero ..).mpr fun he => (hs he).elim,rfl⟩

/-- Lift solution readings at p to q, through a desired state prefix W.
If readings were zero on an initial segment they can be taken zero
there even in q. `fixA` is a single-state lifting condition in case the
changed state a must be crossed: for the current residual (which is
zero in the overlap at p), lift the a-value to an overlap-zero
element for q. -/
lemma sweep [Fintype I] (le : p ≤ q) (step : k.easy a p q ∨ k.hard a p q)
    (x) (hx : x ∈ pool F p s) (W : I → Prop) (closed : ∀ b, W b → ∀ c < b, W c)
    (fixA : W a → ∀ y ∈ pool F q s,
      (∀ b < a, h.tone p s b false (x-y) = 0) → h.tone p s a true (x-y) = 0 →
      ∃ z, h.view q a true s z = 0 ∧ h.view p a false s z = h.tone p s a false (x-y)) :
    ∃ y ∈ pool F q s, ∀ b, W b →
      h.tone p s b false y = h.tone p s b false x ∧
        ((∀ c ≤ b, h.tone p s c false x = 0) → h.tone q s b false y = 0) := by
  classical
  suffices ∀ t : Finset I, (∀ b ∈ t, W b) → (∀ b ∈ t, ∀ c < b, c ∈ t) →
      ∃ y ∈ pool F q s, ∀ b ∈ t,
        h.tone p s b false y = h.tone p s b false x ∧
          ((∀ c ≤ b, h.tone p s c false x = 0) → h.tone q s b false y = 0) by
    simpa using this (Finset.univ.filter W) (by simp) (by simpa)
  intro t
  induction t using Finset.induction_on_max with
  | empty => exact fun _ _ => ⟨0,Submodule.zero_mem _,by simp⟩
  | insert b t last ih =>
    intro w low
    simp only [Finset.forall_mem_insert] at *
    by_cases zero : ∀ c ≤ b, h.tone p s c false x = 0
    · exact ⟨0,Submodule.zero_mem _,⟨by rw [map_zero,zero b le_rfl],fun _ => map_zero _⟩,
        fun c hc => ⟨by rw [map_zero,zero c (last c hc).le],fun _ => map_zero _⟩⟩
    have prior c (l : c < b) : c ∈ t := (Finset.mem_insert.mp (low.1 c l)).resolve_left l.ne
    obtain ⟨y,hy,ok⟩ := ih w.2 fun c hc d lt => prior d (lt.trans (last c hc))
    have hr := (pool F p s).sub_mem hx (h.smaller le s hy)
    have hb c (l : c < b) : h.tone p s c false (x-y) = 0 := by
      rw [map_sub,(ok c (prior c l)).1,sub_self]
    have obs := h.ancestor p b hr (fun c l _ => hb c l)
    obtain ⟨z,hz,fit⟩ : ∃ z, h.view q b true s z = 0 ∧
        h.view p b false s z = h.tone p s b false (x-y) := by
      by_cases ne : b = a
      · subst b
        exact fixA w.1 y hy hb obs
      · exact ⟨F.atCell b s (x-y),(h.tone_other le step ne true _).mpr obs,rfl⟩
    obtain ⟨v,hv,prev,e⟩ := h.give q b z hz
    refine ⟨v+y,(pool F q s).add_mem hv hy,⟨?_,fun bad => (zero bad).elim⟩,fun c hc => ?_⟩
    · rw [map_add,← h.tone_drop le _ _ _ v,e,view_drop,fit,map_sub,sub_add_cancel]
    · rw [map_add,map_add, ← h.tone_drop le _ _ _ v,prev c (last c hc),map_zero,zero_add,zero_add]
      exact ok c hc

/-- Criterion identifying a discrepancy diagram B with a subobject H of
a row. The same allowed representatives read both and have the same
zero test. Naturality on the row's support. -/
lemma identify {B T H : Faces V ⥤ C} {i : B ⟶ T}
    {π : ∀ s, pool F p s →ₗ[R C] El (T.obj s)}
    (ok : ∀ s, Submodule (R C) (pool F p s))
    (src : ∀ s, Hits (i.app s) (π s) (· ∈ ok s))
    (act : ∀ {s t} (f : s ⟶ t) x, ap (T.map f) (π s x) = π t (Submodule.inclusion (h.upward p f) x))
    {o} (j : H ⟶ h.row q a o) [Mono j]
    (inside : ∀ s (x : pool F p s), x ∈ ok s →
      ∃ y, ap (j.app s) y = h.tone q s a o x.val)
    (onto : ∀ s y, ∃ x : pool F p s, x ∈ ok s ∧ h.tone q s a o x.val = ap (j.app s) y)
    (test : ∀ s x, x ∈ ok s → (π s x = 0 ↔ h.tone q s a o x.val = 0))
    (nat : ∀ {s t} (f : s ⟶ t), On F m a s → ∀ x ∈ ok s,
      Submodule.inclusion (h.upward p f) x ∈ ok t ∧
      ap ((h.row q a o).map f) (h.tone q s a o x.val) = h.tone q t a o x.val) :
    Nonempty (B ≅ H) := by
  let tooth (s : Faces V) : Tooth C (pool F p s) :=
    ⟨True,_,_,j.app s,(h.tone q s a o).comp (pool F p s).subtype⟩
  refine Matches.iso (matches_of_hits tooth H.map src
    (fun s _ => ⟨inferInstanceAs (Mono (j.app s)),inside s,onto s⟩) ?_ ?_)
  · exact fun s x hx => (test s x hx).trans
      ⟨fun e _ => e,fun e => e trivial⟩
  · intro s t f _ _ nz x hx
    have hs : On F m a s := by
      by_contra bad
      exact nz ((h.row_off q a o s bad).of_mono (j.app s))
    obtain ⟨ht,r⟩ := nat f hs x hx
    refine ⟨_,ht,act f x,?_⟩
    change ∀ y, ap (j.app s) y = h.tone q s a o x.val →
      ap (j.app t) (ap (H.map f) y) = h.tone q t a o x.val
    intro y hy
    rw [← ap_comp,j.naturality,ap_comp,hy,r]

end Sweep

section Easy

lemma easy_L (le : p ≤ q) (step : k.easy a p q) : Epi (h.Ldrop le a) := by
  rw [NatTrans.epi_iff_epi_app]
  intro s
  rw [FM.epi_iff_surjective]
  intro y
  obtain ⟨x,hx⟩ := h.view_onto p a false s (ap ((h.inc p a).app s) y)
  obtain ⟨z,hz,d⟩ := h.easy_view le step (s := s) (x := x) (by
    rw [← view_trim,hx,← ap_comp,((h.row_ses p a).app s).zero,ap_zero])
  rw [← view_trim] at hz
  obtain ⟨u,hu⟩ := (((h.row_ses q a).app s).el _).mp hz
  refine ⟨u,injective_ap ((h.inc p a).app s) ?_⟩
  rw [← ap_comp, ← NatTrans.comp_app,Ldrop_inc,NatTrans.comp_app,ap_comp,
    hu,view_drop,d,hx]

variable [Fintype I]

private lemma pass (le : p ≤ q) (step : k.easy a p q)
    (s x) (hx : x ∈ pool F p s) :
    ∃ y ∈ pool F q s, ∀ b, h.tone p s b false y = h.tone p s b false x ∧
      ((∀ c ≤ b, h.tone p s c false x = 0) → h.tone q s b false y = 0) := by
  simpa only [true_implies] using
    h.sweep le (.inl step) x hx (fun _ => True) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ obs => h.easy_view le step obs)

/-- Easy move: the transition is epic. -/
lemma easy_drop (le : p ≤ q) (step : k.easy a p q) : Epi (h.drop le) := by
  rw [NatTrans.epi_iff_epi_app]
  intro s
  rw [FM.epi_iff_surjective]
  intro z
  obtain ⟨x,rfl⟩ := h.see_onto p s z
  obtain ⟨y,hy,d⟩ := pass h le step s x.val x.prop
  exact ⟨h.see q s ⟨y,hy⟩,by rw [see_drop,see_eq]; exact fun b => (d b).1⟩

/-- Identification of the kernel, via the changed state reading. -/
lemma easy_kernel (le : p ≤ q) (step : k.easy a p q) :
    Nonempty (kernel (h.drop le) ≅ kernel (h.Ldrop le a)) := by
  have := h.easy_L le step
  have := h.easy_drop le step
  let j := kernel.ι (h.Ldrop le a)
  have e := IsSES.kernel (h.Ldrop le a)
  let ok s := LinearMap.ker ((ap ((h.drop le).app s)).comp (h.see q s))
  have eq s x : x ∈ ok s ↔ ∀ b, h.tone p s b false x.val = 0 := by
    change ap ((h.drop le).app s) (h.see q s x) = 0 ↔ _
    rw [see_drop,see_zero]
  have other s x (hx : x ∈ ok s) b (ne : b ≠ a) :
      h.tone q s b false x.val = 0 :=
    (h.tone_other le (.inl step) ne _ _).mpr ((eq _ _).mp hx b)
  have shift s y : ap ((h.inc p a).app s) (ap ((h.Ldrop le a).app s) y) =
      ap ((h.rowDrop le a false).app s) (ap ((h.inc q a).app s) y) := by
    rw [← ap_comp, ← NatTrans.comp_app,Ldrop_inc,NatTrans.comp_app,ap_comp]
  refine h.identify ok
    (fun s => Hits.of_ses ((IsSES.kernel (h.drop le)).app s) (h.see_onto q s) fun _ => Iff.rfl)
    (fun f => h.see_map q f) (j ≫ h.inc q a) ?_ ?_ ?_ ?_
  · intro s x hx
    have obs := h.ancestor q a x.prop (fun b l _ => other s x hx b l.ne)
    rw [← tone_trim] at obs
    obtain ⟨y,hy⟩ := (((h.row_ses q a).app s).el _).mp obs
    obtain ⟨z,hz⟩ := ((e.app s).el y).mp (by
      rw [← ap_eq_zero ((h.inc p a).app s),shift,hy,tone_drop]
      exact (eq _ _).mp hx a)
    change ap (j.app s) z = y at hz
    exact ⟨z,by rw [NatTrans.comp_app,ap_comp,hz,hy]⟩
  · intro s z
    -- Start by prescribing z in q at prior-zero.
    obtain ⟨u,hu,fit⟩ := (h.chord_ready q s a (Finset.mem_univ _) trivial).onto (ap (j.app s) z)
    change h.tone q s a false u.val = ap ((h.inc q a).app s) _ at fit
    -- Old readings vanish through a.
    have ha : h.tone p s a false u.val = 0 := by
      rw [← h.tone_drop le,fit,← shift]
      have : ap ((h.Ldrop le a).app s) (ap (j.app s) z) = 0 :=
        ((e.app s).el _).mpr ⟨z,rfl⟩
      rw [this,map_zero]
    -- Relift them with zero maintained.
    obtain ⟨v,hv,d⟩ := pass h le step s u.val (h.smaller le s u.prop)
    have va : h.tone q s a false v = 0 := (d a).2 fun c l => by
      rcases l.eq_or_lt with rfl|lt
      · exact ha
      have : h.tone q s c false u.val = 0 := hu c (Finset.mem_univ _) lt trivial
      rw [← h.tone_drop le,this,map_zero]
    refine ⟨⟨u.val-v,(pool F q s).sub_mem u.prop hv⟩,(eq _ _).mpr (fun b => ?_),?_⟩
    · change h.tone p s b false (u.val-v) = 0
      rw [map_sub,(d b).1,sub_self]
    · change h.tone q s a false (u.val-v) = _
      rw [map_sub,va,sub_zero,fit,NatTrans.comp_app,ap_comp]
  · intro s x hx
    rw [see_zero]
    exact ⟨fun d => d a, fun ha b => if n : b = a then n.symm ▸ ha else other s x hx b n⟩
  · intro s t f hs x hx
    refine ⟨?_,h.tone_edge q f hs x.prop⟩
    change ap ((h.drop le).app s) (h.see q s x) = 0 at hx
    change ap ((h.drop le).app t) (h.see q t ⟨x.val,h.upward q f x.prop⟩) = 0
    rw [← h.see_map q f, ← ap_comp,(h.drop le).naturality,ap_comp,hx,map_zero]

end Easy

section Hard
variable (le : p ≤ q) (step : k.hard a p q)

include le step

private lemma unchanged {s} (b) (z) :
    h.view p b false s z = 0 → h.view q b false s z = 0 := by
  rw [view_zero,view_zero]
  intro hz hs
  have mv := h.moves le s hs
  by_cases ne : b = a
  · subst b
    rw [mv.hard a step]
    exact hz hs
  · rw [mv.other a (.inr step) b ne false]
    exact hz hs

private lemma new_zero {s} (b) {x} (hx : h.tone p s b false x = 0) :
    h.tone q s b false x = 0 :=
  unchanged h le step b _ hx

private lemma new_eq {s} (b) {x y} (e : h.tone p s b false x = h.view p b false s y) :
    h.tone q s b true x = h.view q b true s y := by
  rw [← tone_trim,← view_trim]
  congr 1
  change h.view q b false s _ = _
  rw [← sub_eq_zero, ← map_sub]
  exact unchanged h le step b _ (by rw [map_sub]; exact sub_eq_zero.mpr e)

private lemma new_tone_edge {s t} (f : s ⟶ t) (hs : On F m a s) {x} (hx : x ∈ pool F p s) :
    ap ((h.row q a true).map f) (h.tone q s a true x) = h.tone q t a true x := by
  have edge := h.tone_edge p f hs hx
  simp only [tone,LinearMap.comp_apply,h.view_edge _ _ _ _ hs] at edge ⊢
  exact (new_eq h le step a (x := x) edge.symm).symm

variable [Fintype I]

lemma hard_drop : Mono (h.drop le) := by
  rw [NatTrans.mono_iff_mono_app]
  intro s
  rw [FM.mono_iff_injective,injective_iff_map_eq_zero]
  refine (h.see_onto q s).forall.mpr fun x => ?_
  rw [see_drop,see_zero,see_zero]
  exact fun e b => new_zero h le step b (e b)

/-- If ancestors read zero, and the state's *new* overlap reads zero,
lift. Sweep earlier insofar as necessary; at the affected state,
the new overlap of the *residual* reads zero since lift so far already
reads zero on ancestors. -/
private lemma lift_clean {s x} (hx : x ∈ pool F p s)
    (hb : ∀ b < a, F.pack b ⊆ F.pack a → h.tone p s b false x = 0)
    (hz : h.tone q s a true x = 0) :
    ∃ y ∈ pool F q s, ∀ b, h.tone p s b false y = h.tone p s b false x := by
  obtain ⟨y,hy,e⟩ := h.sweep le (.inr step) x hx (fun _ => True) (fun _ _ _ _ => trivial)
    (by
      intro _ y hy r _
      have ry : h.tone q s a true y = 0 := h.ancestor q a hy fun b l sub =>
        new_zero h le step b (by
          have e := r b l
          rw [map_sub,sub_eq_zero,hb b l sub] at e
          exact e.symm)
      have : h.tone q s a true (x-y) = 0 := by rw [map_sub,hz,ry,sub_self]
      exact ⟨F.atCell a s (x-y), this, rfl⟩)
  exact ⟨y,hy,fun b => (e b trivial).1⟩

/-- On representatives with ancestors zero, testing the new overlap
detects the class in the cokernel exactly. -/
private lemma clean_test {s} (x : pool F p s)
    (hb : ∀ b < a, F.pack b ⊆ F.pack a → h.tone p s b false x.val = 0) :
    ap ((cokernel.π (h.drop le)).app s) (h.see p s x) = 0 ↔ h.tone q s a true x.val = 0 := by
  have := h.hard_drop le step
  rw [((IsSES.cokernel (h.drop le)).app s).el]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := h.see_onto _ _ z
    rw [see_drop,see_eq] at hz
    have e b : h.tone p s b false x.val = h.tone p s b false y.val := (hz b).symm
    have eq : h.tone q s a true x.val = h.tone q s a true y.val :=
      new_eq h le step a (y := F.atCell a s y.val) (e a)
    exact eq.trans (h.ancestor q a y.prop fun b l sub =>
      new_zero h le step b ((e b).symm.trans (hb b l sub)))
  · intro hx
    obtain ⟨y,hy,e⟩ := lift_clean h le step x.prop hb hx
    exact ⟨h.see q s ⟨y,hy⟩,by rw [see_drop,see_eq]; exact e⟩

private lemma find_rep (s) (z : El ((cokernel (h.drop le)).obj s)) :
    ∃ x : pool F p s, (∀ b < a, h.tone p s b false x.val = 0) ∧
      ap ((cokernel.π (h.drop le)).app s) (h.see p s x) = z := by
  obtain ⟨v,hv⟩ := surjective_ap ((cokernel.π (h.drop le)).app s) z
  obtain ⟨x,rfl⟩ := h.see_onto _ _ v
  obtain ⟨y,hy,e⟩ := h.sweep le (.inr step) x.val x.prop (· < a)
    (fun _ l _ lt => lt.trans l) (fun l => (lt_irrefl _ l).elim)
  refine ⟨x - ⟨y,h.smaller le s hy⟩,fun b l => ?_,?_⟩
  · change h.tone p s b false (x.val-y) = 0
    rw [map_sub,(e b l).1,sub_self]
  · rw [map_sub,map_sub,hv,← h.see_drop le s ⟨y,hy⟩,
      ← ap_comp, ← NatTrans.comp_app,cokernel.condition]
    simp

/-- The discrepancy is naturally the kernel on overlap rows. -/
lemma hard_cokernel : Nonempty (cokernel (h.drop le) ≅ kernel (h.rowDrop le a true)) := by
  let ok (s : Faces V) : Submodule (R C) (pool F p s) := {
    carrier := {x | ∀ b < a, F.pack b ⊆ F.pack a → h.tone p s b false x.val = 0}
    zero_mem' _ _ _ := map_zero _
    add_mem' {x y} hx hy b l sub := by
      rw [AddSubmonoid.coe_add,map_add,hx b l sub,hy b l sub,add_zero]
    smul_mem' c _ hx b l sub := by rw [Submodule.coe_smul_of_tower,map_smul,hx b l sub,smul_zero]
  }
  let c := cokernel.π (h.drop le)
  have src (s) : Hits (NatTrans.app (𝟙 (cokernel (h.drop le))) s) ((ap (c.app s)).comp (h.see p s))
      (· ∈ ok s) :=
    ⟨inferInstance,fun _ _ => ⟨_,ap_id _⟩,fun z =>
      (find_rep h le step s z).imp (fun _ ⟨hb,e⟩ => ⟨(fun b l _ => hb b l),e.trans (ap_id _).symm⟩)⟩
  have row := IsSES.kernel (h.rowDrop le a true)
  refine h.identify ok src ?_ (kernel.ι _) ?_ ?_ (fun _ x hb => clean_test h le step x hb) ?_
  · intro s t f x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← ap_comp,← c.naturality,ap_comp,see_map]
    rfl
  · intro s x hx
    exact ((row.app s).el _).mp (by rw [tone_drop]; exact h.ancestor p a x.prop hx)
  · intro s y
    obtain ⟨z,hz⟩ := h.view_onto q a true s
      (ap ((kernel.ι (h.rowDrop le a true)).app s) y)
    obtain ⟨x,hx,hb,e⟩ := h.give p a z (by
      rw [← h.view_drop le,hz,← ap_comp,(row.app s).zero,ap_zero])
    exact ⟨⟨x,hx⟩,fun b l _ => hb b l,(new_eq h le step _ e).trans hz⟩
  · intro s t f hs x hb
    refine ⟨fun b l sub => ?_,new_tone_edge h le step f hs x.prop⟩
    have onB : On F m b s := ⟨hs.1,sub.trans hs.2⟩
    change h.tone p t b false x.val = 0
    rw [← h.tone_edge p f onB x.prop,hb b l sub,map_zero]

end Hard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready
