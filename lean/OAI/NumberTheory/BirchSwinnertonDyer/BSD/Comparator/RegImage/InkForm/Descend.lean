module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.HasWitness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.InkForm.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Platform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wrap

/-!
# From a vertex witness to the direct log filtration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

namespace InkForm
open BSD.Common BSD.Plate BSDSpec.RegImage.Space
open Sing Filter Set MeasureTheory
open scoped BSD.Common.Analytic _root_.Topology

variable {Y : QP ℂ} {n : ℕ} {p : ℤ}

local notation "ι" => RingHom.id ℂ

private lemma testOpen {U : Set (Y.space.pt ι)}
    (h : (spaceQP Y).AnalyticOpen ι U) : IsOpen U := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨f,g,c,-⟩ := (Y.scene ι).exists_chart x
  have e : g (f x) = x := c.left.self_of_nhds
  have a := h _ g (f x) (by rw [e]; exact hx)
    ((plot_iff _ _ _ _).mpr c.hol_inv)
  exact (show ∀ᶠ y in 𝓝 x, y ∈ U from
    (c.left.and (c.hol.continuousAt.eventually a)).mono fun y hy =>
      (show g (f y) = y from hy.1) ▸ hy.2)

private lemma fromValid {S U : Set (Y.space.pt ι)} {w : Term _ n}
    (h : Term.Valid (spaceQP Y) ι w S U p) (o : IsOpen U) {x} (hx : x ∈ U) :
    Good (Y.scene ι) S x w := by
  obtain ⟨f,g,c,-⟩ := (Y.scene ι).exists_chart x
  have e : g (f x) = x := c.left.self_of_nhds
  have u : U ∈ 𝓝 (g (f x)) := e.symm ▸ o.mem_nhds hx
  refine ⟨?_, fun i => ⟨c.holAt_salon.mpr ?_,fun k => ?_⟩⟩
  · have a : (Room _).SmoothAt (Room ℂ) (w.coeff ∘ g) (f x) := by
      rw [Stage.smoothAt_room_iff]
      filter_upwards [c.hol_inv.eventually,c.hol_inv.continuousAt u] with y hy hu
      exact (h.1 _ g y hu ((plot_iff _ _ _ _).mpr hy)).1
    exact (c.smooth.trans a).congr (c.left.mono fun _ => congrArg _)
  · exact (h.1 _ g (f x) (by rw [e]; exact hx)
      ((plot_iff _ _ _ _).mpr c.hol_inv)).2 i
  · filter_upwards [o.mem_nhds hx] with z hz
    exact fun hzS => h.2.1 i k z ⟨hzS,hz⟩

private def on {X Y : Type} (f : X → Y) (w : Term Y n) : Term X n :=
  ⟨w.coeff ∘ f,fun i => w.u i ∘ f,w.kind⟩

private lemma good_on {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Scene X} {N : Scene Y} {f} {x} {S T} {w : Term Y n}
    (hf : M.HolAt N f x) (map : MapsTo f S T)
    (g : Good N T (f x) w) : Good M S x (on f w) := by
  refine ⟨hf.smooth.trans g.1, fun i => ⟨hf.trans (g.2 i).1,fun k => ?_⟩⟩
  filter_upwards [hf.continuousAt.eventually ((g.2 i).2 k)] with z hz
  exact fun h => hz (map h)


open CategoryTheory

/-- Existence of a direct-filtered preimage of the germ cochain. -/
def Recorded (K : SNC ℂ) (p : ℤ) (c : SmRaw (K.air ι).toStage ℂ) : Prop :=
  ∃ a ∈ K.directF ι p,
    integrate (K.air ι).toStage a = smQ (K.air ι).toStage _ c

private theorem from_terms (X : QP ℂ) (c : SmRaw (X.scene ι).toStage ℂ)
    (dg : DG.Deg _ n c)
    (j : X ⟶ Y) (proj : Y.Proj)
    (h : ∀ y, ∃ U, y ∈ U ∧ (spaceQP Y).AnalyticOpen ι U ∧ ∃ ws : List (Term _ n),
      (∀ w ∈ ws, Term.Valid (spaceQP Y) ι w (range (j.pt ι)) U p) ∧
      ∀ g (hg : (boxRoom n).Smooth (X.scene ι) g), (∀ z, j.pt ι (cut g z) ∈ U) →
        c (sCube hg) = ∫ t in Icc (0 : Fin n → ℝ) 1,
          (ws.map (fun w => w.integrand (j.pt ι ∘ g) t)).sum) :
    ∀ᶠ K : X.Wrap in atTop, Recorded K.snc p c := by
  filter_upwards [QP.Wrap.eventually_fits (SNC.pure Y proj).wrap j] with K fit
  obtain ⟨k,e⟩ := fit
  change K.X ⟶ Y at k
  have key : k.pt ι ∘ K.snc.rise ι = j.pt ι :=
    congrArg (fun f : X ⟶ Y => (f.pt ι : _ → _)) e
  refine detect_local K.snc ι c dg fun x => ?_
  obtain ⟨U,hx,o,ws,v,a⟩ := h (k.pt ι x)
  refine ⟨k.pt ι ⁻¹' U,hx,(testOpen o).preimage (k.hol_pt ι).continuous,
    ws.map (on (k.pt ι)),?_,?_⟩
  · intro z hz t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    have g := fromValid (v w hw) (testOpen o) hz
    refine ⟨good_on (k.hol_pt ι z) ?_ g,(v w hw).2.2⟩
    rintro _ ⟨z,rfl⟩
    exact ⟨z,congrFun key.symm z⟩
  · intro g hg map
    have u (z : Box n) : j.pt ι (cut g z) ∈ U := by
      rw [← key]
      exact map z.toReal_mem
    rw [a _ hg u, ← key]
    simp only [List.map_map]
    rfl


private theorem extend_cochain {X : Type} [TopologicalSpace X]
    {M : Stage X} (c : SmRaw M ℂ) (n : ℕ) :
    ∃ v : (Box n → X) → ℂ, ∀ g (hg : (boxRoom n).Smooth M g),
      v (cut g) = c (sCube hg) := by
  suffices ∀ u : Box n → X, ∃ z : ℂ, ∀ g (hg : (boxRoom n).Smooth M g),
      cut g = u → z = c (sCube hg) by
    choose v hv using this
    exact ⟨v,fun g hg => hv _ _ hg rfl⟩
  intro u
  by_cases h : ∃ g, (boxRoom n).Smooth M g ∧ cut g = u
  · obtain ⟨g,hg,e⟩ := h
    exact ⟨_,fun _ _ f => congrArg _ (sCube_congr hg _ (congrFun (e.trans f.symm)))⟩
  · exact ⟨0,fun f hf e => (h ⟨f,hf,e⟩).elim⟩

open AlgebraicGeometry in
private lemma site_proj {S : BSDSpec.RegImage.Space ℂ} (h : S.OnSite) (p : S.SmoothProper) :
    (wrap h).Proj := by
  obtain ⟨m,-,g⟩ := p
  exact (Sch.prop_model_iff (@IsProper) (unspaceModel m) _).mp g

theorem recorded_of_vertex {R : Type} [CommRing R] (X : QP R) (r : R →+* ℂ)
    {d : ℤ} (c : SmRaw ((X.bc r).scene ι).toStage ℂ) (dg : DG.Deg _ d c)
    (w : VertexF X r p c) :
    ∀ᶠ K : (X.bc r).Wrap in atTop, Recorded K.snc p c := by
  rcases lt_or_ge d 0 with hd | hd
  · have : c = 0 := smRaw_ext fun n _ hg => other_degree_zero dg (by omega) hg
    filter_upwards with K
    rw [this]
    exact ⟨0, (K.snc.directF ι p).zero_mem, by rw [map_zero,map_zero]⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n := ⟨d.toNat, (Int.toNat_of_nonneg hd).symm⟩
  obtain ⟨v,hv⟩ := extend_cochain c n
  obtain ⟨Y,⟨s,p⟩,j,vtx⟩ := w n v hv
  let k : X.bc r ⟶ wrap s := unspaceQPHom j
  refine from_terms _ c dg k (site_proj s p) fun y => ?_
  obtain ⟨U,h,o,ws,v,a⟩ := vtx y
  exact ⟨U,h,o,ws,v, fun g hg hu => (hv g hg).symm.trans
    (a g ((smoothPlot_iff _ _ _).mpr hg) hu)⟩

end InkForm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
