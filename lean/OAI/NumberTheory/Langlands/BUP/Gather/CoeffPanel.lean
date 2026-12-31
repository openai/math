module

public import OAI.NumberTheory.Langlands.Probe.Pencil
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

public import OAI.NumberTheory.Langlands.UFProject
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
public import OAI.NumberTheory.Langlands.BUP.SendD

/-!
# Projection test via one pencil

Criterion to compare the two mixtures (of representations on the left,
of coefficients on the right). Test on a single generating positive
pencil whose panel is a model for the tester prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP.Gather
open _root_.CategoryTheory DG Filter


variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]

private theorem cheaperBand {P : Prices C} {i : I} {X Y : (C i).Obj}
    (r : Retract X Y) {a b} (h : (P i).Ioc a b Y) : (P i).Ioc a b X := by
  refine ⟨(P i).high_of_orth ?_, (P i).low_of_orth ?_⟩
  · intro Z l f
    rw [← Category.id_comp f, ← r.retract, Category.assoc, (P i).orth h.1 l (r.r ≫ f),
      Limits.comp_zero]
  · intro Z z f
    rw [← Category.comp_id f, ← r.retract, ← Category.assoc, (P i).orth z h.2 (f ≫ r.i),
      Limits.zero_comp]

section
variable (U) (P : Prices C) {T : DGCat.{0}} [Stable T] (F : ∀ i, Enh T (C i))

private theorem bulkThick :
    T.triCat.Thick (fun x => (series U P).Bulk (fun i => (F i).ob x)) where
  toStable := stable_bulk_series _ fun i => (F i).exact
  retract r h := by
    obtain ⟨⟨a,b,w⟩, k,c⟩ := h
    refine ⟨⟨a,b,w.mono fun i => cheaperBand (P:=P) (r.map (F i).h)⟩, k, c.mono fun i s =>
      ((P i).mass_le_of_retract (r.map (F i).h)).trans s⟩

private theorem negThick :
    T.triCat.Thick (fun x => (series U P).Neg (fun i => (F i).ob x)) where
  toStable := stable_neg_series _ fun i => (F i).exact
  retract r h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (P i).mass_nonneg _) (fun i => (P i).mass_le_of_retract (r.map (F i).h))

end

section
variable {D : I → DGCat.{0}} [∀ i, Stable (D i)] {P : Prices C} {Q : Prices D}
   (f : ∀ i, Strict (C i) (D i)) (d : ∀ i, (P i).Display (Q i) (f i).h)
   (x : ∀ i, (C i).Obj)
include d

private theorem bulkTest :
    (series U P).Bulk x ↔ (series U Q).Bulk (fun i => (f i).obj (x i)) := by
  constructor
  · rintro ⟨⟨a,b,w⟩, k,c⟩
    exact ⟨⟨a,b,w.mono fun i wi => ⟨(d i).high_iff.mpr wi.1,(d i).low_iff.mpr wi.2⟩⟩,
      k,c.mono fun i => ((d i).mass _).trans_le⟩
  · rintro ⟨⟨a,b,w⟩, k,c⟩
    exact ⟨⟨a,b,w.mono fun i wi => ⟨(d i).high_iff.mp wi.1,(d i).low_iff.mp wi.2⟩⟩,
      k,c.mono fun i => ((d i).mass _).symm.trans_le⟩

private theorem negTest :
    (series U P).Neg x → (series U Q).Neg (fun i => (f i).obj (x i)) :=
  fun n => n.congr' (.of_forall fun i => ((d i).mass _).symm)

end

variable {T : DGCat.{0}} [Stable T] {K : BUP U C} {L : BUP U (fun i => T ⇉ C i)}

abbrev map (L : BUP U (fun i => T ⇉ C i)) (K : BUP U C) : L.cat ⟶ (T ⇉ K.cat) :=
  L.sendD K T.bar id (fun _ => 𝟙 _)

/-- Object lifting plus assembly through BUP. -/
structure Builds (L : BUP U (fun i => T ⇉ C i)) (K : BUP U C) : Prop where
  via : L.ViaD K T.bar id (fun _ => 𝟙 _) (map L K)
  lift (X : Enh T K.pre) : ∃ x : L.pre.Obj,
      (∀ i, Nonempty (x.1 i ≅ (K.eval i).enh.comp X)) ∧
      Nonempty ((map L K).obj (L.ob x) ≅ K.q.comp X)

section
variable {σ : Type} {g : σ → ℕ} (α : Probe.Pencil g T)
  (gen : Probe.Pencil.Generates α)
  {P : Prices C} {V : Prices (fun i => T ⇉ C i)}
  {W : Prices (fun i => Probe.cat ℚ g (C i))}
  (k : K.MatchesNow P) (l : L.MatchesNow V) (m : (K.panel ℚ g).MatchesNow W)
  (d : ∀ i, (V i).Display (W i) (α.pre (C i)).h)
  (x : ∀ i, Enh T (C i))

include k l m d gen

private theorem bulk :
    L.Bulk x ↔ ∀ s, K.Bulk (fun i => (x i).ob s) := by
  rw [l.bulk, bulkTest _ d x, ← m.bulk]
  constructor
  · intro b s
    exact k.bulk.mpr <| gen _ (bulkThick U P x) (fun z => k.bulk.mp (b z)) s
  · exact fun b _ => b _

private theorem neg (b : L.Bulk x) (n : L.Neg x) (s) : K.Neg (fun i => (x i).ob s) :=
  let a := (bulk α gen k l m d x).mp b
  let neg := (m.neg (X:=fun i => (α.pre _).obj (x i)) (fun _ => a _)).mpr
    (negTest _ d x ((l.neg b).mp n))
  (k.neg (a s)).mpr <| gen _ (negThick U P x) (fun z => (k.neg (a _)).mp (neg z)) s

theorem builds [Law] [U.CI] : Builds L K := by
  have via : L.ViaD K T.bar id (fun _ => 𝟙 _) (map L K) := by
    unfold ViaD map sendD
    simp only [id_eq, Category.comp_id]
    exact l.valid.flowD_enh k.valid (fun i => (L.eval i).enh)
      (fun x => (bulk α gen k l m d _).mp x.2)
      (fun x => neg α gen k l m d _ x.2)
  refine ⟨via, fun X => ?_⟩
  let x : L.pre.Obj := ⟨fun i => (K.eval i).enh.comp X,
    (bulk α gen k l m d _).mpr fun s => (X.ob s).2⟩
  refine ⟨x,fun i => ⟨Iso.refl _⟩, ViaD.obj via x X (fun i => ?_)⟩
  exact ⟨DMap.objId .. ≪≫ eqToIso ((K.eval i).enh_comp X)⟩

omit k gen [Stable T] in
theorem shows [Law] [U.CI] (h : Builds L K)
    {q : Price (T ⇉ K.cat).triCat} {r : Price (Probe.cat ℚ g K.cat).triCat}
    (test : q.Display r (α.pre K.cat).h)
    (rep : K.Reports (K.panel ℚ g) m.fare r) :
    (map L K).Shows l.fare q 1 := by
  let f := fun i => (α.pre (C i)).arr
  have t : ((series U V).along tendsto_id).Times (series U W) f 1 :=
    DSeries.times_of_shows_const (.of_forall fun i => DMap.shows_one.mpr
      ((d i).of_iso (Strict.hArr _).symm))
  have v := l.via_times m tendsto_id t
  have s := Via.shows l m tendsto_id v t
  have u := Via.transD v rep.projects
  simp only [Category.comp_id,id_eq] at u
  have e : L.ViaD K _ id f (map L K ≫ (α.pre K.cat).arr) := by
    have e := ExecD.pull h.via α.barMap
    simp only [Category.comp_id,Category.assoc,id_eq] at e
    exact e
  apply DMap.shows_of_trans (DMap.shows_one.mpr (test.of_iso (Strict.hArr _).symm))
  erw [← l.valid.sendD_eq e, l.valid.sendD_eq u]
  exact s.trans rep.shows

end

end OAI.NumberTheory.Langlands.BUP.Gather
